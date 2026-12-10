import EvalBatchReplay
import SqrtEvalPolicy
import FirstActive

/-! Freeze the actual second design at its observed first history. The finite
menu charged to the scan only contains real query rows and one empty row,
irrespective of the width used to serialize and pad the two phases. -/

namespace EvalPolicyReplay

open ConditionalMass ConditionalCompile EvalSlotOracle FirstActive
open EvalBatchReplay (columns pools)

variable {n m : ℕ} {Z : Type*}

noncomputable section
open scoped Classical

def state (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m) (p : Policy n) (t : ℕ) :=
  (advanceVisible (oracle a) v (liftPolicy label p))^[t] ([],[])

def hist (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m) (p : Policy n) (t : ℕ) :=
  (state label a v p t).2.map (mapReply label)

theorem hist_mock (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m) (p : Policy n) (t : ℕ) :
    hist label a v p t = (mockTrace a v (liftPolicy label p) t).map (mapReply label) := by
  unfold hist state
  rw [realized]

private theorem recorded_cons (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m)
    (p : Policy n) (t : ℕ) : ∃ r, hist label a v p (t+1) = r :: hist label a v p t := by
  simp only [hist,state,Function.iterate_succ_apply',advanceVisible,List.map_cons]
  exact ⟨_,rfl⟩

@[simp] theorem hist_length (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m)
    (p : Policy n) (t : ℕ) : (hist label a v p t).length = t := by
  induction t with
  | zero => rfl
  | succ k ih => obtain ⟨r,h⟩ := recorded_cons label a v p k; simp [h,ih]

theorem hist_extension (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m)
    (p : Policy n) {k t : ℕ} (ht : k ≤ t) :
    ∃ tail, hist label a v p t = tail ++ hist label a v p k := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨[],rfl⟩
  | succ t _ ih =>
    obtain ⟨tail,he⟩ := ih
    obtain ⟨r,h⟩ := recorded_cons label a v p t
    exact ⟨r :: tail, by rw [h,he,List.cons_append]⟩

/-- Agreement only along the actually visited numerical histories suffices. -/
theorem hist_congr (label : Label m n) (a : Bits m) (v : PivotReplay.Vec m) (p q : Policy n) (t : ℕ)
    (agree : ∀ k < t, p (hist label a v p k) = q (hist label a v p k)) :
    hist label a v p t = hist label a v q t := by
  suffices hh : state label a v p t = state label a v q t by simp [hist,hh]
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun k hk => agree k (by omega))
    have step := agree t (by omega)
    simp only [state, Function.iterate_succ_apply']
    change advanceVisible _ _ _ (state label a v p t) = advanceVisible _ _ _ (state label a v q t)
    rw [←prev]
    unfold hist at step
    simp only [advanceVisible,liftPolicy,step]

def clip (qs : List (Query n)) (p : Policy n) : Policy n :=
  fun h => if p h ∈ qs then p h else SqrtEvalPolicy.dummy n

private theorem clip_agrees (qs : List (Query n)) (p : Policy n) (h : List (Reply n))
    (ok : p h ∈ qs ∨ p h = SqrtEvalPolicy.dummy n) : p h = clip qs p h := by
  unfold clip
  split <;> tauto

def menu (qs : List (Query n)) : Fin (qs.length+1) → Query n :=
  fun i => (SqrtEvalPolicy.dummy n :: qs)[i.val]'(by simpa using i.isLt)

private theorem clipped_mem (qs : List (Query n)) (p : Policy n) (h) :
    ∃ j, clip qs p h = menu qs j := by
  have hh : clip qs p h ∈ SqrtEvalPolicy.dummy n :: qs := by
    unfold clip
    split <;> simp_all
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hh
  exact ⟨⟨i,by simpa using hi⟩,he.symm⟩

def scan (label : Label m n) (qs : List (Query n)) (x : Bits m) :=
  EvalRepeatedScan.scan label (columns (menu qs)) (pools (menu qs)) x m

theorem clip_scan (label : Label m n) (qs : List (Query n)) (x : Bits m) (v : PivotReplay.Vec m)
    (p : Policy n) (t : ℕ) :
    hist label (firstOnly label x) v (clip qs p) t = hist label (scan label qs x) v (clip qs p) t := by
  simp only [hist_mock]
  rw [EvalBatchReplay.public_fixed_menu label (menu qs) x _ (clipped_mem qs p) v t]; rfl

private theorem first_row {k b : ℕ} (p : SqrtEvalPolicy.Policy n Z)
    (h : List (Reply n)) (hk : k < b) (hlen : h.length = k) :
    SqrtEvalPolicy.encode b p h ∈ p.first ∨ SqrtEvalPolicy.encode b p h = SqrtEvalPolicy.dummy n := by
  have hp : h.length < (SqrtEvalPolicy.pad b p.first).length := by simpa [hlen] using hk
  simp only [SqrtEvalPolicy.encode,ite_eq_left (show h.length < b by omega),List.getElem?_eq_getElem hp,
    Option.getD_some]
  exact SqrtEvalPolicy.mem_pad (List.getElem_mem _)

def firstRead (label : Label m n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec m)
    (b : ℕ) (record : Bits m) := hist label record v (clip p.first (SqrtEvalPolicy.encode b p)) b

theorem first_actual (label : Label m n) (x : Bits m) (p : SqrtEvalPolicy.Policy n Z)
    (v : PivotReplay.Vec m) (b : ℕ) :
    firstRead label p v b (scan label p.first x) =
      hist label (firstOnly label x) v (SqrtEvalPolicy.encode b p) b := by
  rw [firstRead,←clip_scan]
  symm
  apply hist_congr
  intro k hk
  exact clip_agrees _ _ _ (first_row p _ hk (hist_length _ _ _ _ _))

def secondMenu (p : SqrtEvalPolicy.Policy n Z) (h : List (Reply n)) :=
  p.first ++ p.second (SqrtEvalPolicy.firstHistory p h)

def lastRead (label : Label m n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec m)
    (b : ℕ) (first : List (Reply n)) (record : Bits m) :=
  SqrtEvalPolicy.observe b p (hist label record v (clip (secondMenu p first) (SqrtEvalPolicy.encode b p)) (2*b))

theorem last_actual (label : Label m n) (x : Bits m) (p : SqrtEvalPolicy.Policy n Z)
    (v : PivotReplay.Vec m) (b : ℕ) (hb : p.first.length ≤ b) :
    let a := firstOnly label x
    let enc := SqrtEvalPolicy.encode b p
    let h := firstRead label p v b (scan label p.first x)
    lastRead label p v b h (scan label (secondMenu p h) x) =
      SqrtEvalPolicy.observe b p (hist label a v enc (2*b)) := by
  dsimp only
  rw [first_actual,lastRead,←clip_scan]
  apply congrArg
  symm
  apply hist_congr
  intro k hk
  let a := firstOnly label x
  let enc := SqrtEvalPolicy.encode b p
  let first := hist label a v enc b
  let curr := hist label a v enc k
  change enc curr = clip (secondMenu p first) enc curr
  apply clip_agrees
  have len : curr.length = k := hist_length _ _ _ _ _
  have fLen : first.length = b := hist_length _ _ _ _ _
  by_cases small : k < b
  · exact (first_row p _ small len).imp (List.mem_append_left _) id
  · obtain ⟨extra,hx⟩ := hist_extension label a v enc (show b ≤ k by omega)
    have ext : curr = extra ++ first := hx
    have same : SqrtEvalPolicy.firstHistory p curr = SqrtEvalPolicy.firstHistory p first := by
      simp only [SqrtEvalPolicy.firstHistory,ext,List.reverse_append]
      rw [List.take_append_of_le_length (by simp [fLen,hb])]
    have idx : curr.length - b < (SqrtEvalPolicy.pad b (p.second (SqrtEvalPolicy.firstHistory p curr))).length :=
      by simp [len]; omega
    simp only [enc,SqrtEvalPolicy.encode,ite_eq_right (show ¬curr.length < b by omega),
      List.getElem?_eq_getElem idx,Option.getD_some]
    have mem := SqrtEvalPolicy.mem_pad (List.getElem_mem idx)
    exact mem.imp (fun h => List.mem_append_right _ (same ▸ h)) id

end
end EvalPolicyReplay
