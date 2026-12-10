import EvalPolicyReplay
import SqrtEvalGrid

/-! Running a fixed numerical menu on a cutoff can be reconstructed by
dropping the later successful reads of its full scan. Only one first
history per distinct retained prefix needs its own second scan. -/
namespace SqrtEvalPrefix
open EvalPolicyReplay EvalSlotOracle ConditionalMass EvalRepeatedScan
open Finset
noncomputable section
open scoped Classical

variable {m : ℕ}

def records (a : Bits m) : Finset (Bits m) :=
  insert (truncate 0 a) ((univ.filter (fun i => a i)).image (fun i => truncate (i.val+1) a))

theorem mem_records (a : Bits m) (k : ℕ) : truncate k a ∈ records a := by
  induction k with
  | zero => exact mem_insert_self ..
  | succ k ih =>
    by_cases h : ∃ i : Fin m, i.val = k ∧ a i = true
    · obtain ⟨i,hi,ha⟩ := h
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,by simp [hi]⟩)
    · have eq : truncate (k+1) a = truncate k a := by
        funext i
        by_cases hi : i.val = k
        · have hb : a i = false := Bool.eq_false_of_not_eq_true (fun ha => h ⟨i,hi,ha⟩)
          simp [truncate,hb]
        · simp [truncate,show i.val < k+1 ↔ i.val < k by omega]
      rwa [eq]

theorem card_records (a : Bits m) :
    (records a).card ≤ (univ.filter (fun i => a i)).card + 1 := by
  exact (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)

theorem scan_truncate (qs : List (Query m)) (x : Bits m) (k : ℕ) :
    EvalPolicyReplay.scan id qs (truncate k x) = truncate k (EvalPolicyReplay.scan id qs x) := by
  simp only [EvalPolicyReplay.scan,scan_exact,recorded_truncate]
  funext i; exact scan_prefix _ _ _ _ _ _

private theorem fixed_id (x : Bits m) : firstOnly id x = x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [firstOnly_iff]
  exact ⟨And.left,fun h => ⟨h,by intro j hj he; exact False.elim ((ne_of_lt hj) he)⟩⟩

private theorem map_id (r : Reply m) : mapReply id r = r := by
  obtain ⟨a,u,v⟩ := r; cases a <;> rfl

private theorem hist_id (x : Bits m) (w : PivotReplay.Vec m) (p : ConditionalCompile.Policy m) (b : ℕ) :
    hist id x w p b = ConditionalCompile.mockTrace x w p b := by
  have eq (qs : Query m) : liftQuery id qs = qs := by
    obtain ⟨a,pool⟩ := qs
    simp [liftQuery]
  have proj (l : List (Reply m)) : l.map (mapReply id) = l := by induction l <;> simp_all [map_id]
  have same : liftPolicy id p = p := by funext l; simp [liftPolicy,proj,eq]
  rw [hist_mock,same,proj]

def first (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b : ℕ) (r : Bits m) :=
  firstRead id p v b r

def menuFor (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b : ℕ) (r : Bits m) :=
  secondMenu p (first p v b r)

theorem width_true (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b : ℕ)
    (hb : p.first.length ≤ b) (x : Bits m) :
    (menuFor p v b (EvalPolicyReplay.scan id p.first x)).length = (SqrtEvalGrid.result b p x v).2 := by
  let e := SqrtEvalPolicy.encode b p
  let h := hist id (firstOnly id x) v e b
  let full := hist id (firstOnly id x) v e (2*b)
  have lengthH : h.length = b := hist_length _ _ _ _ _
  obtain ⟨more,he⟩ := hist_extension id (firstOnly id x) v e (show b ≤ 2*b by omega)
  change full = more ++ h at he
  have r : SqrtEvalGrid.result b p x v = SqrtEvalPolicy.observe b p full := by
    simp only [full,fixed_id,hist_id,SqrtEvalGrid.result,e]
  rw [r]
  unfold menuFor first
  rw [first_actual]
  change (p.first ++ p.second (SqrtEvalPolicy.firstHistory p h)).length =
    p.first.length + (p.second (SqrtEvalPolicy.firstHistory p full)).length
  rw [he,List.length_append]
  simp [SqrtEvalPolicy.firstHistory,List.take_append_of_le_length (show p.first.length ≤ h.reverse.length by simp [lengthH,hb])]

theorem final_true (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b : ℕ)
    (hb : p.first.length ≤ b) (x : Bits m) :
    let r := EvalPolicyReplay.scan id p.first x
    lastRead id p v b (first p v b r) (EvalPolicyReplay.scan id (menuFor p v b r) x) =
      SqrtEvalGrid.result b p x v := by
  simpa only [first,menuFor,fixed_id,hist_id,SqrtEvalGrid.result] using last_actual id x p v b hb

end
end SqrtEvalPrefix
