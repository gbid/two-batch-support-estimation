import SqrtORPolicy
import SqrtBand
import ChainCapacity
import Mathlib.Data.Finset.Sort

/-! One shared adaptive OR simulation for all prefix cutoffs of a fixed
marked set. It scans every distinct second design reachable on that input
and caches the bits read across all branches. -/
namespace SqrtORScan
open SqrtBand SqrtORPolicy TwoBatchPolicy
open TestingLower (Bits Cache Consistent update Available)
noncomputable section

abbrev Winner (m : ℕ) := Option (Fin m)

/-- A monotone cutoff test encoded by a row's first marked position. -/
def toTest {m : ℕ} (a : Winner m) : ChainCapacity.Test where
  run k := a.any (fun i => i.val < k)
  upward := by
    intro i j hij hb
    cases a with
    | none => simp at hb
    | some a => simp at hb ⊢; omega

private def winner {m : ℕ} (x : Bits) (s : Pool m) : Winner m := s.sort.find? (fun i => x i.val)

def prefixSupport {m : ℕ} (x : Bits) (k : ℕ) : Pool m :=
  Finset.univ.filter (fun i => x i.val = true ∧ i.val < k)

private theorem winner_test {m : ℕ} (x : Bits) (s : Pool m) (k : ℕ) :
    (toTest (winner x s)).run k = reply (prefixSupport x k) 0 s := by
  have aux (l : List (Fin m)) (sorted : l.Pairwise (· ≤ ·)) :
      (toTest (l.find? (fun i => x i.val))).run k = true ↔ ∃ i ∈ l, x i.val = true ∧ i.val < k := by
    induction l with
    | nil => simp [toTest]
    | cons i l ih =>
      obtain ⟨le_tail,sorted⟩ := List.pairwise_cons.mp sorted
      cases h : x i.val with
      | false => simpa [List.find?,h] using ih sorted
      | true =>
        simp only [List.find?,h,toTest,Option.any_some,decide_eq_true_eq,List.mem_cons]
        constructor
        · intro hi; exact ⟨i,Or.inl rfl,h,hi⟩
        · rintro ⟨j,rfl|hj,_,hk⟩
          · exact hk
          · exact lt_of_le_of_lt (show i.val ≤ j.val from le_tail j hj) hk
  apply Bool.eq_iff_iff.mpr
  rw [winner,aux _ (Finset.pairwise_sort _ _)]
  simp [reply,prefixSupport,Finset.Nonempty]

/-- Conditional expectation on a fixed global bit assignment. -/
def actual {α : Type} (x : Bits) (f : α → ℝ) : SqrtBand.Tree α → ℝ
  | .leaf a => f a
  | .coin w _ _ z o => TestingLower.mix w (actual x f z) (actual x f o)
  | .read i z o => if x i then actual x f o else actual x f z

def Fresh {α : Type} : SqrtBand.Tree α → List ℕ → Prop
  | .leaf _, _ => True
  | .coin _ _ _ z o, l => Fresh z l ∧ Fresh o l
  | .read i z o, l => i ∈ l ∧ Fresh z (l.erase i) ∧ Fresh o (l.erase i)

private theorem consistent_update {x : Bits} {c : Cache} (h : Consistent x c) (i : ℕ) :
    Consistent x (update c i (x i)) := by
  intro j b hj; by_cases eq : j=i
  · subst j; simpa [update] using hj
  · exact h j b (by simpa [update,eq] using hj)

private theorem available_update {m : ℕ} {c : Cache} {l : List ℕ} (h : Available m c l)
    (hn : l.Nodup) (i : ℕ) (b : Bool) : Available m (update c i b) (l.erase i) := by
  intro j; by_cases he : j=i
  · subst j; simp [update,hn.not_mem_erase]
  · simp [List.mem_erase_of_ne he,update,he,h j]

theorem within_mono {α : Type} (t : SqrtBand.Tree α) {a b : ℕ} (hab : a ≤ b) (h : Within t a) : Within t b := by
  induction t generalizing a b with
  | leaf => trivial
  | coin _ _ _ _ _ iz io => exact ⟨iz hab h.1, io hab h.2⟩
  | read _ _ _ iz io =>
    obtain ⟨hz,c,rfl,ho⟩ := h
    exact ⟨iz hab hz,b-1,by omega,io (by omega) ho⟩

private def scan {m : ℕ} {α : Type} (next : Winner m → Cache → SqrtBand.Tree α) : List (Fin m) → Cache → SqrtBand.Tree α
  | [],c => next none c
  | i::l,c => match c i.val with
    | some true => next (some i) c
    | some false => scan next l c
    | none => .read i.val (scan next l (update c i.val false)) (next (some i) (update c i.val true))

private theorem scan_cost {m : ℕ} {α : Type} (next : Winner m → Cache → SqrtBand.Tree α) (B : ℕ)
    (bound : ∀ a c, Within (next a c) B) (l : List (Fin m)) (c : Cache) : Within (scan next l c) (B+1) := by
  induction l generalizing c with
  | nil => exact within_mono _ (Nat.le_succ _) (bound ..)
  | cons i l ih =>
    cases hc : c i.val with
    | some b => cases b <;> simp only [scan,hc] <;> first | exact ih _ | exact within_mono _ (Nat.le_succ _) (bound ..)
    | none => exact (by simp only [scan,hc,Within]; exact ⟨ih _,B,rfl,bound ..⟩)

private theorem scan_fresh {m : ℕ} {α : Type} (next : Winner m → Cache → SqrtBand.Tree α)
    (valid : ∀ a c l, l.Nodup → Available m c l → Fresh (next a c) l) (is : List (Fin m))
    (c : Cache) (l : List ℕ) (hn : l.Nodup) (ha : Available m c l) : Fresh (scan next is c) l := by
  induction is generalizing c l with
  | nil => exact valid _ _ _ hn ha
  | cons i is ih =>
    cases hc : c i.val with
    | some b => cases b <;> simp only [scan,hc] <;> first | exact ih _ _ hn ha | exact valid _ _ _ hn ha
    | none =>
      simp only [scan,hc,Fresh]
      exact ⟨(ha i.val).2 ⟨i.isLt,hc⟩,ih _ _ (hn.erase _) (available_update ha hn _ _),
        valid _ _ _ (hn.erase _) (available_update ha hn _ _)⟩

private theorem scan_actual {m : ℕ} {α : Type} (next : Winner m → Cache → SqrtBand.Tree α) (x : Bits)
    (l : List (Fin m)) (c : Cache) (hc : Consistent x c) : ∃ c' : Cache, Consistent x c' ∧ ∀ f,
    actual x f (scan next l c) = actual x f (next (l.find? (fun i => x i.val)) c') := by
  induction l generalizing c with
  | nil => exact ⟨c,hc,fun _ => rfl⟩
  | cons i l ih =>
    cases hi : c i.val with
    | some b =>
      have hx := hc i.val b hi
      cases b with
      | true => exact ⟨c,hc,fun _ => by simp [scan,hi,List.find?,hx]⟩
      | false => simpa [scan,hi,List.find?,hx] using ih c hc
    | none =>
      have upd := consistent_update hc i.val
      cases hx : x i.val with
      | true => exact ⟨_,(by simpa [hx] using upd),fun _ => by simp [scan,hi,hx,List.find?,actual]⟩
      | false => simpa [scan,hi,hx,List.find?,actual] using ih _ (by simpa [hx] using upd)

private def rows {m : ℕ} {α : Type} : List (Pool m) → (List (Winner m) → Cache → SqrtBand.Tree α) → Cache → SqrtBand.Tree α
  | [],next,c => next [] c
  | s::ss,next,c => scan (fun w c' => rows ss (fun ws => next (w::ws)) c') s.sort c

private theorem rows_cost {m : ℕ} {α : Type} (ss : List (Pool m)) (next : List (Winner m) → Cache → SqrtBand.Tree α)
    (B : ℕ) (h : ∀ ws c, Within (next ws c) B) (c : Cache) : Within (rows ss next c) (ss.length+B) := by
  induction ss generalizing next c with
  | nil => simpa [rows] using h [] c
  | cons s ss ih =>
    rw [List.length_cons]; unfold rows
    rw [show ss.length+1+B = (ss.length+B)+1 by omega]
    exact scan_cost _ _ (fun w c' => ih _ (fun ws a => h (w::ws) a) _) _ _

private theorem rows_fresh {m : ℕ} {α : Type} (ss : List (Pool m)) (next : List (Winner m) → Cache → SqrtBand.Tree α)
    (valid : ∀ ws c l, l.Nodup → Available m c l → Fresh (next ws c) l)
    (c : Cache) (l : List ℕ) (hn : l.Nodup) (ha : Available m c l) : Fresh (rows ss next c) l := by
  induction ss generalizing next c l with
  | nil => exact valid _ _ _ hn ha
  | cons s ss ih =>
    exact scan_fresh _ (fun w c' l' hn' ha' => ih _ (fun ws => valid (w::ws)) _ _ hn' ha') _ _ _ hn ha

private theorem rows_actual {m : ℕ} {α : Type} (ss : List (Pool m)) (next : List (Winner m) → Cache → SqrtBand.Tree α)
    (x : Bits) (c : Cache) (hc : Consistent x c) : ∃ c' : Cache, Consistent x c' ∧ ∀ f,
    actual x f (rows ss next c) = actual x f (next (ss.map (winner x)) c') := by
  induction ss generalizing next c with
  | nil => exact ⟨c,hc,fun _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨c',hc',hs⟩ := scan_actual (fun w c' => rows ss (fun ws => next (w::ws)) c') x s.sort c hc
    obtain ⟨c'',hc'',hr⟩ := ih (fun ws => next (winner x s::ws)) c' hc'
    exact ⟨c'',hc'',fun f => (hs f).trans (hr f)⟩

private def secondRows {m : ℕ} (p : Policy (Pool m) Bool ℝ) (ws : List (Winner m)) : List (Pool m) :=
  (List.range (p.first.length+1)).flatMap (fun j => p.second (ChainCapacity.representative (ws.map toTest) j))

private def reports {m : ℕ} (p : Policy (Pool m) Bool ℝ) (ws us : List (Winner m)) (k : ℕ) : ℝ :=
  let h := ChainCapacity.answers (ws.map toTest) k
  let table := (secondRows p ws).zip us
  p.estimate h ((p.second h).map (fun s => (toTest (table.lookup s).join).run k))

/-- The master stores simulated numerical outputs for every cutoff. -/
def master {m : ℕ} (p : Policy (Pool m) Bool ℝ) : SqrtBand.Tree (ℕ → ℝ) :=
  rows p.first (fun ws c => rows (secondRows p ws) (fun us _ => .leaf (reports p ws us)) c) (fun _ => none)

theorem master_fresh {m : ℕ} (p : Policy (Pool m) Bool ℝ) : Fresh (master p) (List.range m) := by
  apply rows_fresh
  · intro ws c l hn ha
    exact rows_fresh _ (fun us _ => .leaf (reports p ws us)) (fun _ _ _ _ _ => trivial) _ _ hn ha
  · exact List.nodup_range
  · intro i; simp

private theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (b : ℕ)
    (h : ∀ i, (f i).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons i l ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h i) ih

theorem master_cost {m b : ℕ} (p : Policy (Pool m) Bool ℝ) (cap : ∀ h, (p.second h).length ≤ b) :
    Within (master p) (p.first.length+(p.first.length+1)*b) := by
  apply rows_cost
  intro ws c
  have hlen : (secondRows p ws).length ≤ (p.first.length+1)*b := by
    simpa [secondRows] using flat_bound (List.range (p.first.length+1))
      (fun j => p.second (ChainCapacity.representative (ws.map toTest) j)) b (fun j => cap _)
  exact within_mono _ (by simpa using hlen : (secondRows p ws).length+0 ≤ _) (rows_cost _ (fun us _ => .leaf (reports p ws us)) 0 (fun _ _ => trivial) _)

private theorem lookup_zip {α β : Type} [DecidableEq α] (l : List α) (f : α → β) {a : α} (ha : a ∈ l) :
    (l.zip (l.map f)).lookup a = some (f a) := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · simp
    · by_cases eq : a=x
      · subst x; simp
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih h]

private theorem mem_secondRows {m : ℕ} (p : Policy (Pool m) Bool ℝ) (ws : List (Winner m))
    (hlen : ws.length=p.first.length) (k : ℕ) {s : Pool m} (hs : s ∈ p.second (ChainCapacity.answers (ws.map toTest) k)) :
    s ∈ secondRows p ws := by
  let ts := ws.map toTest
  apply List.mem_flatMap.mpr
  refine ⟨ChainCapacity.weight ts k, List.mem_range.mpr ?_,?_⟩
  · have hh := List.count_le_length (a:=true) (l:=ChainCapacity.answers ts k)
    simpa [ts,ChainCapacity.weight,ChainCapacity.answers,hlen] using Nat.lt_succ_of_le hh
  · rwa [ChainCapacity.representative_weight]

private theorem reports_correct {m : ℕ} (p : Policy (Pool m) Bool ℝ) (x : Bits) :
    let ws := p.first.map (winner x)
    reports p ws ((secondRows p ws).map (winner x)) = fun k => output p (reply (prefixSupport x k)) (reply (prefixSupport x k)) := by
  dsimp only
  let ws := p.first.map (winner x)
  have len : ws.length=p.first.length := by simp [ws]
  funext k
  have h1 : ChainCapacity.answers (ws.map toTest) k = answers (reply (prefixSupport x k)) p.first := by
    rw [answers_eq]; simp [ws,ChainCapacity.answers,List.map_map,Function.comp_def,winner_test]
  unfold reports output
  change p.estimate (ChainCapacity.answers (ws.map toTest) k) _ = _
  rw [← h1]
  congr 1
  rw [answers_eq]
  apply List.map_congr_left
  intro s hs
  rw [lookup_zip _ _ (mem_secondRows p ws len k hs)]
  exact winner_test x s k

/-- Every candidate transcript has the actual OR estimator's output on the
same cutoff of the fixed input, with all sibling simulations sharing a cache. -/
theorem master_correct {m : ℕ} (p : Policy (Pool m) Bool ℝ) (x : Bits) (f : (ℕ → ℝ) → ℝ) :
    actual x f (master p) = f (fun k => output p (reply (prefixSupport x k)) (reply (prefixSupport x k))) := by
  obtain ⟨c,hc,h⟩ := rows_actual p.first _ x (fun _ => none) (by intro j b hb; contradiction)
  let ws := p.first.map (winner x)
  obtain ⟨_,_,hh⟩ := rows_actual (secondRows p ws) (fun us _ => .leaf (reports p ws us)) x c hc
  change actual x f (rows p.first _ _) = _
  exact (h f).trans ((hh f).trans (congrArg f (reports_correct p x)))

end
end SqrtORScan
