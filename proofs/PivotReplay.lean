import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

namespace PivotReplay

open Matrix

noncomputable section

abbrev Vec (m : Nat) := Fin m → ℝ

def dot {m : Nat} (q z : Vec m) := ∑ i, q i*z i

def subRow {m : Nat} (q r : Vec m) (a : ℝ) : Vec m := fun i => q i-a*r i

private theorem dot_sub {m : Nat} (q r z : Vec m) (a : ℝ) :
    dot (subRow q r a) z = dot q z - a*dot r z := by
  simp only [dot,subRow,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

structure Pivot (m : Nat) where
  col : Fin m
  row : Vec m
  value : ℝ

/-- Eliminate previously stored normalized rows in discovery order. -/
def reduce {m : Nat} (q : Vec m) : List (Pivot m) → Vec m × ℝ
  | [] => (q,0)
  | e::l =>
    let a := q e.col
    let tail := reduce (subRow q e.row a) l
    (tail.1,a*e.value+tail.2)

/-- The offset of an eliminated query reconstructs its true linear reply,
for every previously stored exact pivot and arbitrary pivot discovery order. -/
theorem reduced_reply {m : Nat} (q z : Vec m) (l : List (Pivot m))
    (ok : ∀ e∈l, e.value = dot e.row z) :
    dot q z = (reduce q l).2 + dot (reduce q l).1 z := by
  induction l generalizing q with
  | nil => simp [reduce]
  | cons e l ih =>
    have hh := ih (subRow q e.row (q e.col)) (fun e he => ok e (by simp [he]))
    rw [dot_sub] at hh
    simp only [reduce,ok e List.mem_cons_self]; linarith

def masked {m : Nat} (active : Fin m → Bool) (x : Vec m) : Vec m :=
  fun i => if active i then x i else 0

def first {m : Nat} (r : Vec m) (active : Fin m → Bool) : Option (Fin m) :=
  (Finset.univ.filter (fun i => active i = true ∧ r i ≠ 0)).min

private theorem first_none {m : Nat} (r w : Vec m) (active : Fin m → Bool)
    (h : first r active = none) : dot r (masked active w) = 0 := by
  have he : (Finset.univ.filter (fun i => active i = true ∧ r i ≠ 0)) = ∅ :=
    Finset.min_eq_top.mp h
  apply Finset.sum_eq_zero
  intro i _
  by_cases ha : active i = true
  · have hr : r i = 0 := by
      by_contra hn
      have hm : i∈Finset.univ.filter (fun i => active i = true ∧ r i ≠ 0) := by simp [ha,hn]
      simp [he] at hm
    simp [hr]
  · simp [masked,ha]

private theorem first_data {m : Nat} (r : Vec m) (active : Fin m → Bool) {j : Fin m}
    (h : first r active = some j) :
    active j = true ∧ r j ≠ 0 ∧ ∀ i, i<j → active i = true → r i = 0 := by
  let S := Finset.univ.filter (fun i => active i = true ∧ r i ≠ 0)
  have hm : j∈S := Finset.mem_of_min h
  obtain ⟨_,ha,hr⟩ := Finset.mem_filter.mp hm
  refine ⟨ha,hr,?_⟩
  intro i hij hi
  by_contra hn
  have hiS : i∈S := by simp [S,hi,hn]
  have hle := Finset.min_le hiS
  have hmin : S.min = (j : WithTop (Fin m)) := h
  rw [hmin] at hle
  exact (not_le_of_gt hij) (WithTop.coe_le_coe.mp hle)

def normalized {m : Nat} (r : Vec m) (j : Fin m) : Vec m := fun i => r i/r j

private theorem dot_normalized {m : Nat} (r z : Vec m) (j : Fin m) :
    dot (normalized r j) z = dot r z/r j := by
  simp only [dot,normalized,Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _; ring

/-- A valid discovered pivot is a unit triangular row after masking.
Its exact residual is the corresponding linear coordinate transformation. -/
theorem masked_pivot {m : Nat} (r : Vec m) (active : Fin m → Bool) (w : Vec m)
    {j : Fin m} (h : first r active = some j) :
    (masked active (normalized r j)) j = 1 ∧
    (∀ i, i<j → (masked active (normalized r j)) i = 0) ∧
    dot (masked active (normalized r j)) w = dot r (masked active w)/r j := by
  obtain ⟨ha,hr,hh⟩ := first_data r active h
  refine ⟨by simp [masked,normalized,ha,hr],?_,?_⟩
  · intro i hi; by_cases h : active i = true <;> simp [masked,normalized,h,hh i hi]
  · rw [←dot_normalized]
    apply Finset.sum_congr rfl
    intro i _
    cases h : active i <;> simp [masked,h]

/-- Row echelon conditions for pivots in chronological order. -/
def Echelon {m : Nat} : List (Pivot m) → Prop
  | [] => True
  | e::l => e.row e.col = 1 ∧ (∀ f∈l, f.row e.col = 0) ∧ Echelon l

private theorem preserve_zero {m : Nat} (q : Vec m) (l : List (Pivot m)) (j : Fin m)
    (hz : q j = 0) (hn : ∀ e∈l, e.row j = 0) : (reduce q l).1 j = 0 := by
  induction l generalizing q with
  | nil => exact hz
  | cons e l ih =>
    exact ih _ (by simp [subRow,hz,hn e List.mem_cons_self]) (fun e he => hn e (by simp [he]))

theorem eliminated {m : Nat} (q : Vec m) (l : List (Pivot m)) (hl : Echelon l) :
    ∀ e∈l, (reduce q l).1 e.col = 0 := by
  induction l generalizing q with
  | nil => simp
  | cons e l ih =>
    intro f hf
    rcases List.mem_cons.mp hf with h|h
    · subst f
      exact preserve_zero _ l e.col (by simp [subRow,hl.1]) hl.2.1
    · exact ih _ hl.2.2 f h

private theorem append_echelon {m : Nat} (l : List (Pivot m)) (e : Pivot m) (hl : Echelon l)
    (hdiag : e.row e.col = 1) (hz : ∀ f∈l, e.row f.col = 0) : Echelon (l++[e]) := by
  induction l with
  | nil => simp [Echelon,hdiag]
  | cons f l ih =>
    refine ⟨hl.1,?_,ih hl.2.2 (fun z hz' => hz z (by simp [hz']))⟩
    intro z h
    rcases List.mem_append.mp h with h|h
    · exact hl.2.1 z h
    · simpa using (List.mem_singleton.mp h ▸ hz f List.mem_cons_self : z.row f.col = 0)

def addPivot {m : Nat} (r : Vec m) (j : Fin m) (v : ℝ) : Pivot m := ⟨j,normalized r j,v⟩

theorem new_pivot {m : Nat} (q : Vec m) (l : List (Pivot m)) (hl : Echelon l)
    (active : Fin m → Bool) {j : Fin m} (hj : first (reduce q l).1 active = some j) (v : ℝ) :
    Echelon (l++[addPivot (reduce q l).1 j v]) ∧ (∀ e∈l, e.col ≠ j) := by
  have hr := (first_data _ _ hj).2.1
  refine ⟨append_echelon _ _ hl (by simp [addPivot,normalized,hr]) (by
    intro e he; simp [addPivot,normalized,eliminated q l hl e he]),?_⟩
  intro e he hc
  exact hr (hc ▸ eliminated q l hl e he)

def replaceRow {m : Nat} (M : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) (r : Vec m) :
    Matrix (Fin m) (Fin m) ℝ := fun i => if i=j then r else M i

structure State (m : Nat) where
  pivots : List (Pivot m)
  replies : List ℝ
  trans : Matrix (Fin m) (Fin m) ℝ

def initial (m : Nat) : State m := ⟨[],[],1⟩

/-- Each real-mode step computes an exact residual. The mock mode accesses
only the least active member of the support of the reduced row, and v at
that pivot. No other hidden membership or weight occurs in its output. -/
def step {m : Nat} (mock : Option (Vec m)) (active : Fin m → Bool) (w q : Vec m)
    (s : State m) : State m :=
  let r := (reduce q s.pivots).1
  let off := (reduce q s.pivots).2
  match first r active with
  | none => {s with replies := off::s.replies}
  | some j =>
    let val := match mock with
      | none => dot (normalized r j) (masked active w)
      | some v => v j
    { pivots := s.pivots ++ [addPivot r j val], replies := (off+r j*val)::s.replies,
      trans := replaceRow s.trans j (masked active (normalized r j)) }

def run {m : Nat} (mock : Option (Vec m)) (active : Fin m → Bool) (w : Vec m)
    (policy : List ℝ → Vec m) : Nat → State m
  | 0 => initial m
  | n+1 =>
    let prior := run mock active w policy n
    step mock active w (policy prior.replies) prior

private theorem earlier {m : Nat} (active : Fin m → Bool) (w q : Vec m) (s : State m) :
    ∀ e∈s.pivots, e∈(step none active w q s).pivots := by
  intro e he
  simp only [step]
  split <;> simp [he]

private theorem one_replay {m : Nat} (active : Fin m → Bool) (w q v : Vec m) (s : State m)
    (agree : ∀ e∈(step none active w q s).pivots, v e.col=e.value) :
    step (some v) active w q s = step none active w q s := by
  cases hj : first (reduce q s.pivots).1 active with
  | none => simp [step,hj]
  | some j =>
    have hh := agree (addPivot (reduce q s.pivots).1 j
      (dot (normalized (reduce q s.pivots).1 j) (masked active w))) (by simp [step,hj])
    change v j = dot (normalized (reduce q s.pivots).1 j) (masked active w) at hh
    simp [step,hj,hh]

theorem replay {m : Nat} (active : Fin m → Bool) (w v : Vec m) (policy : List ℝ → Vec m) (n : Nat)
    (agree : ∀ e∈(run none active w policy n).pivots, v e.col=e.value) :
    run (some v) active w policy n = run none active w policy n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := run none active w policy n
    have ha : ∀ e∈s.pivots, v e.col=e.value := fun e he => agree e (earlier _ _ _ _ e he)
    simp only [run]
    rw [ih ha]
    exact one_replay active w (policy s.replies) v s agree

def Invariant {m : Nat} (active : Fin m → Bool) (w : Vec m) (s : State m) :=
  Echelon s.pivots ∧
  (∀ e∈s.pivots, e.value = dot e.row (masked active w) ∧ dot (s.trans e.col) w = e.value) ∧
  s.trans.IsUpperTriangular ∧ (∀ i, s.trans i i = 1)

private theorem next_invariant {m : Nat} (active : Fin m → Bool) (w q : Vec m) (s : State m)
    (hs : Invariant active w s) : Invariant active w (step none active w q s) := by
  let r := (reduce q s.pivots).1
  cases hj : first r active with
  | none => simpa [step,r,hj,Invariant] using hs
  | some j =>
    let val := dot (normalized r j) (masked active w)
    have hnew := new_pivot q s.pivots hs.1 active hj val
    have hm := masked_pivot r active w hj
    have hr : r j ≠ 0 := (first_data r active hj).2.1
    have hh : dot (masked active (normalized r j)) w = val := by
      rw [hm.2.2]; exact (dot_normalized _ _ _).symm
    change Invariant active w _
    simp only [step,show (reduce q s.pivots).1=r from rfl, hj, Invariant]
    refine ⟨hnew.1,?_,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with he|he
      · obtain ⟨ha,hb⟩ := hs.2.1 e he
        exact ⟨ha,by simpa [replaceRow,hnew.2 e he] using hb⟩
      · have heq : e=addPivot r j val := List.mem_singleton.mp he
        subst e
        simpa [addPivot,replaceRow,val] using hh
    · intro i k hki
      by_cases hi : i=j
      · subst i; simpa [replaceRow] using hm.2.1 k hki
      · simpa [replaceRow,hi] using (hs.2.2.1 hki)
    · intro i
      by_cases hi : i=j
      · subst i; simpa [replaceRow] using hm.1
      · simpa [replaceRow,hi] using hs.2.2.2 i

theorem invariant {m : Nat} (active : Fin m → Bool) (w : Vec m) (policy : List ℝ → Vec m) (n : Nat) :
    Invariant active w (run none active w policy n) := by
  induction n with
  | zero =>
    simp [run,initial,Invariant,Echelon]
    intro i j hji
    simp [show i≠j from ne_of_gt hji]
  | succ n ih => exact next_invariant active w _ _ ih

/-- Replay derived from the actual elimination algorithm for arbitrary
adaptive decisions, rather than supplied as an external hypothesis. -/
theorem transformed_replay {m : Nat} (active : Fin m → Bool) (w : Vec m) (policy : List ℝ → Vec m)
    (n : Nat) :
    let s := run none active w policy n
    run (some (s.trans.mulVec w)) active w policy n = s ∧
      s.trans.IsUpperTriangular ∧ (∀ i, s.trans i i = 1) := by
  dsimp only
  have hh := invariant active w policy n
  exact ⟨replay active w _ policy n (fun e he => (hh.2.1 e he).2),hh.2.2⟩

theorem mock_irrel {m : Nat} (v : Vec m) (active : Fin m → Bool) (x y : Vec m)
    (policy : List ℝ → Vec m) (n : Nat) :
    run (some v) active x policy n = run (some v) active y policy n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,ih]
    simp only [step]

def exact {m : Nat} (active : Fin m → Bool) (w : Vec m) (policy : List ℝ → Vec m) : Nat → List ℝ
  | 0 => []
  | n+1 =>
    let past := exact active w policy n
    dot (policy past) (masked active w) :: past

private theorem next_exact {m : Nat} (active : Fin m → Bool) (w q : Vec m) (s : State m)
    (hs : Invariant active w s) :
    (step none active w q s).replies = dot q (masked active w) :: s.replies := by
  let r := (reduce q s.pivots).1
  have he := reduced_reply q (masked active w) s.pivots (fun e he => (hs.2.1 e he).1)
  cases hj : first r active with
  | none =>
    have hh := first_none r w active hj
    change dot q (masked active w) = _ + dot r (masked active w) at he
    rw [hh,add_zero] at he
    simp [step,show (reduce q s.pivots).1=r from rfl,hj,he]
  | some j =>
    have hr := (first_data r active hj).2.1
    rw [step]
    simp only [show (reduce q s.pivots).1=r from rfl,hj,List.cons.injEq,and_true]
    rw [dot_normalized,mul_div_cancel₀ _ hr]
    exact he.symm

theorem exact_replies {m : Nat} (active : Fin m → Bool) (w : Vec m) (policy : List ℝ → Vec m)
    (n : Nat) : (run none active w policy n).replies = exact active w policy n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,next_exact _ _ _ _ (invariant active w policy n),ih,exact]

/-- At the final triangularly transformed input the mock oracle exactly
reproduces all the genuine adaptive linear replies, including a protocol
whose future rows depend discontinuously on the exact real answers. -/
theorem mock_exact_transcript {m : Nat} (active : Fin m → Bool) (w : Vec m)
    (policy : List ℝ → Vec m) (n : Nat) :
    let M := (run none active w policy n).trans
    let mockState := run (some (M.mulVec w)) active 0 policy n
    mockState.replies = exact active w policy n ∧ mockState.trans = M ∧
      M.IsUpperTriangular ∧ (∀ i, M i i = 1) := by
  dsimp only
  obtain ⟨hr,ht,hd⟩ := transformed_replay active w policy n
  rw [mock_irrel _ active 0 w,hr]
  exact ⟨exact_replies active w policy n,rfl,ht,hd⟩

end
end PivotReplay
