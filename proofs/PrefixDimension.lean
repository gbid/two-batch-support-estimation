import FirstActive

namespace PrefixDimension
open FirstActive ConditionalCompile ConditionalMass PivotReplay ConditionalTransfer
noncomputable section

def prefixBits {m : ℕ} (k : ℕ) (i : Fin m) : Bool := decide (i.val<k)

/-- On prefixes any first-active call has at most two possible outputs,
regardless of the geometry or size of the query pool. -/
theorem binary_answer {m : ℕ} (s : Pool m) (k : ℕ) :
    oracle (prefixBits k) s=none ∨ oracle (prefixBits k) s=s.min := by
  let T := available (prefixBits k) s
  change (T.min : Option (Fin m))=none ∨ (T.min : Option (Fin m))=s.min
  cases ht : T.min with
  | top => exact Or.inl rfl
  | coe j =>
    right
    obtain ⟨hj,hk⟩ := Finset.mem_filter.mp (show j∈T from Finset.mem_of_min ht)
    obtain ⟨i,hi⟩ := Finset.min_of_mem hj
    have hl := Finset.min_le hj
    rw [hi] at hl
    have hij := WithTop.coe_le_coe.mp hl
    have hcut : (i:ℕ)<k := lt_of_le_of_lt (show (i:ℕ)≤j from hij) (of_decide_eq_true hk)
    have him : i∈T := Finset.mem_filter.mpr ⟨Finset.mem_of_min hi,decide_eq_true hcut⟩
    have h' := Finset.min_le him
    rw [ht] at h'
    have eq := le_antisymm hij (WithTop.coe_le_coe.mp h')
    subst j
    exact hi.symm

def covers {m d : ℕ} {α : Type} [DecidableEq α] : Tree m α d → Finset α
  | .done a => {a}
  | .read s next => covers (next none) ∪ covers (next s.min)

private theorem cover_card {m d : ℕ} {α : Type} [DecidableEq α] (tr : Tree m α d) :
    (covers tr).card≤2^d := by
  induction tr with
  | done a => simp [covers]
  | @read d s next ih =>
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2^d+2^d := Nat.add_le_add (ih none) (ih s.min)
      _ = _ := by ring

private theorem cover_mem {m d : ℕ} {α : Type} [DecidableEq α] (tr : Tree m α d) (k : ℕ) :
    runTree (oracle (prefixBits k)) tr∈covers tr := by
  induction tr with
  | done a => simp [runTree,covers]
  | read s next ih =>
    cases binary_answer s k with
    | inl h => simp [runTree,h,covers,ih]
    | inr h =>
      rw [runTree,h,covers]
      exact Finset.mem_union_right _ (ih s.min)

/-- For a fixed simulated tape, count how many different hidden prefix
indices arbitrary transcript postprocessing can identify correctly. -/
theorem mock_capacity {m : ℕ} (v : Vec m) (policy : Policy m) (t : ℕ) (K : Finset ℕ)
    (cut : ℕ → ℕ) (out : List (Reply m) → ℕ) :
    (K.filter (fun k => out (mockTrace (prefixBits (cut k)) v policy t)=k)).card ≤ 2^(3*t) := by
  classical
  obtain ⟨tr,htr⟩ := first_active_tree v policy t
  have sub : K.filter (fun k => out (mockTrace (prefixBits (cut k)) v policy t)=k) ⊆ (covers tr).image out := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    exact Finset.mem_image.mpr ⟨_,cover_mem tr (cut k),(congrArg out (htr _)).trans h⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (cover_card tr))

/-- On a common finite rational prior, the sum of genuine-oracle success
probabilities for identifying prefix indices is at most the capacity of
three binary comparisons per query, up to arbitrary finite-grid slack. -/
theorem true_capacity {m P : ℕ} (hP : 2≤P) (t : ℕ) :
    ∃ D R : ℕ, 0<D ∧ 4*m+1<R ∧ ∀ (policy : Policy m) (K : Finset ℕ) (cut : ℕ → ℕ) (out : List (Reply m) → ℕ),
      let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
      let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
      (∑ k∈K,∑ u∈B,trueEvent (prefixBits (cut k)) (W u) policy (fun h => out h=k) [] t)*(P:ℝ) ≤
        ((2:ℝ)^(3*t)*P+K.card*(2*m+1))*B.card := by
  classical
  obtain ⟨D,R,hD,hR,hcomp⟩ := true_oracle_simulation (m:=m) hP t
  refine ⟨D,R,hD,hR,?_⟩
  intro policy K cut out
  let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
  let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
  let hit (k : ℕ) (v : Fin m → ℤ) := out (mockTrace (prefixBits (cut k)) (W v) policy t)=k
  have count : (∑ k∈K,(B.filter (hit k)).card) ≤ B.card*2^(3*t) := by
    calc
      _ = ∑ k∈K,∑ v∈B,if hit k v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.natCast_card_filter (R:=ℕ) (hit k) B
      _ = ∑ v∈B,∑ k∈K,if hit k v then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _v∈B,2^(3*t) := by
        apply Finset.sum_le_sum
        intro v _
        simpa [hit,Finset.sum_boole] using mock_capacity (W v) policy t K cut out
      _ = _ := by simp
  have count' : (∑ k∈K,((B.filter (hit k)).card:ℝ)) ≤ B.card*(2:ℝ)^(3*t) := by exact_mod_cast count
  have hc k := hcomp (prefixBits (cut k)) policy (fun h => out h=k)
  have hs := Finset.sum_le_sum (s:=K) (fun k _ => hc k)
  change (∑ k∈K, (∑ u∈B,trueEvent (prefixBits (cut k)) (W u) policy (fun h => out h=k) [] t)*(P:ℝ)) ≤
    ∑ k∈K,(((B.filter (hit k)).card:ℝ)*P+(2*m+1)*B.card) at hs
  rw [←Finset.sum_mul,Finset.sum_add_distrib,←Finset.sum_mul] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  change (∑ k∈K,∑ u∈B,trueEvent (prefixBits (cut k)) (W u) policy (fun h => out h=k) [] t)*(P:ℝ) ≤ _
  have hh := mul_le_mul_of_nonneg_right count' (Nat.cast_nonneg (α:=ℝ) P)
  linarith

end
end PrefixDimension
