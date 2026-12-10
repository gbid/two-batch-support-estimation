import EvalPivotScan
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Online meaning of the static augmented witness matrix. Its singleton rows
exclude each earlier witness column from linear combinations at subsequent
labels. A retrospective witness set is therefore only used through its prefix. -/

namespace EvalWitnessScan

open EvalPivotScan

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable section
open scoped Classical

abbrev Tags (m : ℕ) := Fin m →₀ ℝ

def augmented (col : Fin m → V) (witness : Finset (Fin m)) (i : Fin m) : V × Tags m :=
  (col i, if i ∈ witness then Finsupp.single i 1 else 0)

def ordinaryBefore (col : Fin m → V) (active : Fin m → Bool) (witness : Finset (Fin m))
    (j : Fin m) : Submodule ℝ V :=
  Submodule.span ℝ (col '' {i | i < j ∧ active i = true ∧ i ∉ witness})

private def removeTagged (col : Fin m → V) : (V × Tags m) →ₗ[ℝ] V :=
  LinearMap.fst ℝ V _ - (Finsupp.linearCombination ℝ col).comp (LinearMap.snd ℝ V _)

/-- Membership in the final earlier column span at a nonwitness is determined
by *only* earlier active nonwitnesses, in the unaugmented row space. -/
theorem nonwitness_span (col : Fin m → V) (active : Fin m → Bool)
    (witness : Finset (Fin m)) (j : Fin m) (hj : j ∉ witness) :
    augmented col witness j ∈ earlierSpan active (augmented col witness) j ↔
      col j ∈ ordinaryBefore col active witness j := by
  let P := ordinaryBefore col active witness j
  let Q := earlierSpan active (augmented col witness) j
  have forth : Q ≤ P.comap (removeTagged col) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,⟨hi,ha⟩,rfl⟩
    change removeTagged col (augmented col witness i) ∈ P
    by_cases hw : i ∈ witness
    · simp [augmented,hw,removeTagged]
    · simp [augmented,hw,removeTagged]
      exact Submodule.subset_span ⟨i,⟨hi,ha,hw⟩,rfl⟩
  have back : P ≤ Q.comap (LinearMap.inl ℝ V (Tags m)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,⟨hi,ha,hw⟩,rfl⟩
    change (col i,0) ∈ Q
    rw [←show augmented col witness i = (col i,0) from by simp [augmented,hw]]
    exact Submodule.subset_span ⟨i,⟨hi,ha⟩,rfl⟩
  constructor
  · intro h
    have := forth h
    change removeTagged col (augmented col witness j) ∈ P at this
    simpa [augmented,hj,removeTagged] using this
  · intro h
    have hh := back h
    simpa [augmented,hj] using (show (col j,0) ∈ Q from hh)

/-- The fresh singleton coordinate selects every retained witness. -/
theorem witness_selected (col : Fin m → V) (active : Fin m → Bool)
    (witness : Finset (Fin m)) (j : Fin m) (ha : active j = true) (hj : j ∈ witness) :
    selected active (augmented col witness) j = true := by
  let f : (V × Tags m) →ₗ[ℝ] ℝ := (Finsupp.lapply j).comp (LinearMap.snd ℝ V _)
  apply leading_selected active (augmented col witness) f j ha
  · simp [f,augmented,hj]
  · intro i hi _
    by_cases hw : i ∈ witness <;> simp [f,augmented,hw,hi.ne]

/-- At each retained candidate the fully augmented matrix can be scanned before
the remaining witnesses are known. Testing a new witness always records it; other
candidates can extend the span of previous active nonwitnesses. -/
theorem online_test (col : Fin m → V) (active : Fin m → Bool) (witness : Finset (Fin m))
    (j : Fin m) : selected active (augmented col witness) j = true ↔
      active j = true ∧ (j ∈ witness ∨ col j ∉ ordinaryBefore col active witness j) := by
  classical
  by_cases hw : j ∈ witness
  · constructor
    · intro h
      exact ⟨(of_decide_eq_true h).1,Or.inl hw⟩
    · intro h
      exact witness_selected col active witness j h.1 hw
  · simp [selected,hw,nonwitness_span col active witness j hw]

private theorem ordinary_independent (col : Fin m → V) (active : Fin m → Bool)
    (witness s : Finset (Fin m))
    (ok : ∀ i ∈ s, active i = true ∧ i ∉ witness ∧ col i ∉ ordinaryBefore col active witness i) :
    LinearIndepOn ℝ col (↑s : Set (Fin m)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s lt ih =>
    have hjs : j ∉ s := fun hj => (lt j hj).false
    rw [Finset.coe_insert, linearIndepOn_insert hjs]
    refine ⟨ih (fun i hi => ok i (Finset.mem_insert_of_mem hi)), ?_⟩
    have sub : Submodule.span ℝ (col '' (s : Set (Fin m))) ≤ ordinaryBefore col active witness j :=
      Submodule.span_mono (Set.image_mono (fun i hi =>
        ⟨lt i hi, (ok i (Finset.mem_insert_of_mem hi)).1, (ok i (Finset.mem_insert_of_mem hi)).2.1⟩))
    exact fun h => (ok j (Finset.mem_insert_self _ _)).2.2 (sub h)

/-- The pathwise number of successful discoveries uses the number of named
witnesses plus the original row dimension, independently of the size of the
singleton coordinate space. -/
theorem selected_card [FiniteDimensional ℝ V] (col : Fin m → V) (active : Fin m → Bool)
    (witness : Finset (Fin m)) :
    (Finset.univ.filter (fun i => selected active (augmented col witness) i = true)).card ≤
      witness.card + Module.finrank ℝ V := by
  classical
  let hit := Finset.univ.filter (fun i => selected active (augmented col witness) i = true)
  let rest := hit \ witness
  have good (i : Fin m) (hi : i ∈ rest) :
      active i = true ∧ i ∉ witness ∧ col i ∉ ordinaryBefore col active witness i := by
    obtain ⟨mem,hw⟩ := Finset.mem_sdiff.mp hi
    have hh := (online_test col active witness i).mp (Finset.mem_filter.mp mem).2
    exact ⟨hh.1,hw,hh.2.resolve_left hw⟩
  have li := ordinary_independent col active witness rest good
  have hcard : rest.card ≤ Module.finrank ℝ V := by
    simpa [LinearIndepOn] using li.fintype_card_le_finrank
  have sub : hit ⊆ witness ∪ rest := by
    intro i hi
    by_cases hw : i ∈ witness
    · exact Finset.mem_union_left _ hw
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hw⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hcard _))

abbrev Pool (m : ℕ) := Finset (Fin m)

def needsName (active : Fin m → Bool) (pools : Finset (Pool m)) (j : Fin m) : Prop :=
  ∃ q ∈ pools, j ∈ q ∧ ∀ i ∈ q, i < j → active i ≠ true

def witnesses (active : Fin m → Bool) (pools : Finset (Pool m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j => active j = true ∧ needsName active pools j)

private theorem witness_iff (active : Fin m → Bool) (pools : Finset (Pool m)) (j : Fin m) :
    j ∈ witnesses active pools ↔ active j = true ∧ needsName active pools j := by simp [witnesses]

private theorem needs_past (pools : Finset (Pool m)) {a b : Fin m → Bool} {j : Fin m}
    (h : ∀ i < j, a i = b i) : needsName a pools j ↔ needsName b pools j := by
  constructor <;> rintro ⟨q,hq,hj,hprev⟩ <;> refine ⟨q,hq,hj,?_⟩
  · intro i hi hij
    simpa only [←h i hij] using hprev i hi hij
  · intro i hi hij
    simpa only [h i hij] using hprev i hi hij

theorem witnesses_card (active : Fin m → Bool) (pools : Finset (Pool m)) :
    (witnesses active pools).card ≤ pools.card := by
  classical
  let W := witnesses active pools
  have pick (i : W) : ∃ q ∈ pools, i.val ∈ q ∧ ∀ j ∈ q, j < i.val → active j ≠ true :=
    ((witness_iff active pools i).mp i.property).2
  let f (i : W) : pools := ⟨(pick i).choose, (pick i).choose_spec.1⟩
  have spec (i : W) : i.val ∈ (f i).val ∧ ∀ j ∈ (f i).val, j < i.val → active j ≠ true :=
    (pick i).choose_spec.2
  refine Finset.card_le_card_of_injective (f:=f) ?_
  intro i j eq
  have ne (u v : W) (he : f u = f v) : ¬u.val < v.val := by
    intro huv
    have hm : u.val ∈ (f v).val := he ▸ (spec u).1
    exact (spec v).2 u hm huv ((witness_iff active pools u).mp u.property).1
  exact Subtype.ext (le_antisymm (not_lt.mp (ne j i eq.symm)) (not_lt.mp (ne i j eq)))

/-- The scan may decide whether to inspect a bit before seeing it. -/
noncomputable def eligible (col : Fin m → V) (active : Fin m → Bool) (pools : Finset (Pool m)) (j : Fin m) : Prop :=
  needsName active pools j ∨ col j ∉ ordinaryBefore col active (witnesses active pools) j

theorem eligible_past (col : Fin m → V) (pools : Finset (Pool m)) {a b : Fin m → Bool}
    {j : Fin m} (h : ∀ i < j, a i = b i) : eligible col a pools j ↔ eligible col b pools j := by
  have sets : {i | i < j ∧ a i = true ∧ i ∉ witnesses a pools} =
      {i | i < j ∧ b i = true ∧ i ∉ witnesses b pools} := by
    ext i
    by_cases hi : i < j
    · have hp := needs_past pools (j:=i) (fun u hu => h u (hu.trans hi))
      simp [hi,h i hi,witness_iff,hp]
    · simp [hi]
  simp only [eligible, ordinaryBefore, sets, needs_past pools h]

theorem selected_iff_probe_hit (col : Fin m → V) (active : Fin m → Bool)
    (pools : Finset (Pool m)) (j : Fin m) :
    selected active (augmented col (witnesses active pools)) j = true ↔
      active j = true ∧ eligible col active pools j := by
  rw [online_test,witness_iff,eligible]
  tauto

theorem successful_probe_bound [FiniteDimensional ℝ V] (col : Fin m → V)
    (active : Fin m → Bool) (pools : Finset (Pool m)) :
    (Finset.univ.filter (fun j => active j = true ∧ eligible col active pools j)).card ≤
      pools.card + Module.finrank ℝ V := by
  classical
  simpa only [selected_iff_probe_hit] using
    (selected_card col active (witnesses active pools)).trans
      (Nat.add_le_add_right (witnesses_card active pools) _)

def prune (col : Fin m → V) (a : Fin m → Bool) (qs : Finset (Pool m)) :=
  selected a (augmented col (witnesses a qs))

theorem prune_sub (col : Fin m → V) (a : Fin m → Bool) (qs : Finset (Pool m)) (i : Fin m)
    (h : prune col a qs i = true) : a i = true := ((selected_iff_probe_hit _ _ _ _).mp h).1

private theorem early_witness (a : Fin m → Bool) (qs : Finset (Pool m)) {q : Pool m}
    (hq : q ∈ qs) {j i : Fin m} (hi : i ∈ q) (ha : a i = true) (hle : i < j) :
    ∃ k ∈ q, k < j ∧ k ∈ witnesses a qs := by
  let s := q.filter (fun k => a k = true)
  have imem : i ∈ s := Finset.mem_filter.mpr ⟨hi,ha⟩
  obtain ⟨k,hk⟩ := Finset.min_of_mem imem
  have kmem := Finset.mem_filter.mp (Finset.mem_of_min hk)
  refine ⟨k,kmem.1,lt_of_le_of_lt (Finset.min_le_of_eq imem hk) hle,(witness_iff _ _ _).mpr ?_⟩
  refine ⟨kmem.2,q,hq,kmem.1,?_⟩
  intro t ht htk hat
  exact htk.not_ge (Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨ht,hat⟩) hk)

theorem needs_prune (col : Fin m → V) (a : Fin m → Bool) (qs : Finset (Pool m)) (j : Fin m) :
    needsName (prune col a qs) qs j ↔ needsName a qs j := by
  constructor
  · rintro ⟨q,hq,hj,hprev⟩
    refine ⟨q,hq,hj,?_⟩
    intro i hi hij ha
    obtain ⟨k,hk,hkj,hw⟩ := early_witness a qs hq hi ha hij
    exact hprev k hk hkj (witness_selected col a _ k ((witness_iff _ _ _).mp hw).1 hw)
  · rintro ⟨q,hq,hj,hprev⟩
    exact ⟨q,hq,hj, fun i hi hij h => hprev i hi hij (prune_sub col a qs i h)⟩

theorem witnesses_prune (col : Fin m → V) (a : Fin m → Bool) (qs : Finset (Pool m)) :
    witnesses (prune col a qs) qs = witnesses a qs := by
  ext i
  rw [witness_iff,witness_iff,needs_prune]
  constructor
  · exact fun h => ⟨prune_sub col a qs i h.1,h.2⟩
  · intro h
    exact ⟨witness_selected col a _ i h.1 ((witness_iff _ _ _).mpr h),h.2⟩

theorem ordinary_prune (col : Fin m → V) (a : Fin m → Bool) (qs : Finset (Pool m)) (j : Fin m) :
    ordinaryBefore col (prune col a qs) (witnesses a qs) j =
      ordinaryBefore col a (witnesses a qs) j := by
  let W := witnesses a qs
  let target := ordinaryBefore col (prune col a qs) W j
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono fun i h => ⟨h.1,prune_sub col a qs i h.2.1,h.2.2⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,⟨hij,ha,hw⟩,rfl⟩
    change col i ∈ target
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases good : prune col a qs i = true
      · exact Submodule.subset_span ⟨i,⟨hij,good,hw⟩,rfl⟩
      · have dep : col i ∈ ordinaryBefore col a W i := by
          by_contra outside
          exact good ((online_test _ _ _ _).mpr ⟨ha,Or.inr outside⟩)
        have subst : ordinaryBefore col a W i ≤ target := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k,⟨hk, hka, hkw⟩,rfl⟩
          exact ih k hk (hk.trans hij) hka hkw
        exact subst dep

/-- All future eligibility decisions are unchanged after discarding every
unrecorded bit. Together with prefix causality this gives a genuine scan. -/
theorem eligible_prune (col : Fin m → V) (a : Fin m → Bool) (qs : Finset (Pool m)) (j : Fin m) :
    eligible col (prune col a qs) qs j ↔ eligible col a qs j := by
  simp only [eligible,needs_prune,witnesses_prune,ordinary_prune]

end
end EvalWitnessScan
