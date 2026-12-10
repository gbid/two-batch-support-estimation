import EvalRepeatedScan
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A fixed finite menu of actual conditional queries is simulated on the
accepted slots of a single chronological scan. Policies using the menu may
handle the two exact real probabilities arbitrarily. -/

namespace EvalBatchReplay

open ConditionalMass ConditionalCompile EvalSlotOracle EvalWitnessScan EvalPivotScan PivotReplay

variable {b n m : ℕ}

noncomputable section
open scoped Classical

abbrev Base (b : ℕ) := ℝ × (Fin b → ℝ)

def columns (qs : Fin b → Query n) (i : Fin n) : Base b := (-1,fun j => raw (qs j) i)

def pools (qs : Fin b → Query n) : Finset (Pool n) := Finset.univ.image (fun j => (qs j).pool)

def slotPools (label : Label m n) (qs : Fin b → Query n) :=
  EvalRepeatedScan.poolSlots label (pools qs)

private theorem pool_mem (label : Label m n) (qs : Fin b → Query n) (j : Fin b) :
    (liftQuery label (qs j)).pool ∈ slotPools label qs := by
  apply Finset.mem_image_of_mem
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

private theorem min_witness (a : Bits m) (Q : Finset (Pool m)) (q : Query m)
    (hq : q.pool ∈ Q) {i : Fin m} (hm : (available a q.pool).min = some i) :
    i ∈ witnesses a Q := by
  have data := Finset.mem_filter.mp (Finset.mem_of_min hm)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,data.2,q.pool,hq,data.1,?_⟩
  intro k hk hki hak
  exact hki.not_ge (Finset.min_le_of_eq (Finset.mem_filter.mpr ⟨hk,hak⟩) hm)

private theorem same_name {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : Bits m) (Q : Finset (Pool m)) (col : Fin m → V) (q : Query m) (hq : q.pool ∈ Q) :
    trueCanonicalName (prune col a Q) q = trueCanonicalName a q := by
  unfold trueCanonicalName
  suffices hh : (available (prune col a Q) q.pool).min = (available a q.pool).min by rw [hh]
  have sub : available (prune col a Q) q.pool ⊆ available a q.pool := by
    intro i hi
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,prune_sub col a Q i ha⟩
  apply le_antisymm _ (Finset.min_mono sub)
  cases eq : (available a q.pool).min with
  | top => exact le_top
  | coe i =>
    have data := Finset.mem_filter.mp (Finset.mem_of_min eq)
    exact Finset.min_le (Finset.mem_filter.mpr ⟨data.1,
      witness_selected col a _ i data.2 (min_witness a Q q hq eq)⟩)

private theorem point_supported (a : Bits m) (Q : Finset (Pool m)) (q : Query m)
    (hq : q.pool ∈ Q) (label : Label m n) (qs : Fin b → Query n) :
    ∃ L : (Base b × Tags m) →ₗ[ℝ] ℝ, ∀ i, raw (asPoint (trueCanonicalName a q)) i =
      L (augmented (columns qs ∘ label) (witnesses a Q) i) := by
  cases h : q.includeAnchor with
  | true =>
    exact ⟨(LinearMap.fst ℝ ℝ _).comp (LinearMap.fst ℝ _ _),fun i =>
      by simp [trueCanonicalName,h,asPoint,raw,row,augmented,columns]⟩
  | false =>
    simp only [trueCanonicalName,h,Bool.false_eq_true,↓reduceIte]
    cases eq : (available a q.pool).min with
    | top => exact ⟨0,fun i => by simp [asPoint,raw,row]⟩
    | coe j =>
      have hw := min_witness a Q q hq eq
      refine ⟨(Finsupp.lapply j).comp (LinearMap.snd ℝ _ _),?_⟩
      intro i
      by_cases he : i = j
      · subst i; simp [asPoint,raw,row,augmented,hw]
      · by_cases hi : i ∈ witnesses a Q <;> simp [asPoint,raw,row,augmented,hi,he]

private theorem raw_supported (label : Label m n) (qs : Fin b → Query n)
    (W : Finset (Fin m)) (j : Fin b) :
    ∃ L : (Base b × Tags m) →ₗ[ℝ] ℝ, ∀ i, raw (liftQuery label (qs j)) i =
      L (augmented (columns qs ∘ label) W i) := by
  refine ⟨((LinearMap.proj j).comp (LinearMap.snd ℝ ℝ _)).comp (LinearMap.fst ℝ _ _),?_⟩
  intro i
  simp [augmented,columns,raw,row,liftQuery]; rfl

private theorem decode_eq {a a' : Bits m} (p : Policy m)
    (h : ∀ l, trueCanonicalName a' (p l) = trueCanonicalName a (p l)) (rs : List ℝ) :
    decode a' p rs = decode a p rs := by
  induction rs using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons t u r ih => simp only [decode,ih,h]

/-- Every event on a fixed-menu branch is a function of its chronological
column pivots, known sample witnesses, and the virtual weights at those pivots. -/
theorem mock_menu (label : Label m n) (qs : Fin b → Query n) (a : Bits m)
    (p : Policy m) (menu : ∀ l, ∃ j, p l = liftQuery label (qs j)) (v v' : Vec m)
    (keep : ∀ i, prune (columns qs ∘ label) a (slotPools label qs) i = true → v i = v' i)
    (t : ℕ) :
    mockTrace a v p t =
      mockTrace (prune (columns qs ∘ label) a (slotPools label qs)) v' p t := by
  let col := columns qs ∘ label
  let Q := slotPools label qs
  let g := prune col a Q
  have pool_ok (h) : (p h).pool ∈ Q := by
    obtain ⟨j,hj⟩ := menu h
    rw [hj]; exact pool_mem label qs j
  have names (h) : trueCanonicalName g (p h) = trueCanonicalName a (p h) :=
    same_name a Q col (p h) (pool_ok h)
  have dec_eq := decode_eq p names
  have n_eq : numericPolicy g p = numericPolicy a p := by
    funext l
    simp [numericPolicy, dec_eq,names]
  have span_ok (h) : ∃ L : (Base b × Tags m) →ₗ[ℝ] ℝ, ∀ i,
      numericPolicy a p h i = L (augmented col (witnesses a Q) i) := by
    unfold numericPolicy
    split
    · obtain ⟨j,hj⟩ := menu (decode a p h)
      rw [hj]; exact raw_supported label qs _ j
    · exact point_supported a Q _ (pool_ok _) label qs
  have eq := (replay_selected a (augmented col (witnesses a Q)) 0 v v'
    (numericPolicy a p) span_ok keep (2*t)).2
  change decode a p _ = decode g p _
  rw [n_eq,dec_eq,eq]; rfl

theorem public_fixed_menu (label : Label m n) (qs : Fin b → Query n) (x : Bits m)
    (p : Policy n) (menu : ∀ l, ∃ j, p l = qs j) (v : Vec m) (t : ℕ) :
    mockTrace (firstOnly label x) v (liftPolicy label p) t =
      mockTrace (EvalRepeatedScan.scan label (columns qs) (pools qs) x m) v (liftPolicy label p) t := by
  rw [EvalRepeatedScan.scan_exact]
  apply mock_menu _ qs _ _ _ _ _ (fun _ _ => rfl)
  intro h
  obtain ⟨j,hj⟩ := menu (h.map (mapReply label))
  exact ⟨j,by simp [liftPolicy,hj]⟩

/-- At most two successes per query plus the anchor normalization row. -/
theorem public_hit_bound (label : Label m n) (qs : Fin b → Query n) (x : Bits m) :
    (Finset.univ.filter (fun j => x j = true ∧
      EvalRepeatedScan.inspect label (columns qs) x (pools qs) j)).card ≤ 2*b+1 := by
  have h := EvalRepeatedScan.hit_bound label (columns qs) x (pools qs)
  have hp : (pools qs).card ≤ b := by simpa [pools] using
    (Finset.card_image_le (s:=Finset.univ) (f:=fun j => (qs j).pool))
  simp [Base,Module.finrank_prod] at h
  omega

end
end EvalBatchReplay
