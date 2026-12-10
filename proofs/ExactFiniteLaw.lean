import ExactInput
import ORFinitePolicy

/-! Exact finite representation of an arbitrary randomized estimator on a
specified finite input family. Even though reports are real, a fixed input
has finitely many possible answers to each query. A fixed depth and finite
terminal scores therefore give a finite set of possible expected scores. -/
namespace ExactFiniteLaw

open ExactInput ConditionalMass ConditionalTransfer MeasureTheory Finset
noncomputable section
open scoped Classical

variable {m : ℕ}

deriving instance Fintype for ConditionalMass.Query
deriving instance Fintype for ConditionalMass.Sample

private def possible (D : Distribution m) (t : Finset ℝ) : ℕ → Finset ℝ
  | 0 => t
  | b+1 => let v := possible D t b
           v ∪ univ.biUnion (fun q : Query m =>
             (Fintype.piFinset (fun _ : Sample m => v)).image
               (fun f => ∑ a ∈ names m, prob D.active D.weight q a * f a))

private theorem batch_mem (D : Distribution m) (t : Finset ℝ) (b : ℕ)
    (qs : List (Query m)) (h : qs.length ≤ b) (f : List (Reply m) → ℝ)
    (v : ∀ rs, f rs ∈ t) : SqrtEvalPolicy.batch D.active D.weight qs f ∈ possible D t b := by
  induction b generalizing qs f with
  | zero =>
    have : qs = [] := List.length_eq_zero_iff.mp (by omega)
    subst qs; exact v []
  | succ b ih =>
    cases qs with
    | nil =>
      apply mem_union_left
      exact ih [] (by simp) f v
    | cons q qs =>
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨q,mem_univ _,?_⟩
      apply mem_image.mpr
      refine ⟨fun a => SqrtEvalPolicy.batch D.active D.weight qs (fun rs => f (reported D.active D.weight q a::rs)),?_,rfl⟩
      apply Fintype.mem_piFinset.mpr
      intro a
      exact ih _ (by simpa using h) _ (fun rs => v _)

private def outcomes (D : Distribution m) (t : Finset ℝ) (b : ℕ) :=
  possible D (possible D t b) b

private theorem payoff_mem (D : Distribution m) (t : Finset ℝ) (b : ℕ)
    (p : SqrtEvalPolicy.Policy m ℝ) (h : p.first.length ≤ b) (hh : ∀ v, (p.second v).length ≤ b)
    (f : ℝ × ℕ → ℝ) (v : ∀ z (k:ℕ), k ≤ 2*b → f (z,k) ∈ t) :
    payoff D p f ∈ outcomes D t b := by
  apply batch_mem _ _ b _ h
  intro rs
  apply batch_mem _ _ b _ (hh rs)
  intro ss; exact v _ _ (by have := hh rs; omega)

private def values (D : Distribution m) :=
  outcomes D {0,1} (m+1) ×ˢ outcomes D ((range (2*(m+1)+1)).image (fun k : ℕ => (k:ℝ))) (m+1)

private def stats (D : Distribution m) (ε : ℝ) (p : SqrtEvalPolicy.Policy m ℝ) :
    {z // z ∈ values D} := by
  refine ⟨(risk D ε (capped p),expectedCost D (capped p)), mem_product.mpr ⟨?_,?_⟩⟩
  · exact payoff_mem D {0,1} _ _ (capped_widths p).1 (capped_widths p).2
      (fun z => if ε*size D < |z.1-size D| then 1 else 0) (by intro z k hk; dsimp; split <;> simp)
  · apply payoff_mem D _ _ _ (capped_widths p).1 (capped_widths p).2 (fun z => (z.2:ℝ))
    intro z k hk
    exact mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩

/-- On any fixed finite family of distributions, a finite law of capped
policies preserves both genuine error probabilities and expected submitted
widths of the capped strategy, simultaneously on every input. -/
theorem finite_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {I : Type} [Fintype I] (D : I → Distribution m) (ε : ℝ) (p : Ω → SqrtEvalPolicy.Policy m ℝ)
    (riskMeas : ∀ i, Measurable (fun ω => risk (D i) ε (capped (p ω))))
    (costMeas : ∀ i, Measurable (fun ω => expectedCost (D i) (capped (p ω)))) :
    ∃ (T : Type) (_ : Fintype T) (π : T → ℝ) (P : T → SqrtEvalPolicy.Policy m ℝ),
      (∀ t, 0 ≤ π t) ∧ (∑ t,π t = 1) ∧
      (∀ t, (P t).first.length ≤ m+1 ∧ ∀ h, ((P t).second h).length ≤ m+1) ∧
      ∀ i,
        (∑ t,π t*risk (D i) ε (P t)) = ∫ ω,risk (D i) ε (capped (p ω)) ∂μ ∧
        (∑ t,π t*expectedCost (D i) (P t)) = ∫ ω,expectedCost (D i) (capped (p ω)) ∂μ := by
  let raw ω := fun i => stats (D i) ε (p ω)
  let T := Set.range raw
  let tag (ω : Ω) : T := ⟨raw ω,ω,rfl⟩
  let rep (t : T) : Ω := t.property.choose
  let π (t : T) := μ.real {ω | tag ω = t}
  let P (t : T) := capped (p (rep t))
  have same (t : T) : raw (rep t) = t.val := t.property.choose_spec
  have meas (t : T) : MeasurableSet {ω | tag ω = t} := by
    have eq : {ω | tag ω = t} =
        ⋂ i : I, {ω | risk (D i) ε (capped (p ω)) = (t.val i).val.1} ∩
                 {ω | expectedCost (D i) (capped (p ω)) = (t.val i).val.2} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff,Subtype.ext_iff]
      rw [funext_iff]
      exact forall_congr' (fun i => Subtype.ext_iff.trans Prod.ext_iff)
    rw [eq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun (riskMeas i) measurable_const).inter
        (measurableSet_eq_fun (costMeas i) measurable_const)
  have hn := ORFinitePolicy.profile_expect μ tag meas (fun _ => 1)
  refine ⟨T,inferInstance,π,P,fun _ => measureReal_nonneg,by simpa [π] using hn.symm,
    fun t => capped_widths _,?_⟩
  intro i
  have h (t : T) : (stats (D i) ε (p (rep t))).val = (t.val i).val :=
    congrArg Subtype.val (congrFun (same t) i)
  constructor
  · have eq (t : T) : risk (D i) ε (P t) = (t.val i).val.1 := congrArg Prod.fst (h t)
    simp_rw [eq]
    exact (ORFinitePolicy.profile_expect μ tag meas (fun t => (t.val i).val.1)).symm
  · have eq (t : T) : expectedCost (D i) (P t) = (t.val i).val.2 := congrArg Prod.snd (h t)
    simp_rw [eq]
    exact (ORFinitePolicy.profile_expect μ tag meas (fun t => (t.val i).val.2)).symm

end
end ExactFiniteLaw
