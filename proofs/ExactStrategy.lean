import ExactFiniteLaw

/-! Measurability in the private seed for a two-batch numerical policy.
For a fixed input all query responses have finite support. It is enough
that designs and numerical estimates are measurable on every fixed history. -/
namespace ExactStrategy
open ExactInput ConditionalMass ConditionalTransfer MeasureTheory Finset
noncomputable section
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

def fibers {ι : Type*} (f : Ω → ι) := ∀ j, MeasurableSet {ω | f ω = j}

structure Admissible (p : Ω → SqrtEvalPolicy.Policy m ℝ) : Prop where
  first : fibers (fun ω => (p ω).first)
  second : ∀ h, fibers (fun ω => (p ω).second h)
  estimate : ∀ h k, Measurable (fun ω => (p ω).estimate h k)

private theorem choose_meas {ι V : Type*} [Countable ι] [MeasurableSpace V]
    {f : Ω → ι} (hf : fibers f) (g : ι → Ω → V) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun ω => g (f ω) ω) := by
  intro u hu
  have eq : (fun ω => g (f ω) ω) ⁻¹' u = ⋃ i, {ω | f ω = i} ∩ g i ⁻¹' u := by
    ext ω; simp
  rw [eq]
  exact MeasurableSet.iUnion (fun i => (hf i).inter (hg i hu))

private theorem choose_set {ι : Type*} [Countable ι]
    {f : Ω → ι} (hf : fibers f) (P : ι → Ω → Prop) (hP : ∀ i, MeasurableSet {ω | P i ω}) :
    MeasurableSet {ω | P (f ω) ω} := by
  have eq : {ω | P (f ω) ω} = ⋃ i, {ω | f ω = i} ∩ {ω | P i ω} := by
    ext ω; simp
  rw [eq]
  exact MeasurableSet.iUnion (fun i => (hf i).inter (hP i))

theorem admissible_cap {p : Ω → SqrtEvalPolicy.Policy m ℝ} (hp : Admissible p) :
    Admissible (fun ω => capped (p ω)) := by
  constructor
  · intro j
    apply choose_set hp.first (fun qs _ => (if (census m).length < qs.length then census m else qs) = j)
    intro qs; exact MeasurableSet.const _
  · intro h j
    apply choose_set hp.first (fun qs ω => (if (census m).length < qs.length then []
      else if (census m).length < ((p ω).second h).length then census m else (p ω).second h) = j)
    intro qs
    apply choose_set (hp.second h) (fun rs _ => (if (census m).length < qs.length then []
      else if (census m).length < rs.length then census m else rs) = j)
    intro rs; exact MeasurableSet.const _
  · intro h k
    apply choose_meas hp.first (fun qs ω => if (census m).length < qs.length then decode h
      else if (census m).length < ((p ω).second h).length then decode k else (p ω).estimate h k)
    intro qs
    apply choose_meas (hp.second h) (fun rs ω => if (census m).length < qs.length then decode h
      else if (census m).length < rs.length then decode k else (p ω).estimate h k)
    intro rs
    split_ifs <;> first | exact measurable_const | exact hp.estimate h k

private theorem batch_meas (D : Distribution m) (qs : List (Query m))
    (f : List (Reply m) → Ω → ℝ) (hf : ∀ rs, Measurable (f rs)) :
    Measurable (fun ω => SqrtEvalPolicy.batch D.active D.weight qs (fun rs => f rs ω)) := by
  induction qs generalizing f with
  | nil => exact hf []
  | cons q qs ih =>
    apply Finset.measurable_fun_sum
    intro a _
    exact measurable_const.mul (ih _ (fun rs => hf _))

theorem payoff_meas (D : Distribution m) {p : Ω → SqrtEvalPolicy.Policy m ℝ} (hp : Admissible p)
    (f : ℝ × ℕ → ℝ) (hf : ∀ k, Measurable (fun z => f (z,k))) :
    Measurable (fun ω => payoff D (p ω) f) := by
  apply choose_meas hp.first (fun qs ω => SqrtEvalPolicy.batch D.active D.weight qs
    (fun h => SqrtEvalPolicy.batch D.active D.weight ((p ω).second h)
      (fun rs => f ((p ω).estimate h rs,qs.length+((p ω).second h).length))))
  intro qs; apply batch_meas; intro h
  apply choose_meas (hp.second h) (fun l ω => SqrtEvalPolicy.batch D.active D.weight l
    (fun rs => f ((p ω).estimate h rs,qs.length+l.length)))
  intro l; apply batch_meas; intro rs
  exact (hf _).comp (hp.estimate h rs)

theorem risk_meas (D : Distribution m) {p : Ω → SqrtEvalPolicy.Policy m ℝ} (hp : Admissible p) (ε : ℝ) :
    Measurable (fun ω => risk D ε (p ω)) := by
  apply payoff_meas D hp
  intro k
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.sub measurable_const).abs)
    measurable_const measurable_const

theorem cost_meas (D : Distribution m) {p : Ω → SqrtEvalPolicy.Policy m ℝ} (hp : Admissible p) :
    Measurable (fun ω => expectedCost D (p ω)) :=
  payoff_meas D hp _ (fun k => (measurable_const (a:=(k:ℝ)) : Measurable (fun _ : ℝ => (k:ℝ))))

private theorem batch_interval (D : Distribution m) (qs : List (Query m)) (f : List (Reply m) → ℝ)
    {lo hi : ℝ} (h : ∀ rs, lo ≤ f rs ∧ f rs ≤ hi) :
    lo ≤ SqrtEvalPolicy.batch D.active D.weight qs f ∧ SqrtEvalPolicy.batch D.active D.weight qs f ≤ hi := by
  have l := batch_mono D qs (fun _ => lo) f (fun rs => (h rs).1)
  have r := batch_mono D qs f (fun _ => hi) (fun rs => (h rs).2)
  simpa only [SqrtEvalPolicy.batch_const] using And.intro l r

theorem risk_interval (D : Distribution m) (p : SqrtEvalPolicy.Policy m ℝ) (ε : ℝ) :
    0 ≤ risk D ε p ∧ risk D ε p ≤ 1 := by
  apply batch_interval; intro h; apply batch_interval; intro rs
  dsimp; split <;> norm_num

theorem cost_nonneg (D : Distribution m) (p : SqrtEvalPolicy.Policy m ℝ) : 0 ≤ expectedCost D p := by
  have inner (h : List (Reply m)) :
      0 ≤ SqrtEvalPolicy.batch D.active D.weight (p.second h)
        (fun _ => ((p.first.length+(p.second h).length:ℕ):ℝ)) := by
    rw [SqrtEvalPolicy.batch_const]; positivity
  simpa only [expectedCost,payoff,SqrtEvalPolicy.payoff,SqrtEvalPolicy.batch_const] using
    batch_mono D p.first (fun _ => 0) _ inner

/-- A single finite law of capped policies suffices simultaneously on all
specified hard inputs. The risk and width assumptions here refer to the
original submitted policy. -/
theorem hard_family {I : Type} [Fintype I] (D : I → Distribution m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω → SqrtEvalPolicy.Policy m ℝ} (hp : Admissible p)
    {ε δ Q : ℝ} (he : 0 ≤ ε)
    (accurate : ∀ i, (∫ ω,risk (D i) ε (p ω) ∂μ) ≤ δ)
    (finiteCost : ∀ i, Integrable (fun ω => expectedCost (D i) (p ω)) μ)
    (budget : ∀ i, (∫ ω,expectedCost (D i) (p ω) ∂μ) ≤ Q) :
    ∃ (T : Type) (_ : Fintype T) (π : T → ℝ) (P : T → SqrtEvalPolicy.Policy m ℝ),
      (∀ t, 0 ≤ π t) ∧ (∑ t,π t = 1) ∧
      (∀ t,(P t).first.length ≤ m+1 ∧ ∀ h, ((P t).second h).length ≤ m+1) ∧ ∀ i,
      (∑ t,π t*risk (D i) ε (P t)) ≤ δ ∧ (∑ t,π t*expectedCost (D i) (P t)) ≤ Q := by
  obtain ⟨T,inst,π,P,pos,norm,widths,eq⟩ := ExactFiniteLaw.finite_law μ D ε p
    (fun i => risk_meas _ (admissible_cap hp) _) (fun i => cost_meas _ (admissible_cap hp))
  refine ⟨T,inst,π,P,pos,norm,widths,?_⟩
  intro i
  rw [(eq i).1,(eq i).2]
  have ri (s : Ω → SqrtEvalPolicy.Policy m ℝ) (hs : Admissible s) :
      Integrable (fun ω => risk (D i) ε (s ω)) μ := by
    apply (integrable_const (1:ℝ)).mono' (risk_meas _ hs _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (risk_interval _ _ _).1] using (risk_interval (D i) (s ω) ε).2)
  have ci : Integrable (fun ω => expectedCost (D i) (capped (p ω))) μ := by
    apply (finiteCost i).mono' (cost_meas _ (admissible_cap hp)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg _ _)] using capped_cost (D i) (p ω))
  exact ⟨(integral_mono (ri _ (admissible_cap hp)) (ri _ hp) (fun ω => capped_risk _ he _)).trans (accurate i),
    (integral_mono ci (finiteCost i) (fun ω => capped_cost _ _)).trans (budget i)⟩

end
end ExactStrategy
