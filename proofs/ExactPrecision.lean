import ExactStrategy
import SqrtEvalPrecision

namespace ExactPrecision
open MeasureTheory ExactInput
noncomputable section

/-- An arbitrary measurable public two-batch estimator, with no width cap,
already pays the fully adaptive precision cost on some fixed distribution. -/
theorem arbitrary {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω → SqrtEvalPolicy.Policy m ℝ}
    (hp : ExactStrategy.Admissible p) {ε δ Q : ℝ} (hε : 0 < ε) (he : ε ≤ 1/32)
    (hδ : 0 < δ) (hd : δ ≤ 1/16)
    (acc : ∀ D, (∫ ω,risk D ε (p ω) ∂μ) ≤ δ)
    (ci : ∀ D, Integrable (fun ω => expectedCost D (p ω)) μ)
    (budget : ∀ D, (∫ ω,expectedCost D (p ω) ∂μ) ≤ Q) :
    min (m:ℝ) (Real.log (1/δ)/ε^2) ≤ 60000*Q := by
  obtain ⟨F,hard⟩ := SqrtEvalPrecision.finite_hard hm hε he hδ hd
  obtain ⟨T,inst,π,P,pos,norm,_,ht⟩ := ExactStrategy.hard_family (fun i : F => i.val) μ hp hε.le
    (fun _ => acc _) (fun _ => ci _) (fun _ => budget _)
  exact hard π pos norm P Q (fun D h => (ht ⟨D,h⟩).1) (fun D h => (ht ⟨D,h⟩).2)

end
end ExactPrecision
