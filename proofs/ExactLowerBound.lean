import ExactWindow
import SqrtEvalRate
import ORLowerBound

/-! The lower half of Theorem 1 for the exact conditional-evaluation oracle.
The n public labels are represented by n-1 ordinary coordinates and one
normalizing coordinate. Queries may include or exclude any of them. -/
namespace ExactLowerBound
open ExactInput MeasureTheory SupportParameters
noncomputable section

/-- An arbitrary two-batch strategy estimates the positive support to
relative error ε except with probability δ on each distribution. Then its
worst-input expected number of queries obeys the paper's lower bound. -/
theorem arbitrary {n : ℕ} (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω → SqrtEvalPolicy.Policy (n-1) ℝ}
    (hp : ExactStrategy.Admissible p) {ε δ Q : ℝ} (hε : 0 < ε) (he : ε ≤ 1/32)
    (hδ : 0 < δ) (hd : δ ≤ 1/16)
    (acc : ∀ D, (∫ ω,risk D ε (p ω) ∂μ) ≤ δ)
    (ci : ∀ D, Integrable (fun ω => expectedCost D (p ω)) μ)
    (budget : ∀ D, (∫ ω,expectedCost D (p ω) ∂μ) ≤ Q) :
    ORLowerBound.lowerBound n ε δ ≤ 240400000000000000000*Q := by
  let m := n-1
  have pm : 0 < m := by dsimp [m]; omega
  have full : m+1=n := by dsimp [m]; omega
  have realFull : (m:ℝ)+1 = n := by exact_mod_cast full
  let A := Real.log (1/δ)/ε^2
  have lp : 0 < Real.log (1/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
  have ap : 0<A := div_pos lp (by positivity)
  obtain ⟨F,hard⟩ := SqrtEvalRate.finite_hard pm hε he hδ hd
  obtain ⟨T,inst,π,P,pos,norm,_,ht⟩ := ExactStrategy.hard_family (fun i : F => i.val) μ hp hε.le
    (fun _ => acc _) (fun _ => ci _) (fun _ => budget _)
  let D₀ : Distribution m := make (fun _ => 0) (by simp) (by simp)
  have hQ : 0 ≤ Q := (integral_nonneg (fun ω => ExactStrategy.cost_nonneg D₀ (p ω))).trans (budget D₀)
  have sq := hard π pos norm P Q hQ (fun D h => (ht ⟨D,h⟩).1) (fun D h => (ht ⟨D,h⟩).2)
  change min ((m:ℝ)+1) (max A (Real.sqrt (A*scales ((m:ℝ)+1) A))) ≤ _ at sq
  have mono : scales m A ≤ scales ((m:ℝ)+1) A := by
    unfold scales
    apply add_le_add_right
    apply max_le_max le_rfl
    exact Real.log_le_log (div_pos (by exact_mod_cast pm) ap)
      (div_le_div_of_nonneg_right (by linarith) ap.le)
  have baseline : min (m:ℝ) (max A (Real.sqrt (A*scales m A))) ≤ 600000000*Q :=
    (min_le_min (by linarith) (max_le_max_left _ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left mono ap.le)))).trans sq
  have th := ExactWindow.from_base pm μ hp hε he hδ hd (by norm_num : (0:ℝ) ≤ 600000000)
    acc ci budget baseline
  change ORClockRate.bound ((m:ℝ)+1) A (scales ((m:ℝ)+1) A) _ ≤ _ at th
  rw [realFull] at th
  rw [show (240400000000000000000:ℝ) = 400000000000*(600000000+1000000) by norm_num]
  exact th

end
end ExactLowerBound
