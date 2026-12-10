import ORClockPrior
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

namespace ORClockPrior

open Finset MeasureTheory
noncomputable section
open scoped Classical

variable {K Ω : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Ω]

/-- From per-input relative accuracy to simultaneous low and high tests.
One extra permanently present label is allowed via the shift. Both threshold
decisions use the same decoder and the same threshold. -/
theorem midpoint_test (n : ℕ) (p q : K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (out : (Fin n → K → Bool) → Ω → ℝ) {ε δ shift : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1/32) (hd : 0 ≤ δ)
    (hs : shift ≤ n*bias p/4) (gap : 4*ε*bias p ≤ bias p-bias q)
    (acc : ∀ x, μ.real {ω | ε*(shift+count n x) < |out x ω - (shift+count n x)|} ≤ δ) :
    let mid := shift + (n*bias p + n*bias q)/2
    (∑ x, density n q x * μ.real {ω | mid < out x ω}) ≤ δ + Real.exp (-(n*bias q)*(ε/4)^2) ∧
    (∑ x, density n p x * μ.real {ω | out x ω ≤ mid}) ≤ δ + Real.exp (-(n*bias p)*(ε/4)^2) := by
  let a := (n:ℝ)*bias p
  let b := (n:ℝ)*bias q
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (bias_bounds p hp).1
  have hg : 4*ε*a ≤ a-b := by
    have := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg n (α:=ℝ))
    dsimp [a,b]; linarith
  have hb : b ≤ a := by nlinarith [mul_nonneg hε.le ha]
  change shift ≤ a/4 at hs
  let mid := shift+(a+b)/2
  constructor
  · apply threshold_risk n q hq (t:=ε/4) (by rw [abs_of_pos (by positivity)]; linarith)
      _ (fun _ => measureReal_le_one) hd
    intro x hband
    change ε/4*(count n x-b) < 2*(ε/4)^2*b at hband
    have hcount : count n x < b+(ε/2)*b := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h hε.le]
    refine (measureReal_mono (s₂:={ω | ε*(shift+count n x) < |out x ω-(shift+count n x)|}) ?_).trans (acc x)
    intro ω hw
    change mid < out x ω at hw
    change ε*(shift+count n x) < |out x ω-(shift+count n x)|
    apply lt_of_lt_of_le _ (le_abs_self _)
    dsimp [mid] at hw
    have z' : (ε/2)*b ≤ (ε/2)*a := mul_le_mul_of_nonneg_left hb (by positivity)
    -- Use the small magnitude of ε to keep the total relative error under 2ε.
    have zsmall : ε/2*b ≤ a/64 := by nlinarith [mul_nonneg (sub_nonneg.mpr he) ha]
    have v' : ε*(shift+count n x) ≤ (3/2)*ε*a := by
      have u : shift+count n x ≤ 3/2*a := by linarith only [hs,hcount,zsmall,hb,ha]
      nlinarith [mul_le_mul_of_nonneg_left u hε.le]
    linarith only [hw,hcount,hg,v',z']
  · have hm : |-(ε/4)| ≤ 1 := by rw [abs_neg,abs_of_pos (by positivity)]; linarith
    have res := threshold_risk n p hp (t:=-(ε/4)) hm
      (fun x => μ.real {ω | out x ω ≤ mid}) (fun _ => measureReal_le_one) hd
    rw [neg_sq] at res
    apply res
    intro x hband
    change -(ε/4)*(count n x-a) < 2*(ε/4)^2*a at hband
    have hcount : a-(ε/2)*a < count n x := by
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h hε.le]
    refine (measureReal_mono (s₂:={ω | ε*(shift+count n x) < |out x ω-(shift+count n x)|}) ?_).trans (acc x)
    intro ω hw
    change out x ω ≤ mid at hw
    change ε*(shift+count n x) < |out x ω-(shift+count n x)|
    apply lt_of_lt_of_le _ (neg_le_abs _)
    dsimp [mid] at hw
    have u := mul_lt_mul_of_pos_left hcount (show 0<1-ε by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hs hε.le, mul_nonneg (sq_nonneg ε) ha]

end
end ORClockPrior
