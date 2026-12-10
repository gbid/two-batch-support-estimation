import ORClockRectangle
import ORClockRate
import SqrtRate
import ORFinitePolicy

/-! The two-batch OR lower bound for arbitrary pools. Each fixed input has
its own accuracy guarantee and its own expected-cost budget. The second
batch may depend on the entire first reply vector. -/
namespace ORLowerBound
open TwoBatchPolicy SqrtORPolicy TestingLower ORClockRate
open MeasureTheory
noncomputable section

abbrev lowerBound (n : ℕ) (ε δ : ℝ) :=
  let L := Real.log (1/δ)
  let A := L/ε^2
  bound n A (1+max 0 (Real.log (n/A))) L

theorem finite {n : ℕ} {S : Type} [Fintype S] (π : S → ℝ)
    (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1) (p : S → ORFinitePolicy.ORPolicy n)
    {ε δ Q : ℝ} (he : 0 < ε) (he1 : ε ≤ 1/32) (hd : 0 < δ) (hd1 : δ ≤ 1/16)
    (acc : ∀ u : Pool n, ∑ s,π s*errorIndicator ε u.card (output (p s) (reply u) (reply u)) ≤ δ)
    (budget : ∀ u : Pool n, ∑ s,π s*cost (p s) (reply u) ≤ Q) :
    lowerBound n ε δ ≤ 100000000000*Q := by
  let L := Real.log (1/δ)
  let A := L/ε^2
  have hQ : 0 ≤ Q := (Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (Nat.cast_nonneg _)).trans (budget ∅)
  have he2 : 0 < ε^2 := by positivity
  have lpos : 1-δ ≤ L := by
    have := Real.log_le_sub_one_of_pos hd; simp only [L,one_div,Real.log_inv]; linarith
  have hL : 0 < L := by linarith
  have hA : 1 ≤ A := by
    dsimp only [A]
    apply (le_div_iff₀ he2).mpr
    nlinarith [mul_le_mul he1 he1 he.le (by norm_num : (0:ℝ)≤1/32)]
  have key : A*ε^2 = L := div_mul_cancel₀ _ he2.ne'
  apply rate hA hL hQ (SqrtRate.lower π hp norm p he he1 hd hd1 hQ acc budget)
  intro conf k fits w hw wk
  have big : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity : 0 < 512*A*(4:ℝ)^k) fits
  let d := 32*A/n
  have dpos : 0 < d := by dsimp [d]; positivity
  have scale : n*d = 32*A := by dsimp [d]; field_simp
  have poweq : (2:ℝ)^(k+k) = 4^k := by rw [←Nat.two_mul, pow_mul]; norm_num
  have small (i : ℕ) (hi : i < k+w) : ORClockPrior.dyadic d i ≤ 1/16 := by
    have hs : (2:ℝ)^i ≤ 4^k := poweq ▸ pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp [ORClockPrior.dyadic,d]
    rw [div_mul_eq_mul_div,div_le_iff₀ big]
    nlinarith only [fits,mul_le_mul_of_nonneg_left hs (by linarith only [hA] : 0 ≤ A)]
  have el : Real.exp (-L) = δ := by simp [L,Real.exp_log hd]
  have same (u : Pool n) : ORClockPolicy.reply u = reply u := by
    funext j q
    simp [ORClockPolicy.reply,reply]
  have z := ORClockPolicy.rectangle_budget π p k w hw wk dpos he he1 conf hp norm small
    (by nlinarith only [key,congrArg (fun v:ℝ => v*ε^2) scale] : 32*L ≤ n*d*ε^2)
    (by simpa only [el,same] using acc) (by simpa only [same] using budget)
  have z' := mul_le_mul_of_nonneg_right z (show 0≤A by linarith only [hA])
  have ex := congrArg (fun v:ℝ => v*((k:ℝ)*Q)) key
  nlinarith only [z',ex,mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg w (α:=ℝ)) 3) hQ) (show 0≤A by linarith only [hA])]

/-- End-to-end lower bound for a randomized two-batch algorithm on a finite
universe. Correctness is required on each fixed support, and cost counts
every submitted query. No upper bound on the width of either batch is needed. -/
theorem arbitrary {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → ORFinitePolicy.ORPolicy n)
    {ε δ Q : ℝ} (he : 0 < ε) (he1 : ε ≤ 1/32) (hd : 0 < δ) (hd1 : δ ≤ 1/16)
    (first : Measurable (fun ω => (p ω).first.length))
    (costs : ∀ s, Measurable (fun ω => cost (p ω) (reply s)))
    (ci : ∀ s, Integrable (fun ω => (cost (p ω) (reply s):ℝ)) μ)
    (bad : ∀ s : Pool n, MeasurableSet {ω | ε*s.card < |output (p ω) (reply s) (reply s)-s.card|})
    (acc : ∀ s : Pool n, μ.real {ω | ε*s.card < |output (p ω) (reply s) (reply s)-s.card|} ≤ δ)
    (budget : ∀ s, (∫ ω,(cost (p ω) (reply s):ℝ) ∂μ) ≤ Q) :
    lowerBound n ε δ ≤ 100000000000*Q := by
  obtain ⟨T,inst,π,P,hπ,hn,hp⟩ := ORFinitePolicy.finite_law μ p he.le first costs ci bad
  exact finite π hπ hn P he he1 hd hd1 (fun s => (hp s).1.trans (acc s)) (fun s => (hp s).2.trans (budget s))

end
end ORLowerBound
