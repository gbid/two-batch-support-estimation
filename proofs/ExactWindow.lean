import EvalFiniteCube
import ExactPrecision
import SupportParameters

/-! The numerical cube-root window, lifted to arbitrary private randomness
and combined with the integer-scale optimization. -/
namespace ExactWindow
open MeasureTheory ExactInput ORClockRate SupportParameters
noncomputable section

/-- Only the independent precision/dimension term remains as an input to
this assembly. The finite clock family is constructed separately at each
scale before reducing the policy law to a finite representative. -/
theorem from_base {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p : Ω → SqrtEvalPolicy.Policy m ℝ}
    (hp : ExactStrategy.Admissible p) {ε δ Q K : ℝ} (hε : 0 < ε) (he : ε ≤ 1/32)
    (hδ : 0 < δ) (hd : δ ≤ 1/16) (hK : 0 ≤ K)
    (acc : ∀ D, (∫ ω,risk D ε (p ω) ∂μ) ≤ δ)
    (ci : ∀ D, Integrable (fun ω => expectedCost D (p ω)) μ)
    (budget : ∀ D, (∫ ω,expectedCost D (p ω) ∂μ) ≤ Q)
    (baseline : let A := Real.log (1/δ)/ε^2
                min (m:ℝ) (max A (Real.sqrt (A*scales m A))) ≤ K*Q) :
    let L := Real.log (1/δ)
    let A := L/ε^2
    bound (m+1) A (scales (m+1) A) L ≤ (400000000000*(K+1000000))*Q := by
  let L := Real.log (1/δ)
  let A := L/ε^2
  let U := (K+1000000)*Q
  let b := m+1
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have ee : 0 < ε^2 := by positivity
  have hL : 1-δ ≤ L := by
    have := Real.log_le_sub_one_of_pos hδ; simp only [L,one_div,Real.log_inv]; linarith
  have lp : 0 < L := by linarith
  have hA : 1 ≤ A := by
    dsimp only [A]; apply (le_div_iff₀ ee).mpr
    nlinarith [mul_le_mul he he hε.le (by norm_num : (0:ℝ)≤1/32)]
  have Ap : 0 < A := by linarith
  have prec := ExactPrecision.arbitrary hm μ hp hε he hδ hd acc ci budget
  have qmin : 1 ≤ 60000*Q := (le_min (by exact_mod_cast hm : (1:ℝ) ≤ m) hA).trans prec
  have hQ : 0 ≤ Q := by linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have key : A*ε^2 = L := div_mul_cancel₀ _ ee.ne'
  have rat : bound m A (scales m A) (L/2) ≤ 100000000000*U := by
    apply ORClockRate.rate hA (by positivity) hU
    · exact baseline.trans (by dsimp [U]; nlinarith [mul_nonneg hK hQ])
    intro conf k fits w hw wk
    let d := 32*A/m
    let η := min δ (1/(2*(b:ℝ)))
    have bp : 0 < (b:ℝ) := by dsimp [b]; positivity
    have ηpos : 0 < η := lt_min hδ (by positivity)
    have dpos : 0 < d := by dsimp [d]; positivity
    have scale : (m:ℝ)*d = 32*A := by dsimp [d]; field_simp
    have poweq : (2:ℝ)^(k+k) = 4^k := by rw [←Nat.two_mul,pow_mul]; norm_num
    have small (i : ℕ) (hi : i < k+w) : ORClockPrior.dyadic d i ≤ 1/16 := by
      have hs : (2:ℝ)^i ≤ 4^k := poweq ▸ pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp [ORClockPrior.dyadic,d]
      rw [div_mul_eq_mul_div,div_le_iff₀ pm]
      nlinarith only [fits,mul_le_mul_of_nonneg_left hs Ap.le]
    have large : 32*(L/2) ≤ m*d*ε^2 := by rw [scale]; nlinarith only [key,lp]
    have shift : 4 ≤ m*d := by linarith only [scale,hA]
    have tol : δ+η ≤ Real.exp (-(L/2)) := by
      have err : Real.exp (-L) = δ := by simp [L,Real.exp_log hδ]
      have e : 2 ≤ Real.exp (L/2) := by linarith [Real.add_one_le_exp (L/2)]
      have z := mul_le_mul_of_nonneg_right e (Real.exp_pos (-L)).le
      rw [←Real.exp_add,show L/2+-L = -(L/2) by ring,err] at z
      linarith only [z,min_le_left δ (1/(2*(b:ℝ)))]
    obtain ⟨g⟩ := EvalPublicGrid.exists_grid ((k+w)*m) b ηpos
    let D (i : g.Inputs) := g.input (fun j => j.modNat) i
    obtain ⟨T,inst,π,P,pos,norm,widths,ht⟩ := ExactStrategy.hard_family D μ hp hε.le
      (fun i => acc _) (fun i => ci _) (fun i => budget _)
    have rect := EvalFiniteCube.rectangle g hw wk dpos hε he conf hQ ηpos.le tol small large shift π P pos norm
      widths (fun i => (ht i).1) (fun i => (ht i).2)
    let V := EvalFiniteCube.allowance b Q η
    have noise : η*(2*(b:ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have largeU : 2*V ≤ U := by
      dsimp [V,EvalFiniteCube.allowance,U]
      nlinarith only [noise,qmin,mul_nonneg hK hQ,hQ]
    have Vpos : 0 ≤ V := by dsimp [V,EvalFiniteCube.allowance]; positivity
    change (k:ℝ)*w*(L/2) ≤ 256*(w:ℝ)^3*V + 32768*ε^2*k*V at rect
    have z := mul_le_mul_of_nonneg_right rect Ap.le
    have ez := congrArg (fun t:ℝ => t*((k:ℝ)*V)) key
    have t1 := mul_le_mul_of_nonneg_right (show V ≤ U by linarith only [largeU,Vpos])
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg w (α:=ℝ)) 3) Ap.le)
    have t2 := mul_le_mul_of_nonneg_right largeU (mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) lp.le)
    nlinarith only [z,ez,t1,t2,mul_nonneg Vpos (mul_nonneg (pow_nonneg (Nat.cast_nonneg w (α:=ℝ)) 3) Ap.le)]
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  have domain : (m:ℝ)+1 ≤ 2*m := by linarith only [one]
  have doubled := double_bound (show 0<(m:ℝ)+1 by positivity) pm Ap lp.le
    domain
  have hc := half_confidence (Nat.cast_nonneg m) Ap.le (scales_pos m A).le lp.le
  change bound ((m:ℝ)+1) A (scales ((m:ℝ)+1) A) L ≤ _
  dsimp only [U] at rat
  linarith only [doubled,hc,rat]

end
end ExactWindow
