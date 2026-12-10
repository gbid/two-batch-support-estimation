import OROverlapAggregate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

namespace ORClockRate
noncomputable section

def bound (n A M L : ℝ) :=
  min n (min (A*M) (max (max A (Real.sqrt (A*M))) ((A^2*M*L)^(1/3:ℝ))))

private theorem root_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (h : x ≤ b^3) :
    x^(1/3:ℝ) ≤ b := by
  have k := Real.rpow_le_rpow hx h (by norm_num : (0:ℝ) ≤ (3:ℝ)⁻¹)
  have z : ((b^3:ℝ)^(3:ℝ)⁻¹) = b := Real.pow_rpow_inv_natCast hb (by decide : (3:ℕ) ≠ 0)
  simpa only [one_div,z] using k

/-- Number of dyadic anchor blocks that fit, with room for all their offsets.
The integer boundary is included in both statements. -/
theorem grid_size {n : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : 4096*A < n) :
    ∃ k : ℕ, 1 ≤ k ∧ 512*A*(4:ℝ)^k ≤ n ∧
      1+max 0 (Real.log (n/A)) ≤ 600*k := by
  let u := ⌈512*A⌉₊
  let k := Nat.log 4 (n/u)
  have ul : 512*A ≤ (u:ℝ) := Nat.le_ceil _
  have uu : (u:ℝ) ≤ 513*A := by
    have := Nat.ceil_lt_add_one (a:=512*A) (by linarith : 0≤512*A)
    linarith
  have up : 0 < u := by
    by_contra! h
    have hu : u = 0 := by omega
    rw [hu,Nat.cast_zero] at ul
    linarith
  have four : 4*u ≤ n := by exact_mod_cast (show (4:ℝ)*u ≤ n by linarith)
  have div4 : 4 ≤ n/u := (Nat.le_div_iff_mul_le up).mpr four
  have ep : 1 ≤ k := by
    apply (Nat.le_log_iff_pow_le (by decide) (by omega : n/u≠0)).mpr
    simpa using div4
  have fit : u*4^k ≤ n := (Nat.mul_le_mul_left u (Nat.pow_log_le_self 4 (by omega : n/u≠0))).trans
    (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n u)
  have miss : n < u*4^(k+1) := by
    have hh := (Nat.div_lt_iff_lt_mul up).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/u))
    simpa [k,Nat.mul_comm] using hh
  refine ⟨k,ep,?_,?_⟩
  · have f : (u:ℝ)*4^k ≤ n := by exact_mod_cast fit
    exact (mul_le_mul_of_nonneg_right ul (by positivity)).trans f
  · have hpos : 0 < A := by linarith
    have ratio : (n:ℝ)/A ≤ 513*(4:ℝ)^(k+1) := by
      apply (div_le_iff₀ hpos).mpr
      have f : (n:ℝ) ≤ u*(4:ℝ)^(k+1) := by exact_mod_cast miss.le
      linarith [mul_le_mul_of_nonneg_right uu (show 0≤(4:ℝ)^(k+1) by positivity)]
    have pn : (0:ℝ)<n := by linarith
    have hl := Real.log_le_log (div_pos pn hpos) ratio
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
    have s := Real.log_le_sub_one_of_pos (by norm_num : 0 < (513:ℝ))
    have fourlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
    have kl : (1:ℝ) ≤ k := by exact_mod_cast ep
    push_cast at hl
    have z : max 0 (Real.log (n/A)) ≤ 600*k-1 := by
      apply max_le <;> nlinarith [mul_le_mul_of_nonneg_left fourlog (show (0:ℝ) ≤ k+1 by positivity)]
    linarith only [z]

/-- Convert the integer family of window inequalities into the capped bound
in the parameters of the estimation problem. -/
theorem rate {n : ℕ} {A L Q : ℝ} (hA : 1 ≤ A) (hL : 0 < L) (hQ : 0 ≤ Q)
    (base : min (n:ℝ) (max A (Real.sqrt (A*(1+max 0 (Real.log (n/A)))))) ≤ 2000000*Q)
    (window : 16 ≤ L → ∀ k : ℕ, 512*A*(4:ℝ)^k ≤ n → ∀ w : ℕ, 1 ≤ w → w ≤ k →
      k*w*L*A ≤ 32768*(w:ℝ)^3*Q*A + 32768*k*Q*L) :
    bound n A (1+max 0 (Real.log (n/A))) L ≤ 100000000000*Q := by
  let M := 1+max 0 (Real.log (n/A))
  let B := max A (Real.sqrt (A*M))
  have hM : 0 ≤ M := by dsimp [M]; linarith [le_max_left 0 (Real.log (n/A))]
  have Ap : 0 < A := by linarith
  have small : bound n A M L ≤ n := min_le_left _ _
  change min (n:ℝ) B ≤ _ at base
  by_cases hn : (n:ℝ) ≤ B
  · rw [min_eq_left hn] at base
    exact small.trans (by linarith only [base,hQ])
  have b : B ≤ 2000000*Q := by simpa only [min_eq_right (le_of_not_ge hn)] using base
  have ab : A ≤ B := le_max_left ..
  have ap : A ≤ 2000000*Q := ab.trans b
  have nn : 0 ≤ B := Ap.le.trans ab
  have cap : bound n A M L ≤ A*M := (min_le_right ..).trans (min_le_left ..)
  have unc : bound n A M L ≤ max B ((A^2*M*L)^(1/3:ℝ)) :=
    (min_le_right ..).trans (min_le_right ..)
  by_cases large : 4096*A < n
  · by_cases hard : 16 ≤ L
    · obtain ⟨k,_,fit,km⟩ := grid_size hA large
      change M ≤ 600*k at km
      obtain left | right := OROverlapAggregate.optimize k Ap hL hQ (by norm_num : (0:ℝ)<32768) ap
        (window hard k fit)
      · have u := mul_le_mul_of_nonneg_left km Ap.le
        exact cap.trans (by nlinarith only [left,u,hQ])
      · apply unc.trans (max_le (by linarith only [b,hQ]) _)
        apply root_le (by positivity) (by positivity)
        have u := mul_le_mul_of_nonneg_left km (mul_nonneg (sq_nonneg A) hL.le)
        nlinarith only [u,right,pow_nonneg hQ 3]
    · have hsq := Real.sq_sqrt (mul_nonneg Ap.le hM)
      have s : A*M ≤ B^2 := by
        rw [←hsq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) _
      apply unc.trans (max_le (by linarith only [b,hQ]) _)
      have root : (A^2*M*L)^(1/3:ℝ) ≤ 3*B := by
        apply root_le (by positivity) (by positivity)
        have z : A^2*M ≤ B^3 := by
          nlinarith only [mul_le_mul_of_nonneg_left s Ap.le,mul_le_mul_of_nonneg_right ab (sq_nonneg B)]
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hard) (mul_nonneg (sq_nonneg A) hM),z,pow_nonneg nn 3]
      linarith only [root,b,hQ]
  · exact small.trans (by linarith only [le_of_not_gt large,ap,hQ])

end
end ORClockRate
