import ORClockRate

namespace SupportParameters
open ORClockRate
noncomputable section

def scales (n A : ℝ) := 1+max 0 (Real.log (n/A))

theorem scales_pos (n A : ℝ) : 0 < scales n A := by
  dsimp [scales]; linarith [le_max_left 0 (Real.log (n/A))]

theorem scales_double {n m A : ℝ} (hn : 0 < n) (hm : 0 < m) (ha : 0 < A) (hnm : n ≤ 2*m) :
    scales n A ≤ 2*scales m A := by
  have d : n/A ≤ 2*(m/A) := by
    rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right hnm ha.le
  have z := Real.log_le_log (div_pos hn ha) d
  rw [Real.log_mul (by norm_num) (div_pos hm ha).ne'] at z
  dsimp [scales]
  have logtwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have a := le_max_right 0 (Real.log (m/A))
  have b := le_max_left 0 (Real.log (m/A))
  have e : max 0 (Real.log (n/A)) ≤ 1 + 2*max 0 (Real.log (m/A)) := max_le (by linarith) (by linarith)
  linarith only [e]

/-- Passing between m clock labels and the m+1 public labels changes the
bound by at most two, uniformly in accuracy and confidence. -/
theorem double_bound {n m A L : ℝ} (hn : 0 < n) (hm : 0 < m) (ha : 0 < A) (hl : 0 ≤ L)
    (hnm : n ≤ 2*m) :
    bound n A (scales n A) L ≤ 2*bound m A (scales m A) L := by
  let V := scales n A
  let U := scales m A
  have uv : V ≤ 2*U := scales_double hn hm ha hnm
  have up : 0 < U := scales_pos _ _
  have vp : 0 < V := scales_pos _ _
  have cap : A*V ≤ 2*(A*U) := by linarith [mul_le_mul_of_nonneg_left uv ha.le]
  have sq : Real.sqrt (A*V) ≤ 2*Real.sqrt (A*U) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (mul_nonneg ha.le up.le),mul_nonneg ha.le up.le]
  have cube : (A^2*V*L)^(1/3:ℝ) ≤ 2*(A^2*U*L)^(1/3:ℝ) := by
    have lu : 0 ≤ A^2*U*L := by positivity
    have lv : 0 ≤ A^2*V*L := by positivity
    have pc := Real.rpow_inv_natCast_pow lu (by decide : (3:ℕ)≠0)
    have z : A^2*V*L ≤ (2*(A^2*U*L)^(1/3:ℝ))^3 := by
      rw [mul_pow]
      have pc' : ((A^2*U*L)^(1/3:ℝ))^3 = A^2*U*L := by simpa only [one_div,Nat.cast_ofNat] using pc
      rw [pc']
      nlinarith only [mul_le_mul_of_nonneg_right uv (mul_nonneg (sq_nonneg A) hl),lu]
    have b := Real.rpow_le_rpow lv z (by norm_num : (0:ℝ)≤(1/3:ℝ))
    have r := Real.pow_rpow_inv_natCast (show 0 ≤ 2*(A^2*U*L)^(1/3:ℝ) by positivity) (by decide : (3:ℕ)≠0)
    exact b.trans_eq (by simpa only [one_div,Nat.cast_ofNat] using r)
  change min n (min (A*V) (max (max A (Real.sqrt (A*V))) ((A^2*V*L)^(1/3:ℝ)))) ≤
    2*min m (min (A*U) (max (max A (Real.sqrt (A*U))) ((A^2*U*L)^(1/3:ℝ))))
  simp only [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  exact min_le_min hnm (min_le_min cap (max_le_max (max_le_max (by linarith only [ha]) sq) cube))

theorem half_confidence {n A M L : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ A) (hm : 0 ≤ M) (hl : 0 ≤ L) :
    bound n A M L ≤ 2*bound n A M (L/2) := by
  let v := (A^2*M*(L/2))^(1/3:ℝ)
  have he : v^3 = A^2*M*(L/2) := by
    simpa only [v,one_div,Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (show 0≤A^2*M*(L/2) by positivity) (by decide : (3:ℕ)≠0)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have huge : A^2*M*L ≤ (2*v)^3 := by nlinarith only [he,pow_nonneg hv 3]
  have b := Real.rpow_le_rpow (show 0≤A^2*M*L by positivity) huge (by norm_num : (0:ℝ)≤1/3)
  have eq := Real.pow_rpow_inv_natCast (show 0 ≤ 2*v by positivity) (by decide : (3:ℕ)≠0)
  have cube : (A^2*M*L)^(1/3:ℝ) ≤ 2*v := b.trans_eq (by simpa only [one_div,Nat.cast_ofNat] using eq)
  unfold bound
  simp only [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  apply min_le_min (by linarith only [hn])
  apply min_le_min (by linarith only [mul_nonneg ha hm])
  exact max_le_max (max_le_max (by linarith only [ha]) (by linarith only [Real.sqrt_nonneg (A*M)])) cube

end
end SupportParameters
