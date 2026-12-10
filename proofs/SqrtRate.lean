import SqrtORLower
import Mathlib.Data.Nat.Log

/-! Finite-domain precision and dimension terms in their continuous parameters.
The natural logarithm may be used for every confidence and domain factor. -/
namespace SqrtRate
open TwoBatchPolicy SqrtORPolicy
open TestingLower (errorIndicator)
noncomputable section

/-- The expected query bound applies to each input separately. The probability
mass function can mix policies with different widths in both batches. -/
theorem lower {m : ℕ} {S : Type} [Fintype S] (π : S→ℝ) (pos : ∀ a,0≤π a)
    (norm : ∑ a,π a=1) (P : S→Policy (Pool m) Bool ℝ) {ε δ Q : ℝ} (hε : 0<ε) (he : ε≤1/32)
    (hδ : 0<δ) (hd : δ≤1/16) (hQ : 0≤Q)
    (accurate : ∀ s : Pool m, ∑ a, π a*errorIndicator ε s.card (output (P a) (reply s) (reply s)) ≤ δ)
    (cheap : ∀ s : Pool m, ∑ a, π a*cost (P a) (reply s) ≤ Q) :
    let A := Real.log (1/δ)/ε^2
    let M := 1+max 0 (Real.log (m/A))
    min (m:ℝ) (max A (Real.sqrt (A*M))) ≤ 2000000*Q := by
  let L := Real.log (1/δ)
  let A := L/ε^2
  let M := 1+max 0 (Real.log (m/A))
  change min (m:ℝ) (max A (Real.sqrt (A*M))) ≤ _
  have he2 : 0 < ε^2 := by positivity
  have hL : 1-δ ≤ L := by
    have hl := Real.log_le_sub_one_of_pos hδ
    simp only [L,one_div,Real.log_inv]; linarith
  have hA : 1 ≤ A := by
    rw [show A=L/ε^2 by rfl,le_div_iff₀ he2]
    have he' := mul_le_mul he he hε.le (by norm_num : (0:ℝ)≤1/32)
    nlinarith
  have hAp : 0<A := by linarith
  obtain ⟨s,hs⟩ := expected_precision π pos norm P hε he hδ hd accurate
  have prec : min (m:ℝ) A ≤ 5000*Q := hs.trans (mul_le_mul_of_nonneg_left (cheap s) (by norm_num))
  by_cases small : (m:ℝ) ≤ A
  · rw [min_eq_left small] at prec
    exact (min_le_left _ _).trans (by linarith)
  rw [min_eq_right (le_of_not_ge small)] at prec
  let u := ⌈16*A⌉₊
  have ulo : 16*A ≤ (u:ℝ) := Nat.le_ceil _
  have uhi : (u:ℝ) ≤ 17*A := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*A)).le.trans (by linarith)
  have up : 0<u := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at ulo
    norm_num at ulo; linarith
  by_cases has : m<u
  · have hm : (m:ℝ) ≤ u := by exact_mod_cast has.le
    exact (min_le_left _ _).trans (by linarith)
  let J := Nat.log 2 (m/u)
  have mv : u ≤ m := by omega
  have divp : 0 < m/u := Nat.div_pos mv up
  have fit : u*2^J ≤ m := (Nat.mul_le_mul_left u (Nat.pow_log_le_self 2 divp.ne')).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self m u)
  have miss : m < u*2^(J+1) := by
    have hh := (Nat.div_lt_iff_lt_mul up).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (m/u))
    simpa [J,Nat.mul_comm] using hh
  have hAc : A*ε^2=L := div_mul_cancel₀ _ he2.ne'
  have hlarge : Real.exp (-(u:ℝ)*(ε/4)^2) ≤ δ := by
    rw [←Real.exp_log hδ]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ulo he2.le
    have ld : Real.log δ = -L := by simp [L]
    rw [ld]; nlinarith
  let b := ⌈16*Q+1⌉₊
  have blo : 16*Q+1 ≤ (b:ℝ) := Nat.le_ceil _
  have bhi : (b:ℝ) ≤ 16*Q+2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*Q+1)).le.trans (by linarith)
  have bp : 0<b := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h] at blo
    norm_num at blo; linarith
  have bound := SqrtORLower.dyadic_lower π pos norm P hε he hδ hd bp fit hlarge accurate
    (fun s => (cheap s).trans (by linarith))
  have hl2 : Real.log 2 ≤ L/2 := by
    have hh : (2:ℝ)^2 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by norm_num; linarith)
    have hh' := Real.log_le_log (by norm_num) hh
    rw [Real.log_pow] at hh'; change _ ≤ L at hh'; norm_num at hh'; linarith
  have ld : Real.log (1/(2*δ)) = L-Real.log 2 := by
    simp only [L,one_div,Real.log_inv,Real.log_mul (by norm_num : (2:ℝ)≠0) hδ.ne']; ring
  rw [ld] at bound
  let V := 16*Q+3
  have hV : 0≤V := by dsimp [V]; linarith
  have hbv : (b:ℝ)+1 ≤ V := by dsimp [V]; linarith
  have hcap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbv 2) (show 0≤4096*ε^2 by positivity)
  have JA : (J:ℝ)*A ≤ 8192*V^2 := by
    change (J:ℝ)*(L/ε^2) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ he2]
    nlinarith [mul_le_mul_of_nonneg_left hl2 (show 0≤(J:ℝ) by positivity)]
  have hmpos : 0 < (m:ℝ) := by linarith [lt_of_not_ge small]
  have hr : (m:ℝ)/A ≤ 17*(2:ℝ)^(J+1) := by
    apply (div_le_iff₀ hAp).mpr
    have hh : (m:ℝ) ≤ u*(2:ℝ)^(J+1) := by exact_mod_cast miss.le
    have hh' := mul_le_mul_of_nonneg_right uhi (show 0 ≤ (2:ℝ)^(J+1) by positivity)
    linarith
  have hM : M ≤ 19+J := by
    have hh := Real.log_le_log (div_pos hmpos hAp) hr
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    have hh' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (show 0 ≤ ((J+1:ℕ):ℝ) by positivity)
    have h17 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17)
    have mx : max 0 (Real.log (m/A)) ≤ 18+J := by
      apply max_le <;> push_cast at * <;> linarith
    dsimp only [M]; linarith
  have hAM : A*M ≤ 19*A+8192*V^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hM hAp.le]
  have sq : Real.sqrt (A*M) ≤ 5*A+128*V := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg hAp.le hV,mul_nonneg hAp.le (sub_nonneg.mpr hA),sq_nonneg V]
  apply (min_le_right _ _).trans
  apply max_le (by linarith) _
  dsimp only [V] at sq
  linarith

end
end SqrtRate
