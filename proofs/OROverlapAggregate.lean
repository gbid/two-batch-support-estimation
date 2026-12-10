import ORClockTest
import Mathlib.Algebra.Order.Floor.Ring

/-! Averaging the likelihood and information charges. Every test uses its
own two honest input distributions and one common first-history experiment
at its anchor. The multiplier on conditional error is paid only on histories
where its likelihood was retained. -/
namespace OROverlapAggregate
open Finset
noncomputable section

def retained (L z e : ℝ) := if z ≤ L/8 then e else 0

private theorem scale_test {L : ℝ} (hL : 16 ≤ L) :
    L/8 ≤ (1-Real.exp (-(L/4)))*Real.log (1/Real.exp (-(L/4)))-Real.log 2 := by
  rw [one_div,←Real.exp_neg,neg_neg,Real.log_exp]
  have hl := Real.add_one_le_exp (L/4)
  have he : Real.exp (-(L/4)) ≤ 1/4 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have two := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith [mul_le_mul_of_nonneg_right he (show 0≤L by linarith)]

/-- Charge an anchor and a tested offset on a single realized history.
The estimate also applies when the algorithm makes no second queries. -/
theorem one_history {L z₁ z₂ k e₁ e₂ : ℝ} (hL : 16 ≤ L)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) (hk : 0 ≤ k) (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂)
    (test : e₁ ≤ Real.exp (-(L/4)) → e₂ ≤ Real.exp (-(L/4)) →
      (1-Real.exp (-(L/4)))*Real.log (1/Real.exp (-(L/4)))-Real.log 2 ≤ k) :
    L ≤ 8*(z₁+z₂) + 8*k +
      L*Real.exp (L/4)*(retained L z₁ e₁ + retained L z₂ e₂) := by
  have hL0 : 0 ≤ L := by linarith
  have re {z e : ℝ} (he : 0 ≤ e) : 0 ≤ retained L z e := by
    simp only [retained]; split <;> positivity
  have pos := mul_nonneg (mul_nonneg hL0 (Real.exp_pos (L/4)).le) (add_nonneg (re (z:=z₁) h₁) (re (z:=z₂) h₂))
  by_cases a : z₁ ≤ L/8
  · by_cases b : z₂ ≤ L/8
    · simp only [retained,a,b,↓reduceIte]
      have large {e : ℝ} (he : Real.exp (-(L/4)) ≤ e) : L ≤ L*Real.exp (L/4)*e := by
        have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (L/4)).le
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
        nlinarith [mul_le_mul_of_nonneg_left h hL0]
      by_cases good₁ : e₁ ≤ Real.exp (-(L/4))
      · by_cases good₂ : e₂ ≤ Real.exp (-(L/4))
        · have g := (scale_test hL).trans (test good₁ good₂)
          nlinarith [mul_nonneg (mul_nonneg hL0 (Real.exp_pos (L/4)).le) (add_nonneg h₁ h₂)]
        · have h := large (le_of_not_ge good₂)
          nlinarith [mul_nonneg (mul_nonneg hL0 (Real.exp_pos (L/4)).le) h₁]
      · have h := large (le_of_not_ge good₁)
        nlinarith [mul_nonneg (mul_nonneg hL0 (Real.exp_pos (L/4)).le) h₂]
    · linarith
  · linarith

/-- Average the single-history estimate using the restricted honest error
bounds. At confidence exp(-L) their contribution absorbs into half the LHS. -/
theorem one_test {H : Type*} [Fintype H] (p z₁ z₂ k e₁ e₂ : H → ℝ)
    {L : ℝ} (hL : 16 ≤ L) (hp : ∀ i, 0 ≤ p i) (norm : ∑ i,p i = 1)
    (hz₁ : ∀ i, 0 ≤ z₁ i) (hz₂ : ∀ i, 0 ≤ z₂ i) (hk : ∀ i, 0 ≤ k i)
    (h₁ : ∀ i, 0 ≤ e₁ i) (h₂ : ∀ i, 0 ≤ e₂ i)
    (err₁ : ∑ i,p i*retained L (z₁ i) (e₁ i) ≤ Real.exp (L/8)*(2*Real.exp (-L)))
    (err₂ : ∑ i,p i*retained L (z₂ i) (e₂ i) ≤ Real.exp (L/8)*(2*Real.exp (-L)))
    (test : ∀ i, e₁ i ≤ Real.exp (-(L/4)) → e₂ i ≤ Real.exp (-(L/4)) →
      (1-Real.exp (-(L/4)))*Real.log (1/Real.exp (-(L/4)))-Real.log 2 ≤ k i) :
    L/2 ≤ 8*((∑ i,p i*z₁ i)+(∑ i,p i*z₂ i)+(∑ i,p i*k i)) := by
  let c := L*Real.exp (L/4)
  have hc : 0 ≤ c := mul_nonneg (by linarith) (Real.exp_pos _).le
  have each (i : H) := mul_le_mul_of_nonneg_left
    (one_history hL (hz₁ i) (hz₂ i) (hk i) (h₁ i) (h₂ i) (test i)) (hp i)
  have sums := Finset.sum_le_sum (s:=univ) (fun i _ => each i)
  have eq (i : H) : p i * (8*(z₁ i+z₂ i)+8*k i+c*(retained L (z₁ i) (e₁ i)+retained L (z₂ i) (e₂ i))) =
      8*(p i*z₁ i)+8*(p i*z₂ i)+8*(p i*k i)+
      c*(p i*retained L (z₁ i) (e₁ i))+c*(p i*retained L (z₂ i) (e₂ i)) := by ring
  change (∑ i, p i*L) ≤ ∑ i,p i*(8*(z₁ i+z₂ i)+8*k i+c*(retained L (z₁ i) (e₁ i)+retained L (z₂ i) (e₂ i))) at sums
  simp_rw [eq] at sums
  simp only [sum_add_distrib,←mul_sum,←sum_mul,norm,one_mul] at sums
  have expcombine : Real.exp (L/4)*Real.exp (L/8)*Real.exp (-L) = Real.exp (-(5*L/8)) := by
    rw [← Real.exp_add,←Real.exp_add]; congr 1; ring
  have small : Real.exp (-(5*L/8)) ≤ 1/8 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [Real.add_one_le_exp (5*L/8)]
  have rem : c*(Real.exp (L/8)*(2*Real.exp (-L))) ≤ L/4 := by
    dsimp [c]
    rw [show L*Real.exp (L/4)*(Real.exp (L/8)*(2*Real.exp (-L))) =
      2*L*(Real.exp (L/4)*Real.exp (L/8)*Real.exp (-L)) by ring,expcombine]
    nlinarith [mul_le_mul_of_nonneg_left small (show 0≤L by linarith)]
  linarith only [sums,(mul_le_mul_of_nonneg_left err₁ hc).trans rem,(mul_le_mul_of_nonneg_left err₂ hc).trans rem]

/-- Summing directly over every anchor and offset avoids selecting a good
anchor or asserting that a typical history works for every offset at once. -/
theorem window (M w : ℕ) {L Q ε : ℝ} (z₁ z₂ k : Fin M → Fin w → ℝ)
    (test : ∀ a h, L/2 ≤ 8*(z₁ a h+z₂ a h+k a h))
    (first₁ : ∑ a, ∑ h,z₁ a h ≤ 8*(w:ℝ)^3*Q)
    (first₂ : ∑ a, ∑ h,z₂ a h ≤ 8*(w:ℝ)^3*Q)
    (second : ∀ a, ∑ h,k a h ≤ 4*(16*ε)^2*Q) :
    M*w*L ≤ 256*(w:ℝ)^3*Q + 16384*ε^2*M*Q := by
  have t := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun h _ => test a h))
  have b := sum_le_sum (s:=univ) (fun a _ => second a)
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t b
  linarith only [t,b,first₁,first₂]

/-- Optimizing over integer window widths, including the endpoint where
there are too few scales for the cube-root branch. D is the constant in
the separately established precision bound. -/
theorem optimize (M : ℕ) {A L Q C D : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hQ : 0 ≤ Q) (hC : 0 < C) (hD : A ≤ D*Q)
    (win : ∀ w : ℕ, 1 ≤ w → w ≤ M →
      M*w*L*A ≤ C*(w:ℝ)^3*Q*A + C*M*Q*L) :
    A*M ≤ 2*C*Q ∨ A^2*M*L ≤ 2*C*(2*C+D)^2*Q^3 := by
  let r := 2*C*Q/A
  let w := ⌊r⌋₊+1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hw : r < (w:ℝ) := by simpa [w] using Nat.lt_floor_add_one r
  have wu : (w:ℝ) ≤ r+1 := by exact_mod_cast (by
    simp only [w,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le hr] : ((w:ℕ):ℝ) ≤ r+1)
  have eq : r*A = 2*C*Q := div_mul_cancel₀ _ hA.ne'
  by_cases h : w ≤ M
  · right
    have hpos : (0:ℝ) < w := by dsimp [w]; positivity
    have lower : 2*C*Q < w*A := by nlinarith [mul_lt_mul_of_pos_right hw hA]
    have absb : (w:ℝ)*A ≤ (2*C+D)*Q := by nlinarith [mul_le_mul_of_nonneg_right wu hA.le]
    have second : 2*(C*M*Q*L) ≤ M*w*L*A := by
      nlinarith [mul_le_mul_of_nonneg_right lower.le (mul_nonneg (Nat.cast_nonneg M) hL.le)]
    have budget := win w (by dsimp [w]; omega) h
    have pre : M*L ≤ 2*C*(w:ℝ)^2*Q := by
      apply le_of_mul_le_mul_right (a:=(w:ℝ)*A)
      · nlinarith only [budget,second]
      · positivity
    have square := pow_le_pow_left₀ (mul_nonneg hpos.le hA.le) absb 2
    nlinarith only [mul_le_mul_of_nonneg_right pre (sq_nonneg A),
      mul_le_mul_of_nonneg_left square (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hC.le) hQ)]
  · left
    have he : M ≤ ⌊r⌋₊ := by dsimp [w] at h; omega
    have hcast : (M:ℝ) ≤ (⌊r⌋₊:ℕ) := by exact_mod_cast he
    have hmr := hcast.trans (Nat.floor_le hr)
    nlinarith [mul_le_mul_of_nonneg_right hmr hA.le]

/-- The diagonal j+h=a is a single anchor experiment, so its information
budget is paid once for all tested offsets on that diagonal. -/
theorem diagonals (M w : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ h ∈ range w, ∑ j ∈ range M, f j h =
    ∑ a ∈ range (M+w), ∑ j ∈ (range M).filter (fun j => j ≤ a ∧ a-j < w), f j (a-j) := by
  classical
  calc
    _ = ∑ h ∈ range w, ∑ j ∈ range M, ∑ a ∈ range (M+w),
          if j+h = a then f j h else 0 := by
      apply sum_congr rfl
      intro h hh
      apply sum_congr rfl
      intro j hj
      have ha : j+h ∈ range (M+w) := mem_range.mpr (by have := mem_range.mp hh; have := mem_range.mp hj; omega)
      simp [Finset.sum_ite_eq,ha]
    _ = ∑ a ∈ range (M+w), ∑ j ∈ range M, ∑ h ∈ range w,
          if j+h = a then f j h else 0 := by
      rw [sum_comm]
      apply Eq.trans (sum_congr rfl (fun _ _ => sum_comm))
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ≤ a
      · have eq (h : ℕ) : j+h=a ↔ a-j=h := by omega
        simp_rw [eq]
        simp [hj,Finset.sum_ite_eq]
      · have eq (h : ℕ) : j+h ≠ a := by omega
        simp [hj,eq]

theorem rectangle (M w : ℕ) (hw : w ≤ M) {L Q ε : ℝ} (hQ : 0 ≤ Q)
    (z₁ z₂ k : ℕ → ℕ → ℝ)
    (test : ∀ j < M, ∀ h < w, L/2 ≤ 8*(z₁ j h+z₂ j h+k j h))
    (first₁ : ∑ h ∈ range w, ∑ j ∈ range M, z₁ j h ≤ 8*(w:ℝ)^3*Q)
    (first₂ : ∑ h ∈ range w, ∑ j ∈ range M, z₂ j h ≤ 8*(w:ℝ)^3*Q)
    (second : ∀ a < M+w, ∑ j ∈ (range M).filter (fun j => j ≤ a ∧ a-j < w),
      k j (a-j) ≤ 4*(16*ε)^2*Q) :
    M*w*L ≤ 256*(w:ℝ)^3*Q + 32768*ε^2*M*Q := by
  have t := sum_le_sum (s:=range w) (fun h hh => sum_le_sum (s:=range M)
    (fun j hj => test j (mem_range.mp hj) h (mem_range.mp hh)))
  have b := sum_le_sum (s:=range (M+w)) (fun a ha => second a (mem_range.mp ha))
  rw [←diagonals] at b
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add] at t b
  have bw := mul_le_mul_of_nonneg_right (show (w:ℝ) ≤ M by exact_mod_cast hw)
    (mul_nonneg (sq_nonneg ε) hQ)
  linarith only [t,b,bw,first₁,first₂]

end
end OROverlapAggregate
