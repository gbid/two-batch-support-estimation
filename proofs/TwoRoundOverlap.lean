import Mathlib

/-! Likelihood transfer for two batches and the residual clock bound. -/
namespace TwoRoundOverlap

open Finset

/-- The expected test error on the retained first histories controls their share
of errors above the desired conditional confidence level (unnormalized form). -/
theorem highRiskMass {α : Type*} [Fintype α] [DecidableEq α]
    (p risk : α → ℝ) (good : Finset α) (cut : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ risk i) :
    cut * (∑ i ∈ good.filter (fun i => cut < risk i), p i) ≤
      ∑ i ∈ good, p i * risk i := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ good.filter (fun i => cut < risk i), p i * risk i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_comm cut]
      exact mul_le_mul_of_nonneg_left (le_of_lt (Finset.mem_filter.mp hi).2) (hp i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => mul_nonneg (hp i) (hr i))

/-- Transfer a pointwise restricted likelihood comparison to high-confidence
conditional errors in both tests, using one common first-history law. -/
theorem commonConditionalRisk {α : Type*} [Fintype α] [DecidableEq α]
    (p a b : α → ℝ) (good : Finset α) {η cut : ℝ} (hc : 0 < cut)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (alo : ∑ i ∈ good, p i * a i ≤ η) (blo : ∑ i ∈ good, p i * b i ≤ η) :
    (∑ i ∈ good, p i) - 2*η/cut ≤
      ∑ i ∈ good.filter (fun i => a i ≤ cut ∧ b i ≤ cut), p i := by
  have K₁ := (highRiskMass p a good cut hp ha).trans alo
  have K₂ := (highRiskMass p b good cut hp hb).trans blo
  have total : (∑ i ∈ good, p i) ≤
      (∑ i ∈ good.filter (fun i => a i ≤ cut ∧ b i ≤ cut), p i) +
      (∑ i ∈ good.filter (fun i => cut < a i), p i) +
      (∑ i ∈ good.filter (fun i => cut < b i), p i) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : a i ≤ cut <;> by_cases k : b i ≤ cut <;>
      simp [h,k,← not_le]
    all_goals linarith [hp i]
  have t := mul_le_mul_of_nonneg_left total hc.le
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc]
  nlinarith only [K₁,K₂,t]

/-- Entropy variational inequality for a strictly positive finite channel.
The reference support may be restricted to the common reachable output words. -/
theorem finiteVariational {α : Type*} [Fintype α] (p q f : α → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1)
    {Z : ℝ} (hZ : 0 < Z) (norm : ∑ i, q i * Real.exp (f i) ≤ Z) :
    ∑ i, p i * f i ≤ (∑ i, p i * Real.log (p i/q i)) + Real.log Z := by
  have point (i : α) : p i * (f i - Real.log (p i/q i) - Real.log Z) ≤
      q i * Real.exp (f i) / Z - p i := by
    have H := Real.add_one_le_exp (f i - Real.log (p i/q i) - Real.log Z)
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (div_pos (hp i) (hq i)),
      Real.exp_log hZ] at H
    have K := mul_le_mul_of_nonneg_left H (hp i).le
    have r : p i * (Real.exp (f i) / (p i/q i) / Z) = q i * Real.exp (f i) / Z := by
      field_simp [(hp i).ne',(hq i).ne']
    rw [r] at K
    linarith
  have st := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,hp1,
    one_mul] at st
  linarith [(div_le_one hZ).2 norm]

/-- On each pair of common conditional histories, small errors imply final-channel
KL at least `(1-c)log(1/c)-log 2`, with no assumed entropy lemma. -/
theorem finalTest {α : Type*} [Fintype α] [DecidableEq α] (p q : α → ℝ)
    (A : Finset α) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (pass : 1-c ≤ ∑ i ∈ A, p i) (fail : ∑ i ∈ A, q i ≤ c) :
    (1-c) * Real.log (1/c) - Real.log 2 ≤ ∑ i, p i * Real.log (p i/q i) := by
  classical
  let f (i : α) := if i ∈ A then Real.log (1/c) else 0
  have key (i : α) : q i * Real.exp (f i) =
      q i + (if i ∈ A then q i else 0) * (1/c-1) := by
    by_cases h : i ∈ A
    · simp only [f,ite_eq_left h,Real.exp_log (show 0 < 1/c by positivity)]; ring
    · simp [f,h]
  have norm : ∑ i, q i * Real.exp (f i) ≤ 2 := by
    simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, hq1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have nn : 0 ≤ 1/c-1 := by rw [sub_nonneg,le_div_iff₀ hc]; linarith
    have k := mul_le_mul_of_nonneg_right fail nn
    have v : c*(1/c-1)=1-c := by field_simp
    linarith
  have var := finiteVariational p q f hp hq hp1 (by norm_num : (0:ℝ)<2) norm
  have sums : ∑ i, p i * f i = (∑ i ∈ A, p i) * Real.log (1/c) := by
    rw [Finset.sum_mul]
    simp [f,Finset.sum_ite_mem]
  rw [sums] at var
  have logpos : 0 ≤ Real.log (1/c) := Real.log_nonneg ((le_div_iff₀ hc).2 (by linarith))
  linarith [mul_le_mul_of_nonneg_right pass logpos]

/-- Upper and lower bounds on the instantaneous residual rate for a label that
exited the first eligibility set at high-clock time e. -/
noncomputable def rate (T e s : ℝ) := if e ≤ s/2 then 1 else 2*T*(T-e)/(2*T-s)^2

theorem rate_bounds {T e s : ℝ} (hT : 0 < T) (he : 0 ≤ e) (heT : e ≤ T)
    (hs : 0 ≤ s) (hsT : s ≤ T) :
    (T-e)/(2*T) ≤ rate T e s ∧ rate T e s ≤ 4*((T-e)/(2*T)) := by
  unfold rate
  split_ifs with h
  · constructor
    · apply (div_le_iff₀ (by linarith : 0 < 2*T)).2; linarith
    · rw [← mul_div_assoc]; apply (le_div_iff₀ (by linarith : 0 < 2*T)).2; linarith
  · have D : 0 < (2*T-s)^2 := sq_pos_of_pos (by linarith)
    have lo : T^2 ≤ (2*T-s)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsT) (show 0 ≤ 3*T-s by linarith)]
    have hi : (2*T-s)^2 ≤ (2*T)^2 := by nlinarith [mul_nonneg hs (show 0 ≤ 4*T-s by linarith)]
    constructor
    · rw [div_le_div_iff₀ (by linarith : 0 < 2*T) D]
      nlinarith [mul_nonneg (sub_nonneg.mpr heT) (sub_nonneg.mpr hi)]
    · rw [← mul_div_assoc, div_le_div_iff₀ D (by linarith : 0 < 2*T)]
      nlinarith [mul_nonneg (sub_nonneg.mpr heT) (sub_nonneg.mpr lo)]

theorem rate_ratio {T e s t : ℝ} (hT : 0 < T) (he : 0 ≤ e) (heT : e ≤ T)
    (hs : 0 ≤ s) (hsT : s ≤ T) (ht : 0 ≤ t) (htT : t ≤ T) :
    3*rate T e t ≤ 12*rate T e s := by
  linarith [(rate_bounds hT he heT hs hsT).1,(rate_bounds hT he heT ht htT).2]

end TwoRoundOverlap
