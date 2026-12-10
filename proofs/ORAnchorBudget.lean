import ORScaleBudget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace ORDiscovery.Slots
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- At offset h from anchor j+h, attenuate the h trailing stages.
Outside the anchor experiment the likelihood ratio is one. -/
noncomputable def honestBase (base : ℕ → ℝ) (j h k : ℕ) :=
  if j < k ∧ k ≤ j+h then base k / 2^(h+3) else base k

noncomputable def honestAlt (base : ℕ → ℝ) (j h : ℕ) (θ : ℝ) :=
  tilted (honestBase base j h) j θ

noncomputable def score : (s : Slots ι) → s.Stages → s.History → (ℕ → ℝ) → ℝ
  | nil, _, _, _ => 0
  | step _ t, (k,ks), (d,H), f => (if d = some true then f k else 0) + score t ks H f

omit [DecidableEq ι] in
theorem penalty_pos (s : Slots ι) (ks : s.Stages) (H : s.History) (b q : ℕ → ℝ)
    (hb : ∀ k, 0 < b k) (hq : ∀ k, 0 < q k) :
    0 < penalty s (rates s ks b) (rates s ks q) H := by
  induction s with
  | nil => exact zero_lt_one
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨d,H⟩ := H
    exact mul_pos (by split_ifs <;> first | exact div_pos (hb k) (hq k) | exact zero_lt_one)
      (ih ks H)

omit [DecidableEq ι] in
theorem log_penalty (s : Slots ι) (ks : s.Stages) (H : s.History) (b q : ℕ → ℝ)
    (hb : ∀ k, 0 < b k) (hq : ∀ k, 0 < q k) :
    Real.log (penalty s (rates s ks b) (rates s ks q) H) =
      score s ks H (fun k => Real.log (b k / q k)) := by
  induction s with
  | nil => simp [penalty,score]
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨d,H⟩ := H
    by_cases hd : d = some true
    · simp [rates,penalty,score,hd,Real.log_mul (div_pos (hb k) (hq k)).ne'
        (penalty_pos t ks H b q hb hq).ne',ih]
    · simp [rates,penalty,score,hd,ih]

omit [DecidableEq ι] in
theorem sum_score_le (s : Slots ι) (ks : s.Stages) (H : s.History)
    {α : Type*} (A : Finset α) (f : α → ℕ → ℝ) (C : ℝ)
    (hu : ∀ k, ∑ a ∈ A, f a k ≤ C) :
    ∑ a ∈ A, score s ks H (f a) ≤ C * wins s H := by
  induction s with
  | nil => simp [wins,score]
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨d,H⟩ := H
    by_cases h : d = some true
    · simp only [score,h,↓reduceIte,wins,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
        Finset.sum_add_distrib]
      exact add_le_add (hu k) (ih ks H)
    · simpa [score,h,wins] using ih ks H

private theorem count_window (J : Finset ℕ) (h k : ℕ) :
    (J.filter (fun j => j ≤ k ∧ k ≤ j+h)).card ≤ h+1 := by
  have sub : J.filter (fun j => j ≤ k ∧ k ≤ j+h) ⊆ Finset.Icc (k-h) k := by
    intro j hj
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,hl⟩
  have c := Finset.card_le_card sub
  rw [Nat.card_Icc] at c
  omega

private theorem base_pos (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (j h k : ℕ) :
    0 < honestBase b j h k := by have hk := hb k; unfold honestBase; split <;> positivity

private theorem alt_pos (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (j h k : ℕ) {θ : ℝ}
    (hm : θ ≤ 1/2) : 0 < honestAlt b j h θ k := by
  unfold honestAlt tilted
  split
  · exact mul_pos (by linarith) (base_pos b hb j h k)
  · exact base_pos b hb j h k

private theorem log_bound (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (j h k : ℕ) {θ : ℝ}
    (hm : θ ≤ 1/2) :
    Real.log (b k / honestAlt b j h θ k) ≤
      if j ≤ k ∧ k ≤ j+h then ((h:ℝ)+3)*Real.log 2 else 0 := by
  have pos := hb k
  by_cases eq : k = j
  · subst k
    simp only [honestAlt,tilted,↓reduceIte,honestBase,lt_self_iff_false,false_and,
      le_rfl,Nat.le_add_right,true_and]
    have fraction : b j / ((1-θ)*b j) ≤ 2 := by
      apply (div_le_iff₀ (mul_pos (by linarith) pos)).mpr
      nlinarith [mul_nonneg (show 0 ≤ 1/2-θ by linarith) pos.le]
    have log := Real.log_le_log (div_pos pos (mul_pos (by linarith) pos)) fraction
    nlinarith [Real.log_pos (by norm_num : (1:ℝ)<2),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le]
  · by_cases inside : j < k ∧ k ≤ j+h
    · have h' : j ≤ k ∧ k ≤ j+h := ⟨inside.1.le,inside.2⟩
      simp only [honestAlt,tilted,eq,↓reduceIte,honestBase,inside,h',true_and]
      have fraction : b k / (b k / 2^(h+3)) = 2^(h+3) := by
        field_simp [pos.ne']
      rw [fraction,Real.log_pow]
      push_cast
      linarith
    · have h' : ¬(j ≤ k ∧ k ≤ j+h) := by omega
      simp [honestAlt,tilted,eq,honestBase,inside,h',pos.ne']

omit [DecidableEq ι] in
/-- For each offset, the total of first-history log-density upper bounds
over all anchor indices is at most O((h+1)²) times the actual discoveries.
The baseline is included by taking θ = 0. -/
theorem sum_offset (s : Slots ι) (ks : s.Stages) (H : s.History)
    (J : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (h : ℕ) {θ : ℝ} (hm : θ ≤ 1/2) :
    ∑ j ∈ J, Real.log (penalty s (rates s ks b) (rates s ks (honestAlt b j h θ)) H) ≤
      ((h:ℝ)+1)*((h:ℝ)+3)*Real.log 2 * wins s H := by
  simp_rw [fun j => log_penalty s ks H b (honestAlt b j h θ) hb
    (fun k => alt_pos b hb j h k hm)]
  apply sum_score_le
  intro k
  have bound := Finset.sum_le_sum (s:=J) (fun j _ => log_bound b hb j h k hm)
  refine bound.trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have count : ((J.filter (fun j => j ≤ k ∧ k ≤ j+h)).card : ℝ) ≤ (h:ℝ)+1 := by
    exact_mod_cast count_window J h k
  have cost : 0 ≤ ((h:ℝ)+3)*Real.log 2 := by positivity
  convert mul_le_mul_of_nonneg_right count cost using 1
  ring

/-- All offsets of a window of width w together cost O(w³) times the
first-batch width, pathwise; no truncation of the expected width is used. -/
theorem first_window (s : Slots ι) (ks : s.Stages) (r : Finset ι) (x : s.Bits)
    (J : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (w : ℕ) {θ : ℝ} (hm : θ ≤ 1/2) :
    ∑ h ∈ Finset.range w, ∑ j ∈ J,
      Real.log (penalty s (rates s ks b) (rates s ks (honestAlt b j h θ)) (trace s r x)) ≤
      (w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2 * r.card := by
  have wins' : (wins s (trace s r x) : ℝ) ≤ r.card := by
    exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) (wins_le s r x))
  have L := Real.log_pos (by norm_num : (1:ℝ)<2)
  calc
    _ ≤ ∑ _h ∈ Finset.range w, (((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2*r.card) := by
      apply Finset.sum_le_sum
      intro h hi
      have hw : (h:ℝ) ≤ w := by exact_mod_cast (Finset.mem_range.mp hi).le
      refine (sum_offset s ks _ J b hb h hm).trans ?_
      gcongr
    _ = _ := by simp; ring

end ORDiscovery.Slots
