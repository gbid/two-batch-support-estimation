import ORClockEntropy

/-! A finite dyadic clock can lower the success probabilities of every
post-cutoff slot without affecting the second-batch information charge.
All comparisons charge disjoint stages of one anchor experiment. -/

namespace ORDiscovery.Slots
open Finset
variable {ι : Type*} [DecidableEq ι]

@[reducible] def Stages : Slots ι → Type
  | nil => PUnit
  | step _ t => ℕ × t.Stages

def chronological : (s : Slots ι) → ℕ → s.Stages → Prop
  | nil, _, _ => True
  | step _ t, start, (k,ks) => start ≤ k ∧ chronological t k ks

noncomputable def rates : (s : Slots ι) → s.Stages → (ℕ → ℝ) → s.Params
  | nil, _, _ => PUnit.unit
  | step _ t, (k,ks), f => (f k,rates t ks f)

omit [DecidableEq ι] in
theorem costs_rates (s : Slots ι) (ks : s.Stages) (p q : ℕ → ℝ) :
    costs s (rates s ks p) (rates s ks q) = rates s ks (fun k => bernKL (p k) (q k)) := by
  induction s with
  | nil => rfl
  | step m t ih => obtain ⟨k,ks⟩ := ks; simp [rates,costs,ih]

theorem charge_zero_from (s : Slots ι) (ks : s.Stages) (r : Finset ι) (p f : ℕ → ℝ)
    (start : ℕ) (h : chronological s start ks) (hz : ∀ k ≥ start, f k = 0) :
    charge s r (rates s ks p) (rates s ks f) = 0 := by
  induction s generalizing start r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨hk,ht⟩ := h
    have hh := fun i (hi : k ≤ i) => hz i (hk.trans hi)
    simp [rates,charge,hz k hk,ih ks r k ht hh,ih ks (r \ m) k ht hh]

/-- A charge supported through stage j depends only on the samePrefix rates
through j, even when the ordinary priors have different tails. -/
theorem prefix_charge (s : Slots ι) (ks : s.Stages) (r : Finset ι) (p q f : ℕ → ℝ)
    (start j : ℕ) (h : chronological s start ks)
    (same : ∀ k ≤ j, p k = q k) (hz : ∀ k > j, f k = 0) :
    charge s r (rates s ks p) (rates s ks f) = charge s r (rates s ks q) (rates s ks f) := by
  induction s generalizing start r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨hk,ht⟩ := h
    by_cases small : k ≤ j
    · simp [rates,charge,same k small,ih ks r k ht,ih ks (r \ m) k ht]
    · have hh := fun i (hi : k ≤ i) => hz i (lt_of_lt_of_le (lt_of_not_ge small) hi)
      simp [rates,charge,hz k (lt_of_not_ge small),charge_zero_from t ks _ _ f k ht hh]

theorem sum_charge_le (s : Slots ι) (ks : s.Stages) (r : Finset ι) {α : Type*}
    (J : Finset α) (p : ℕ → ℝ) (f : α → ℕ → ℝ) (C : ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (hs : ∀ k, ∑ j ∈ J, f j k ≤ C * p k) :
    ∑ j ∈ J, charge s r (rates s ks p) (rates s ks (f j)) ≤
      C * charge s r (rates s ks p) (rates s ks p) := by
  induction s generalizing r with
  | nil => simp [charge]
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    simp only [rates,charge,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
    have L := mul_le_mul_of_nonneg_left (ih ks r) (sub_nonneg.mpr (hp k).2)
    have R := mul_le_mul_of_nonneg_left (ih ks (r \ m)) (hp k).1
    cases h : active r m <;> simp only [h,Bool.false_eq_true,↓reduceIte,
        Finset.sum_const_zero,mul_zero,zero_add] <;> nlinarith [hs k]

noncomputable def tilted (base : ℕ → ℝ) (j : ℕ) (θ : ℝ) (k : ℕ) :=
  if k = j then (1-θ)*base k else base k

omit [DecidableEq ι] in
theorem valid_rates (s : Slots ι) (ks : s.Stages) (p : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) : valid s (rates s ks p) := by
  induction s with
  | nil => trivial
  | step m t ih => obtain ⟨k,ks⟩ := ks; exact ⟨(hp k).1,(hp k).2,ih ks⟩

omit [DecidableEq ι] in
private theorem interior_rates (s : Slots ι) (ks : s.Stages) (p : ℕ → ℝ)
    (hp : ∀ k, 0 < p k ∧ p k < 1) : interior s (rates s ks p) := by
  induction s with
  | nil => trivial
  | step m t ih => obtain ⟨k,ks⟩ := ks; exact ⟨(hp k).1,(hp k).2,ih ks⟩

private theorem bernKL_self (p : ℝ) : bernKL p p = 0 := by
  by_cases h : p = 0
  · simp [bernKL,h]
  by_cases k : 1-p = 0
  · simp [bernKL,h,k]
  simp [bernKL,h,k]

/-- KL of the full transcript with skipped bits completed at the reference
rates. Any final decision based on OR answers is a function of this transcript. -/
noncomputable def scanKL (s : Slots ι) (r : Finset ι) (p q : s.Params) :=
  total s (fun x => artificial s r p q x * Real.log (artificial s r p q x / prob s q x))

/-- The sum of KL divergences for all tests on one fixed second batch is at
most 4θ² times its width. Test j may choose its own ordinary tail beyond j.
The baseline rates through j are shared, and the alternative changes just j. -/
theorem sum_scanKL_le (s : Slots ι) (ks : s.Stages) (r : Finset ι)
    (J : Finset ℕ) (base : ℕ → ℝ) (honest : ℕ → ℕ → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (chron : chronological s 0 ks)
    (hb : ∀ k, 0 < base k ∧ base k ≤ 1/2)
    (hh : ∀ j k, 0 < honest j k ∧ honest j k < 1)
    (samePrefix : ∀ j k, k ≤ j → honest j k = base k) :
    ∑ j ∈ J, scanKL s r (rates s ks (honest j)) (rates s ks (tilted (honest j) j θ)) ≤
      4*θ^2*r.card := by
  let f (j k : ℕ) := if k = j then bernKL (base k) ((1-θ)*base k) else 0
  have point (j : ℕ) : scanKL s r (rates s ks (honest j)) (rates s ks (tilted (honest j) j θ)) =
      charge s r (rates s ks base) (rates s ks (f j)) := by
    have alt (k : ℕ) : 0 < tilted (honest j) j θ k ∧ tilted (honest j) j θ k < 1 := by
      by_cases eq : k = j
      · simp only [tilted,eq,↓reduceIte]
        have hk := hh j j
        constructor
        · exact mul_pos (by linarith) hk.1
        · nlinarith [mul_nonneg hθ hk.1.le]
      · simp [tilted,eq,hh]
    have cost : (fun k => bernKL (honest j k) (tilted (honest j) j θ k)) = f j := by
      funext k
      by_cases eq : k = j
      · subst k; simp [tilted,f,samePrefix j j le_rfl]
      · simp [tilted,f,eq,bernKL_self]
    rw [scanKL,entropy_eq_charge _ _ _ _ (interior_rates _ _ _ (hh j))
          (interior_rates _ _ _ alt),costs_rates,cost]
    exact prefix_charge s ks r (honest j) base (f j) 0 j chron (samePrefix j)
      (fun k hk => by simp [f,ne_of_gt hk])
  have bound (k : ℕ) : ∑ j ∈ J, f j k ≤ 4*θ^2 * base k := by
    have b := bernKL_relative (hb k).1 (hb k).2 hθ hm
    by_cases h : k ∈ J
    · simpa [f,Finset.sum_ite_eq,h,mul_comm,mul_left_comm,mul_assoc] using b
    · simp [f,Finset.sum_ite_eq,h]
      exact mul_nonneg (by positivity) (hb k).1.le
  have hb' (k : ℕ) : 0 ≤ base k ∧ base k ≤ 1 := ⟨(hb k).1.le,by linarith [(hb k).2]⟩
  simp_rw [point]
  exact (sum_charge_le s ks r J base f _ hb' bound).trans
    (mul_le_mul_of_nonneg_left (charge_wins_le s r _ (valid_rates _ _ _ hb')) (by positivity))

end ORDiscovery.Slots
