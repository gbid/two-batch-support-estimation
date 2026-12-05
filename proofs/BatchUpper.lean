import Mathlib

namespace BatchUpper
noncomputable section

/-- The actual COMP decoder after all nonadaptive pools answer. -/
def survivors {α : Type*} [Fintype α] [DecidableEq α] (rows : Finset (Finset α))
    (S : Finset α) : Finset α := Finset.univ.filter (fun i => ∀ r∈rows, i∈r → ¬ Disjoint S r)

/-- A false set is eliminated when a negative test contains one of its members. -/
def separates {α : Type*} [DecidableEq α] (rows : Finset (Finset α)) (S T : Finset α) : Prop :=
  ∃ r∈rows, Disjoint S r ∧ ¬ Disjoint T r

theorem true_survive {α : Type*} [Fintype α] [DecidableEq α] (rows : Finset (Finset α))
    (S : Finset α) : S ⊆ survivors rows S := by
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro r _ hr hd
  exact Finset.disjoint_left.mp hd hi hr

/-- Finite decoding guarantee, both under a universal list-disjunct design
and under one randomized design which happens to separate this true input. -/
theorem count_survivors {α : Type*} [Fintype α] [DecidableEq α] (rows : Finset (Finset α))
    (S : Finset α) (g : ℕ) (sep : ∀ T : Finset α, T.card=g → Disjoint S T → separates rows S T) :
    S.card ≤ (survivors rows S).card ∧ (survivors rows S).card < S.card+g := by
  have hs := true_survive rows S
  refine ⟨Finset.card_le_card hs, ?_⟩
  have he := Finset.card_sdiff_add_card_eq_card hs
  by_contra! h
  obtain ⟨T,ht,hg⟩ := Finset.exists_subset_card_eq (show g≤(survivors rows S \ S).card by omega)
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi ht'
    exact (Finset.mem_sdiff.mp (ht ht')).2 hi
  obtain ⟨r,hr,hd,hn⟩ := sep T hg hd
  obtain ⟨i,hi,hir⟩ := Finset.not_disjoint_iff.mp hn
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ht hi)).1).2 r hr hir hd

/-- Under independent Bernoulli rows, the probability of avoiding d true
labels and hitting g false labels is at least g/(8k) at the designated scale. -/
theorem pair_probability {k g d : ℕ} (hk : 0<k) (hg : g≤k) (hd : d≤k) :
    let p : ℝ := 1/(2*k)
    (g:ℝ)/(8*k) ≤ (1-p)^d * (1-(1-p)^g) := by
  let p : ℝ := 1/(2*k)
  change _ ≤ (1-p)^d * (1-(1-p)^g)
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hk₁ : (1:ℝ)≤k := by exact_mod_cast hk
  have hp : 0<p := by unfold p; positivity
  have ha : 0≤1-p := by unfold p; rw [sub_nonneg]; apply (div_le_one (by positivity)).mpr; linarith
  have ha₁ : 1-p ≤ 1 := by linarith
  have hbase : (1/2:ℝ)≤(1-p)^k := by
    have hb := one_add_mul_sub_le_pow (a:=1-p) (by linarith : -1≤1-p) k
    have hkp : (k:ℝ)*p=1/2 := by unfold p; field_simp
    linarith
  have hsum : (g:ℝ)*(1/2)≤∑ l∈Finset.range g, (1-p)^l := by
    calc
      _ = ∑ _l∈Finset.range g, (1/2:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i hi => hbase.trans
        (pow_le_pow_of_le_one ha ha₁ ((Finset.mem_range.mp hi).le.trans hg)))
  have hgeo := geom_sum_mul (1-p) g
  have h2 : (g:ℝ)*(1/2)*p ≤ 1-(1-p)^g := by
    nlinarith [mul_le_mul_of_nonneg_right hsum hp.le]
  have h1 := hbase.trans (pow_le_pow_of_le_one ha ha₁ hd)
  have hh := mul_le_mul h1 h2 (show 0≤(g:ℝ)*(1/2)*p by positivity) (pow_nonneg ha _)
  calc
    (g:ℝ)/(8*k) = 1/2*((g:ℝ)*(1/2)*p) := by unfold p; ring
    _ ≤ _ := hh

/-- Centered occupancy is exactly a weighted sum of its predictable
innovations for every occupancy path, before applying a concentration theorem. -/
theorem occupancy_martingale (a : ℝ) (Z μ I : ℕ → ℝ) (init : Z 0=μ 0)
    (step : ∀ i,Z (i+1)-μ (i+1)=a*(Z i-μ i)+I i) (d : ℕ) :
    Z d-μ d=∑ i∈Finset.range d,a^(d-1-i)*I i := by
  induction d with
  | zero => simp [init]
  | succ d ih =>
    rw [step,ih,Finset.mul_sum,Finset.sum_range_succ]
    simp only [Nat.add_one_sub_one,Nat.sub_self,pow_zero,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hl := Finset.mem_range.mp hi
    have he : d-i = (d-1-i)+1 := by omega
    rw [he,pow_succ]
    ring

end
end BatchUpper
