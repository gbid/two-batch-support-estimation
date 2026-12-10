import TestingLower

/-! Finite-domain saturation for the worst-input expected cost of an actual
relative OR estimator. The estimator may adapt after every reply and may
also use the ticket queries in `TestingLower`. -/
namespace SqrtPrecision
open TestingLower
noncomputable section

private theorem expect_mono {m : ℕ} (a : Estimator m) (x : Bits) (f g : ℝ → ℕ → ℝ)
    (h : ∀ z k, f z k ≤ g z k) (k : ℕ) : estimatorExpect a x f k ≤ estimatorExpect a x g k := by
  induction a generalizing k with
  | halt z => exact h z k
  | choose _ hw hw1 _ _ iz io => exact mix_mono hw hw1 (iz _) (io _)
  | pool _ _ _ ih => exact ih _ _
  | tickets _ _ _ _ ih => exact ih _ _

private theorem lower {m : ℕ} (a : Estimator m) (x : Bits) (f : ℝ → ℕ → ℝ)
    {v : ℝ} (k : ℕ) (h : ∀ z j, k ≤ j → v ≤ f z j) : v ≤ estimatorExpect a x f k := by
  induction a generalizing k with
  | halt z => exact h _ _ le_rfl
  | choose w hw hw1 z o iz io =>
    have he := mix_mono hw hw1 (iz k h) (io k h)
    simpa [estimatorExpect,mix,sub_mul] using he
  | pool _ _ _ ih => exact ih _ _ (fun z j hj => h z j (by omega))
  | tickets _ _ _ _ ih => exact ih _ _ (fun z j hj => h z j (by omega))

/-- Before the first query the two inputs have identical output laws. -/
private theorem first_query {m : ℕ} (a : Estimator m) (x y : Bits) (f g : ℝ → ℕ → ℝ)
    (hf : ∀ z k, 0 ≤ f z k) (hg : ∀ z k, 0 ≤ g z k) (hfg : ∀ z, 1 ≤ f z 0 + g z 0) :
    1 ≤ estimatorExpect a x f 0 + estimatorExpect a y g 0 +
      estimatorExpect a x (fun _ k => (k : ℝ)) 0 := by
  induction a with
  | halt z => simpa [estimatorExpect] using hfg z
  | choose w hw hw1 z o iz io =>
    have he := mix_mono hw hw1 iz io
    simp only [estimatorExpect,mix] at *; linarith
  | pool s h next ih =>
    exact le_trans (by norm_num : (1:ℝ) ≤ 0+0+1)
      (add_le_add (add_le_add (lower _ _ _ 1 (fun z j _ => hf z j)) (lower _ _ _ 1 (fun z j _ => hg z j)))
        (lower _ _ _ 1 (fun _ j hj => by exact_mod_cast hj)))
  | tickets s h q next ih =>
    exact le_trans (by norm_num : (1:ℝ) ≤ 0+0+1)
      (add_le_add (add_le_add (lower _ _ _ 1 (fun z j _ => hf z j)) (lower _ _ _ 1 (fun z j _ => hg z j)))
        (lower _ _ _ 1 (fun _ j hj => by exact_mod_cast hj)))

private theorem const_count (b : Bool) (l : List ℕ) :
    countBits true l (fun _ => b) = if b then l.length else 0 := by
  induction l with
  | nil => cases b <;> rfl
  | cons i l ih => cases b <;> simp_all [countBits,Nat.add_comm]

/-- A fixed empty input already forces a query with probability at least
`1-2δ`, by comparison with the full input. -/
theorem one_query {m : ℕ} (hm : 0 < m) (a : Estimator m) {ε δ : ℝ} (hε1 : ε ≤ 1/32)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m 0 x) z) 0 ≤ δ) :
    1-2*δ ≤ estimatorExpect a (fun _ => false) (fun _ k => (k : ℝ)) 0 := by
  let E (b : Bool) := fun (z : ℝ) (_ : ℕ) => errorIndicator ε (shiftedCount m 0 (fun _ => b)) z
  have hn (b : Bool) (z : ℝ) (k : ℕ) : 0 ≤ E b z k := by dsimp [E,errorIndicator]; split <;> norm_num
  have disjoint (z : ℝ) : 1 ≤ E false z 0 + E true z 0 := by
    simp [E,shiftedCount,const_count,errorIndicator]
    split <;> rename_i hh
    · subst z
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have he := mul_le_mul_of_nonneg_right hε1 hm'.le
      have hbad : ¬ (m:ℝ) ≤ ε*m := by linarith
      simp [abs_of_nonneg hm'.le, hbad]
    · split <;> norm_num
  have h := first_query a (fun _ => false) (fun _ => true) _ _ (hn false) (hn true) disjoint
  have h0 : estimatorExpect a (fun _ => false) (E false) 0 ≤ δ := accurate _
  have h1 : estimatorExpect a (fun _ => true) (E true) 0 ≤ δ := accurate _
  linarith

private theorem weaken {m : ℕ} (a : Estimator m) {ε θ δ d : ℝ} (hε : ε ≤ θ) (hδ : δ ≤ d)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m 0 x) z) 0 ≤ δ) :
    ∀ x, estimatorExpect a x (fun z _ => errorIndicator θ (shiftedCount m 0 x) z) 0 ≤ d := by
  intro x
  refine (expect_mono a x _ _ ?_ _).trans ((accurate x).trans hδ)
  intro z k
  have hs : 0 ≤ shiftedCount m 0 x := by simp [shiftedCount]
  have he := mul_le_mul_of_nonneg_right hε hs
  simp only [errorIndicator]; split <;> split <;> norm_num
  linarith

/-- Uniform in the size of the universe, accuracy and confidence. The cost
on the right is the expectation at the indicated fixed input. -/
theorem saturated {m : ℕ} (a : Estimator m) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/32)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/16)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m 0 x) z) 0 ≤ δ) :
    ∃ x : Bits, min (m:ℝ) (Real.log (1/δ)/ε^2) ≤ 5000*estimatorExpect a x (fun _ k => (k : ℝ)) 0 := by
  have hcost (x : Bits) : 0 ≤ estimatorExpect a x (fun _ k => (k : ℝ)) 0 :=
    lower _ _ _ _ (fun _ _ _ => by positivity)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨_, (min_le_left _ _).trans (by push_cast; linarith [hcost (fun _ => false)])⟩
  by_cases small : m < 4096
  · have hc := one_query hm a hε1 accurate
    have hb : (m:ℝ) < 4096 := by exact_mod_cast small
    exact ⟨_, (min_le_left _ _).trans (by linarith)⟩
  have hm' : (4096:ℝ) ≤ m := by exact_mod_cast Nat.le_of_not_gt small
  have hM : 0<(m:ℝ) := by linarith
  by_cases large : Real.exp (-(m:ℝ)*ε^2) ≤ δ
  · obtain ⟨x,hx⟩ := worst_input a hε hε1 hδ hδ1 (by positivity : (0:ℝ) ≤ m) large accurate
    refine ⟨x, (min_le_right _ _).trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hx
    nlinarith [mul_nonneg (sq_nonneg ε) (hcost x)]
  let b := Real.log 16
  have hb : 0<b := Real.log_pos (by norm_num)
  have hb4 : b ≤ 4 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    unfold b; rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num at *; linarith
  have hexp : Real.exp (-b)=1/16 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<16)]; norm_num
  by_cases weak : (m:ℝ)*ε^2 ≤ b
  · let θ := Real.sqrt (b/m)
    have hθ : 0<θ := Real.sqrt_pos.mpr (div_pos hb hM)
    have hs : θ^2=b/m := Real.sq_sqrt (div_nonneg hb.le hM.le)
    have hscale : (m:ℝ)*θ^2=b := by rw [hs]; field_simp
    have hεθ : ε ≤ θ := by
      by_contra! h
      have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hθ.le (by decide : 2≠0)) hM
      linarith
    have hθ1 : θ ≤ 1/32 := by
      by_contra! h
      have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤1/32) (by decide : 2≠0)) hM
      nlinarith
    have hconc : Real.exp (-(m:ℝ)*θ^2) ≤ 1/16 := by rw [neg_mul,hscale,hexp]
    obtain ⟨x,hx⟩ := worst_input a hθ hθ1 (by norm_num : (0:ℝ)<1/16) (le_refl _) hM.le hconc (weaken a hεθ hδ1 accurate)
    refine ⟨x, (min_le_left _ _).trans ?_⟩
    norm_num only at hx
    change b/(1200*θ^2) ≤ _ at hx
    rw [div_le_iff₀ (by positivity)] at hx
    apply (mul_le_mul_iff_left₀ hb).mp
    have hh := mul_le_mul_of_nonneg_right hx hM.le
    calc
      (m:ℝ)*b ≤ m*(estimatorExpect a x (fun _ k => (k : ℝ)) 0*(1200*θ^2)) := by linarith
      _ = 1200*estimatorExpect a x (fun _ k => (k : ℝ)) 0*((m:ℝ)*θ^2) := by ring
      _ ≤ 5000*estimatorExpect a x (fun _ k => (k : ℝ)) 0*b := by rw [hscale]; nlinarith [mul_nonneg (hcost x) hb.le]
  · let d := Real.exp (-(m:ℝ)*ε^2)
    have hd : 0 < d := Real.exp_pos _
    have hd1 : d ≤ 1/16 := (Real.exp_le_exp.mpr (by linarith [lt_of_not_ge weak] : -(m:ℝ)*ε^2 ≤ -b)).trans hexp.le
    obtain ⟨x,hx⟩ := worst_input a hε hε1 hd hd1 hM.le (le_refl _) (weaken a (le_refl _) (le_of_not_ge large) accurate)
    refine ⟨x, (min_le_left _ _).trans ?_⟩
    rw [one_div,Real.log_inv,Real.log_exp] at hx
    rw [div_le_iff₀ (by positivity)] at hx
    apply (mul_le_mul_iff_left₀ (show 0<ε^2 by positivity)).mp
    nlinarith [mul_nonneg (sq_nonneg ε) (hcost x)]

end
end SqrtPrecision
