import NumericDimension
import FirstActivePrecision

namespace NumericPrecision
open FirstActive ConditionalCompile ConditionalMass PivotReplay ConditionalTransfer FirstActivePrecision
noncomputable section

/-- Compile a finite weighted mixture into independent estimator coins. -/
theorem realize {m : ℕ} {A : Type} [DecidableEq A] (π : A→ℝ) (pos : ∀ a,0≤π a)
    (E : A→TestingLower.Estimator m) (S : Finset A) :
    ∃ mix : TestingLower.Estimator m, ∀ x f k,
      (∑ a∈S,π a)*TestingLower.estimatorExpect mix x f k =
        ∑ a∈S,π a*TestingLower.estimatorExpect (E a) x f k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.halt 0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨prev,hprev⟩ := ih
    let v := ∑ b∈S,π b
    let total := π a+v
    have hv : 0≤v := Finset.sum_nonneg (fun b _ => pos b)
    have ht : 0≤total := add_nonneg (pos _) hv
    cases eq_or_lt_of_le ht with
    | inl h =>
      have hz : π a=0 := by unfold total at h; linarith [pos a]
      refine ⟨prev,?_⟩
      intro x f k
      rw [Finset.sum_insert ha,Finset.sum_insert ha,hz,zero_mul,zero_add,zero_add,hprev]
    | inr h =>
      have hw : 0≤π a/total := div_nonneg (pos _) h.le
      have hw1 : π a/total≤1 := (div_le_one h).mpr (by unfold total; linarith)
      refine ⟨.choose (π a/total) hw hw1 prev (E a),?_⟩
      intro x f k
      rw [Finset.sum_insert ha,Finset.sum_insert ha,TestingLower.estimatorExpect]
      change total*((1-π a/total)*TestingLower.estimatorExpect prev x f k + (π a/total)*TestingLower.estimatorExpect (E a) x f k)=_
      have hp := hprev x f k
      change v*TestingLower.estimatorExpect prev x f k=_ at hp
      have hweight : total*(π a/total)=π a := by field_simp
      calc
        _ = (total-total*(π a/total))*TestingLower.estimatorExpect prev x f k + (total*(π a/total))*TestingLower.estimatorExpect (E a) x f k := by ring
        _ = _ := by rw [hweight,show total-π a=v by unfold total; ring,hp,add_comm]

private theorem model_size {m R : ℕ} (hr : 4*m+1<R) (x : TestingLower.Bits) (w : Vec m)
    (hw : w∈GeometricWeights.box (MassSimulation.geom (R:ℝ)⁻¹)) :
    (NumericDimension.supportSize (restrict x) w:ℝ)=TestingLower.shiftedCount m 1 x := by
  rw [NumericDimension.actual_size hr (restrict x) w hw,Nat.cast_add,Nat.cast_one,←count_eq]
  rfl

def correct {m t : ℕ} {A : Type} [Fintype A] (π : A→ℝ) (p : A→Policy m)
    (est : A→List (Reply m)→ℝ) (ε δ : ℝ) : Prop :=
    ∀ (R : ℕ),4*m+1<R → ∀ (x : Fin m → Bool) (w : Vec m),
      w∈GeometricWeights.box (MassSimulation.geom (R:ℝ)⁻¹) → (∀ i,∃ q : ℚ,(q:ℝ)=w i) →
      1-δ ≤ ∑ a,π a*trueEvent x w (p a)
        (fun h => |est a h-NumericDimension.supportSize x w| ≤ ε*NumericDimension.supportSize x w) [] t

private theorem relax {m t : ℕ} {A : Type} [Fintype A] {π : A→ℝ} (pos : ∀ a,0≤π a)
    {p : A→Policy m} {est : A→List (Reply m)→ℝ} {ε δ ε' δ' : ℝ}
    (he : ε≤ε') (hd : δ≤δ') (h : correct (t:=t) π p est ε δ) : correct (t:=t) π p est ε' δ' := by
  intro R hr x w hw hrat
  apply (show 1-δ'≤1-δ by linarith).trans ((h R hr x w hw hrat).trans _)
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (pos a)
  have hR : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hR₁ : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hs : 4*(m:ℝ)*(R:ℝ)⁻¹≤1 := by
    rw [←div_eq_mul_inv]; exact (div_le_one hR).mpr (by exact_mod_cast (show 4*m≤R by omega))
  apply event_mono (inv_pos.mpr hR) ((inv_le_one₀ hR).mpr hR₁) hs x w hw
  intro h hh
  exact hh.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

/-- Genuine full conditional probability estimation has the epsilon-squared
and logarithmic-confidence lower bound, already for finite rational input
families. The explicit inequality applies above the prior concentration
threshold, with a fixed query cap and arbitrary finite randomized tapes. -/
theorem randomized_precision_lower {m t : ℕ} (hm : 1 ≤ m) {ε δ : ℝ} (hε : 0<ε)
    (hε1 : ε≤1/32) (hδ : 0<δ) (hδ1 : δ≤1/32)
    (large : Real.exp (-(m:ℝ)*ε^2) ≤ 2*δ) {A : Type} [Fintype A]
    (π : A→ℝ) (pos : ∀ a,0≤π a) (norm : ∑ a,π a=1) (p : A→Policy m)
    (est : A→List (Reply m)→ℝ)
    (success : correct (t:=t) π p est ε δ) :
    Real.log (1/(2*δ)) ≤ 3600*ε^2*t := by
  classical
  obtain ⟨P,hP'⟩ := exists_nat_gt (max 2 ((2*(m:ℝ)+1)/δ))
  have hP : 2≤P := by exact_mod_cast ((le_max_left _ _).trans hP'.le : (2:ℝ)≤P)
  have hp : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have herr : 2*(m:ℝ)+1 ≤ δ*P := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hP'.le); linarith
  obtain ⟨D,R,hD,hR,hcomp⟩ := true_oracle_simulation (m:=m) hP t
  let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
  let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
  have hr : 0<R := by omega
  have hp' : 0<P := by omega
  have hB : 0<(B.card:ℝ) := by
    change 0<((FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)).card:ℝ)
    rw [FiniteGrid.card_box]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos hp') (Finset.prod_pos (fun i _ => by unfold RationalMass.lengths; positivity))
  let tr (a : A) (v : Fin m→ℤ) := (first_active_tree (W v) (p a) t).choose
  have htr (a : A) (v : Fin m→ℤ) (x : TestingLower.Bits) :
      FirstActive.runTree (FirstActive.oracle (restrict x)) (tr a v)=mockTrace (restrict x) (W v) (p a) t :=
    (first_active_tree (W v) (p a) t).choose_spec _
  let E (av : A × (Fin m→ℤ)) := estimator (est av.1) (tr av.1 av.2)
  let J : Finset (A × (Fin m→ℤ)) := Finset.univ ×ˢ B
  let weight (av : A × (Fin m→ℤ)) := π av.1
  obtain ⟨all,hall⟩ := realize weight (fun av => pos av.1) E J
  have total : ∑ av∈J,weight av=(B.card:ℝ) := by
    simp only [J,weight,Finset.sum_product,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,norm,mul_one]
  have cost (x : TestingLower.Bits) : TestingLower.estimatorExpect all x (fun _ k => (k:ℝ)) 0 = 3*t := by
    have hh := hall x (fun _ k => (k:ℝ)) 0
    rw [total] at hh
    simp only [E,estimator_correct,Nat.zero_add,Nat.cast_mul,Nat.cast_ofNat,←Finset.sum_mul,total] at hh
    exact (mul_left_cancel₀ hB.ne' hh)
  have acc (x : TestingLower.Bits) :
      TestingLower.estimatorExpect all x (fun z _ => TestingLower.errorIndicator ε (TestingLower.shiftedCount m 1 x) z) 0 ≤ 2*δ := by
    let good (a : A) (h : List (Reply m)) := |est a h-TestingLower.shiftedCount m 1 x|≤ε*TestingLower.shiftedCount m 1 x
    let S (a : A) := B.filter (fun v => good a (mockTrace (restrict x) (W v) (p a) t))
    let pr (a : A) (u : Fin m→ℤ) := trueEvent (restrict x) (W u) (p a) (good a) [] t
    have low (u : Fin m→ℤ) (hu : u∈B) : 1-δ≤∑ a,π a*pr a u := by
      have hw := RationalMass.weights_in_box hD hr hp' u hu
      have hh := success R hR (restrict x) (W u) hw (fun i => ⟨_,rfl⟩)
      simpa only [pr,good,model_size hR x (W u) hw] using hh
    have hlo : (B.card:ℝ)*(1-δ) ≤ ∑ a,π a*(∑ u∈B,pr a u) := by
      calc
        _ = ∑ _u∈B,(1-δ) := by simp only [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ∑ u∈B,∑ a,π a*pr a u := Finset.sum_le_sum low
        _ = ∑ a,∑ u∈B,π a*pr a u := Finset.sum_comm
        _ = _ := by simp [Finset.mul_sum]
    have hhi (a : A) : (∑ u∈B,pr a u)*(P:ℝ) ≤ (S a).card*P+(2*m+1)*B.card :=
      hcomp (restrict x) (p a) (good a)
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (hhi a) (pos a))
    simp only [←mul_assoc,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,norm,one_mul] at hsum
    have hgood : (B.card:ℝ)*(1-2*δ) ≤ ∑ a,π a*(S a).card := by
      apply (mul_le_mul_iff_left₀ hp).mp
      have hl := mul_le_mul_of_nonneg_right hlo hp.le
      have he := mul_le_mul_of_nonneg_right herr hB.le
      nlinarith
    have htranslate := hall x (fun z _ => TestingLower.errorIndicator ε (TestingLower.shiftedCount m 1 x) z) 0
    rw [total] at htranslate
    have row (a : A) : ∑ v∈B,TestingLower.errorIndicator ε (TestingLower.shiftedCount m 1 x) (est a (mockTrace (restrict x) (W v) (p a) t)) =
        (B.card:ℝ)-(S a).card := by
      calc
        _ = ∑ v∈B, (1 - (if good a (mockTrace (restrict x) (W v) (p a) t) then (1:ℝ) else 0)) := by
          apply Finset.sum_congr rfl; intro v hv
          by_cases h : good a (mockTrace (restrict x) (W v) (p a) t)
          · simp only [h,↓reduceIte,sub_self]; unfold good at h; simp [TestingLower.errorIndicator,h]
          · simp only [h,↓reduceIte,sub_zero]; unfold good at h; simp [TestingLower.errorIndicator,h]
        _ = _ := by simp [S,Finset.sum_sub_distrib,Finset.sum_boole]
    have ht : (∑ av∈J,weight av*TestingLower.estimatorExpect (E av) x (fun z _ => TestingLower.errorIndicator ε (TestingLower.shiftedCount m 1 x) z) 0) =
        B.card-∑ a,π a*(S a).card := by
      simp only [J,weight,E,Finset.sum_product,estimator_correct,htr,←Finset.mul_sum,row,mul_sub,
        Finset.sum_sub_distrib,←Finset.sum_mul,norm,one_mul]
    rw [ht] at htranslate
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith
  obtain ⟨x,hx⟩ := TestingLower.worst_input all hε hε1 (show 0<2*δ by positivity) (show 2*δ≤1/16 by linarith)
    (show (1:ℝ) ≤ m by exact_mod_cast hm) large acc
  rw [cost] at hx
  have he := (div_le_iff₀ (show 0<1200*ε^2 by positivity)).mp hx
  linarith

/-- The finite-domain saturation bound follows by weakening the requested
accuracy or confidence, so that one product testing prior has exactly the
required concentration exponent. -/
theorem saturated_precision_lower {m t : ℕ} (hm : 4096 ≤ m) {ε δ : ℝ} (hε : 0<ε)
    (hε1 : ε≤1/32) (hδ : 0<δ) (hδ1 : δ≤1/32) {A : Type} [Fintype A]
    (π : A→ℝ) (pos : ∀ a,0≤π a) (norm : ∑ a,π a=1) (p : A→Policy m)
    (est : A→List (Reply m)→ℝ) (success : correct (t:=t) π p est ε δ) :
    min (m:ℝ) (Real.log (1/(2*δ))/ε^2) ≤ 3600*t := by
  have hm' : (4096:ℝ) ≤ m := by exact_mod_cast hm
  have hM : 0<(m:ℝ) := by linarith
  have hsmall : 1 ≤ m := by omega
  by_cases large : Real.exp (-(m:ℝ)*ε^2)≤2*δ
  · have hl := randomized_precision_lower hsmall hε hε1 hδ hδ1 large π pos norm p est success
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · apply (min_le_left _ _).trans
    let b := Real.log 16
    have hb : 0<b := Real.log_pos (by norm_num)
    have hb4 : b≤4 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      unfold b; rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num at *; linarith
    have hexp : Real.exp (-b)=1/16 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<16)]; norm_num
    by_cases small : (m:ℝ)*ε^2≤b
    · let θ := Real.sqrt (b/m)
      have hθ : 0<θ := Real.sqrt_pos.mpr (div_pos hb hM)
      have hs : θ^2=b/m := Real.sq_sqrt (div_nonneg hb.le hM.le)
      have hscale : (m:ℝ)*θ^2=b := by rw [hs]; field_simp
      have hεθ : ε≤θ := by
        by_contra! h
        have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hθ.le (by decide : 2≠0)) hM
        linarith
      have hθ1 : θ≤1/32 := by
        by_contra! h
        have hh := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤1/32) (by decide : 2≠0)) hM
        nlinarith
      have hconc : Real.exp (-(m:ℝ)*θ^2)≤2*(1/32) := by rw [neg_mul, hscale,hexp]; norm_num
      have hl := randomized_precision_lower hsmall hθ hθ1 (by norm_num : (0:ℝ)<1/32) (le_refl _) hconc π pos norm p est (relax pos hεθ hδ1 success)
      norm_num only at hl
      change b ≤ 3600*θ^2*t at hl
      have hh := mul_le_mul_of_nonneg_left hl hM.le
      apply (mul_le_mul_iff_left₀ hb).mp
      calc
        (m:ℝ)*b ≤ m*(3600*θ^2*t) := hh
        _ = 3600*t*((m:ℝ)*θ^2) := by ring
        _ = 3600*t*b := by rw [hscale]
    · let d := Real.exp (-(m:ℝ)*ε^2)/2
      have hd : 0<d := by unfold d; positivity
      have hd' : δ≤d := by unfold d; linarith [lt_of_not_ge large]
      have hd1 : d≤1/32 := by
        have hh := Real.exp_le_exp.mpr (show -(m:ℝ)*ε^2≤ -b by linarith [lt_of_not_ge small])
        unfold d; rw [hexp] at hh; linarith
      have hdscale : 2*d=Real.exp (-(m:ℝ)*ε^2) := by unfold d; ring
      have hl := randomized_precision_lower hsmall hε hε1 hd hd1 hdscale.symm.le π pos norm p est (relax pos (le_refl _) hd' success)
      rw [hdscale,one_div,Real.log_inv,Real.log_exp] at hl
      apply (mul_le_mul_iff_left₀ (show 0<ε^2 by positivity)).mp
      linarith

end
end NumericPrecision
