import PrefixDimension

namespace NumericDimension
open FirstActive ConditionalCompile ConditionalMass PivotReplay ConditionalTransfer PrefixDimension
noncomputable section

/-- Randomized protocol lower bound for genuine conditional prefix
identification. The finite private tape may have arbitrary (real) biases. -/
theorem identifiable {m t : ℕ} {A : Type} [Fintype A] (π : A→ℝ) (pos : ∀ a,0≤π a)
    (norm : ∑ a,π a=1) (p : A→Policy m) (out : A→List (Reply m)→ℕ)
    (K : Finset ℕ) (cut : ℕ→ℕ)
    (ok : ∀ (R : ℕ),4*m+1<R → ∀ k∈K,∀ w∈GeometricWeights.box (MassSimulation.geom (R:ℝ)⁻¹), (∀ i, ∃ q : ℚ,(q:ℝ)=w i) →
      (2/3:ℝ) ≤ ∑ a,π a * trueEvent (prefixBits (cut k)) w (p a) (fun h => out a h=k) [] t) :
    K.card≤2^(3*t+1) := by
  classical
  let P := 6*(2*m+1)
  have hP : 2≤P := by unfold P; omega
  obtain ⟨D,R,hD,hR,hcap⟩ := true_capacity (m:=m) hP t
  let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
  let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
  let F (a : A) (k : ℕ) (u : Fin m→ℤ) := trueEvent (prefixBits (cut k)) (W u) (p a) (fun h => out a h=k) [] t
  have hr : 0<R := by omega
  have hp : 0<P := by omega
  have hB : 0 < (B.card:ℝ) := by
    change 0<((FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)).card:ℝ)
    rw [FiniteGrid.card_box]
    exact_mod_cast Nat.mul_pos (Nat.pow_pos hp) (Finset.prod_pos (fun i _ => by unfold RationalMass.lengths; positivity))
  have low (k : ℕ) (hk : k∈K) (u : Fin m→ℤ) (hu : u∈B) : (2/3:ℝ) ≤ ∑ a,π a*F a k u :=
    ok R hR k hk _ (RationalMass.weights_in_box hD hr hp u hu) (fun i => ⟨_,rfl⟩)
  have lower : (K.card:ℝ)*(B.card*(2/3)) ≤ ∑ a,π a*(∑ k∈K,∑ u∈B,F a k u) := by
    calc
      _ = ∑ _k∈K,∑ _u∈B,(2/3:ℝ) := by simp
      _ ≤ ∑ k∈K,∑ u∈B,∑ a,π a*F a k u := Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (low k hk))
      _ = ∑ k∈K,∑ a,∑ u∈B,π a*F a k u := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a,∑ k∈K,∑ u∈B,π a*F a k u := Finset.sum_comm
      _ = _ := by simp [Finset.mul_sum]
  let bound := ((2:ℝ)^(3*t)*P+K.card*(2*m+1))*B.card
  have upper : (∑ a,π a*(∑ k∈K,∑ u∈B,F a k u))*(P:ℝ) ≤ bound := by
    calc
      _ = ∑ a,π a*((∑ k∈K,∑ u∈B,F a k u)*P) := by simp [Finset.sum_mul,mul_assoc]
      _ ≤ ∑ a,π a*bound := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcap (p a) K cut (out a)) (pos a))
      _ = _ := by rw [←Finset.sum_mul,norm,one_mul]
  have hu := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α:=ℝ) P)).trans upper
  have hc : (K.card:ℝ)*(2/3)*P≤(2:ℝ)^(3*t)*P+K.card*(2*m+1) := by
    apply (mul_le_mul_iff_left₀ hB).mp
    change _ ≤ bound
    convert hu using 1
    ring
  have hPeq : (P:ℝ)=6*(2*(m:ℝ)+1) := by simp [P]
  rw [hPeq] at hc
  have hc' : (K.card:ℝ)≤(2:ℝ)^(3*t+1) := by
    rw [pow_succ]
    by_contra! h
    have hb := mul_pos (sub_pos.mpr h) (show (0:ℝ)<2*m+1 by positivity)
    nlinarith
  exact_mod_cast hc'

/-- The non-anchor support of a prefix cutoff contains exactly k labels. -/
theorem prefix_card {m k : ℕ} (hk : k ≤ m) : (available (prefixBits k) (Finset.univ : Pool m)).card=k := by
  let e : Fin k ↪ Fin m := ⟨fun i => ⟨i.val,i.isLt.trans_le hk⟩,fun i j he => Fin.ext (congrArg (fun z : Fin m => z.val) he)⟩
  have he : available (prefixBits k) (Finset.univ : Pool m)=Finset.univ.map e := by
    ext i
    constructor
    · intro hi
      have hl := of_decide_eq_true (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val,hl⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true j.isLt⟩
  simp [he]

def target (k : ℕ) : ℝ := 1+4^(k+1)

def accurate (z s : ℝ) : Prop := 3*s ≤4*z ∧ 4*z≤5*s

private theorem unique_target {i j : ℕ} {z : ℝ} (hi : accurate z (target i)) (hj : accurate z (target j)) : i=j := by
  have no (a b : ℕ) (hab : a<b) (ha : accurate z (target a)) (hb : accurate z (target b)) : False := by
    have hex : a+2≤b+1 := by omega
    have hp := pow_le_pow_right₀ (a:=(4:ℝ)) (by norm_num) hex
    rw [show a+2=a+1+1 by omega,pow_succ] at hp
    have hpos : (1:ℝ)≤4^(a+1) := one_le_pow₀ (by norm_num)
    unfold accurate target at ha hb
    linarith [ha.2,hb.1]
  rcases lt_trichotomy i j with h|h|h
  · exact (no _ _ h hi hj).elim
  · exact h
  · exact (no _ _ h hj hi).elim

def classify (N : ℕ) (z : ℝ) : ℕ := by
  classical
  exact if h : ∃ k<N,accurate z (target k) then h.choose else 0

private theorem accurate_classify {N k : ℕ} {z : ℝ} (hk : k<N) (hz : accurate z (target k)) : classify N z=k := by
  have h : ∃ j<N,accurate z (target j) := ⟨k,hk,hz⟩
  simp only [classify,dite_eq_left h]
  exact unique_target h.choose_spec.2 hz

instance (z s : ℝ) : Decidable (accurate z s) := by unfold accurate; infer_instance

def supportSize {m : ℕ} (x : Fin m → Bool) (w : Vec m) : ℕ :=
  (if 0<anchor x w then 1 else 0)+(Finset.univ.filter (fun i => 0 < masked x w i)).card

theorem actual_size {m R : ℕ} (hr : 4*m+1<R) (x : Fin m → Bool) (w : Vec m)
    (hw : w∈GeometricWeights.box (MassSimulation.geom (R:ℝ)⁻¹)) :
    supportSize x w=1+(available x Finset.univ).card := by
  have hR : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hR₁ : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hs : 4*(m:ℝ)*(R:ℝ)⁻¹≤1 := by
    rw [←div_eq_mul_inv]
    exact (div_le_one hR).mpr (by exact_mod_cast (show 4*m≤R by omega))
  have hκ := inv_pos.mpr hR
  have hκ1 := (inv_le_one₀ hR).mpr hR₁
  have hn := nonnegative_mass hκ.le hκ1 hs x w hw ⟨true,∅⟩
  have h0 := zero_returns_failure hκ hκ1 hs x w hw ⟨true,∅⟩
  simp [mass,markedSum,trueCanonicalName] at hn h0
  have ha : 0<anchor x w := lt_of_le_of_ne hn (Ne.symm h0)
  have same : Finset.univ.filter (fun i => 0 < masked x w i)=available x Finset.univ := by
    ext i
    have wp : 0<w i := (show 0<MassSimulation.geom (R:ℝ)⁻¹ i from pow_pos hκ _).trans_le (hw.1 i)
    simp only [available,Finset.mem_filter,Finset.mem_univ,true_and]
    cases h : x i <;> simp [masked,h,wp]
  simp [supportSize,ha,same]

/-- Actual numerical estimation lower bound. If a randomized, t-query
COND-EVAL estimator attains 25% relative accuracy at success 2/3 on every
rational geometric input, then the domain cannot contain more than
2^(3t+1) distinct geometric scales. Choosing N=floor(log_4 m) yields the
Omega(log log m) query lower bound. All sampled names and exact masses
are available to subsequent queries. -/
theorem randomized_relative_lower {m N t : ℕ} (fits : 4^N ≤ m) {A : Type} [Fintype A]
    (π : A→ℝ) (pos : ∀ a,0≤π a) (norm : ∑ a,π a=1) (p : A→Policy m)
    (est : A→List (Reply m)→ℝ)
    (success : ∀ (R : ℕ),4*m+1<R → ∀ (x : Fin m → Bool) (w : Vec m),
      w∈GeometricWeights.box (MassSimulation.geom (R:ℝ)⁻¹) → (∀ i,∃ q : ℚ,(q:ℝ)=w i) →
      (2/3:ℝ) ≤ ∑ a,π a * trueEvent x w (p a) (fun h => accurate (est a h) (supportSize x w)) [] t) :
    N ≤ 2^(3*t+1) := by
  let cut (k : ℕ) := 4^(k+1)
  let out (a : A) (h : List (Reply m)) := classify N (est a h)
  apply (show (Finset.range N).card≤2^(3*t+1) → N≤2^(3*t+1) by simp)
  apply identifiable π pos norm p out (Finset.range N) cut
  intro R hr k hk w hw rat
  have hk' := Finset.mem_range.mp hk
  have hx : cut k ≤ m := (Nat.pow_le_pow_right (by decide : 0<4) (show k+1≤N from hk')).trans fits
  let x : Fin m → Bool := prefixBits (cut k)
  have hs := actual_size hr x w hw
  rw [show (available x Finset.univ).card=cut k from prefix_card hx] at hs
  have size : (supportSize x w:ℝ)=target k := by rw [hs]; simp [cut,target]
  have hR : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hR₁ : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hκ := inv_pos.mpr hR
  have hκ1 := (inv_le_one₀ hR).mpr hR₁
  have he : 4*(m:ℝ)*(R:ℝ)⁻¹≤1 := by
    rw [←div_eq_mul_inv]; exact (div_le_one hR).mpr (by exact_mod_cast (show 4*m≤R by omega))
  apply (success R hr x w hw rat).trans
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (pos a)
  apply event_mono hκ hκ1 he x w hw
  intro h hy
  exact accurate_classify hk' (size ▸ hy)

end
end NumericDimension
