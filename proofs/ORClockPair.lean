import ORClockExperiment
import ORClockWindow
import OROverlapAggregate

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots ORClockPrior OROverlapAggregate TwoBatchPolicy Finset
variable {n : ℕ} {S : Type*} [Fintype S] {Z : Type*}

noncomputable def joint (π : S → ℝ) (m : ℕ) (b : ℕ → ℝ) (f : S → (Fin n → Fin m → Bool) → ℝ) :=
  ∑ s, π s * ∑ x, density n (fun k : Fin m => b k) x * f s x

noncomputable def Zcost (π : S → ℝ) (p : S → Policy (Pool n) Bool Z) (j h : ℕ)
    (b : ℕ → ℝ) (θ : ℝ) :=
  joint π (j+h+1) b (fun s => z (p s) (j+h+1) b (honestAlt b j h θ))

noncomputable def Kcost (π : S → ℝ) (p : S → Policy (Pool n) Bool Z) (j h : ℕ)
    (b : ℕ → ℝ) (θ : ℝ) :=
  joint π (j+h+1) b (fun s => kl (p s) (j+h+1) (honestBase b j h) (honestAlt b j h θ))

private theorem joint_sum (π : S → ℝ) (m : ℕ) (b : ℕ → ℝ) (f : S → (Fin n → Fin m → Bool) → ℝ) :
    (∑ i : S × (Fin n → Fin m → Bool), (π i.1 * density n (fun k : Fin m => b k) i.2) * f i.1 i.2) =
      joint π m b f := by
  simp only [Fintype.sum_prod_type,joint,mul_assoc,Finset.mul_sum]

theorem normalization (m : ℕ) (b : ℕ → ℝ) :
    ∑ x, density n (fun k : Fin m => b k) x = 1 := by
  have H := grid_prior ([] : List (Pool n)) m b (fun _ => 1)
  simp only [mul_one,prob_total] at H
  exact H.symm

theorem high_ord (b : ℕ → ℝ) (j h : ℕ) (hb : ∀ k < j+h+1, 0 < b k ∧ b k < 1)
    (k : ℕ) (hk : k < j+h+1) :
    0 < honestBase b j h k ∧ honestBase b j h k ≤ b k ∧ b k < 1 := by
  obtain ⟨hl,hu⟩ := hb k hk
  unfold honestBase
  split
  · exact ⟨by positivity,div_le_self hl.le (one_le_pow₀ (by norm_num)),hu⟩
  · exact ⟨hl,le_rfl,hu⟩

theorem low_ord (b : ℕ → ℝ) (j h : ℕ) (hb : ∀ k < j+h+1, 0 < b k ∧ b k < 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (k : ℕ) (hk : k < j+h+1) :
    0 < honestAlt b j h θ k ∧ honestAlt b j h θ k ≤ b k ∧ b k < 1 := by
  have B := high_ord b j h hb k hk
  unfold honestAlt tilted
  split
  · exact ⟨mul_pos (by linarith) B.1,(mul_le_of_le_one_left B.1.le (by linarith)).trans B.2.1,B.2.2⟩
  · exact B

@[simp] theorem untilted (b : ℕ → ℝ) (j h : ℕ) : honestAlt b j h 0 = honestBase b j h := by
  funext k
  simp [honestAlt,tilted]

/-- The expected first log costs and second information of a single actual
test. Both estimates of its ordinary risk can be averaged over private seeds
before the likelihood transfer. -/
theorem one_pair (π : S → ℝ) (p : S → Policy (Pool n) Bool Z) (j h : ℕ) (b : ℕ → ℝ)
    (test : Z → Bool) {L θ : ℝ} (hL : 16 ≤ L) (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1)
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (hb : ∀ k < j+h+1, 0 < b k ∧ b k < 1)
    (errH : joint π (j+h+1) (honestBase b j h) (fun s x => event (fun z => !(test z))
      (observed (p s) (grid n (j+h+1)) (matrixSlots (p s).first (j+h+1) x))) ≤ 2*Real.exp (-L))
    (errL : joint π (j+h+1) (honestAlt b j h θ) (fun s x => event test
      (observed (p s) (grid n (j+h+1)) (matrixSlots (p s).first (j+h+1) x))) ≤ 2*Real.exp (-L)) :
    L/2 ≤ 8*(Zcost π p j h b 0 + Zcost π p j h b θ + Kcost π p j h b θ) := by
  let m := j+h+1
  let u := honestBase b j h
  let v := honestAlt b j h θ
  let mass (i : S × (Fin n → Fin m → Bool)) := π i.1 * density n (fun k : Fin m => b k) i.2
  have hu := high_ord b j h hb
  have hv := low_ord b j h hb hθ hm
  have mass_nn (i) : 0 ≤ mass i := mul_nonneg (hp _) (density_nonneg n (fun k : Fin m => b k) (fun k =>
    ⟨(hb k k.isLt).1.le,(hb k k.isLt).2.le⟩) _)
  have mass_sum : ∑ i, mass i = 1 := by
    simp only [mass,Fintype.sum_prod_type,←mul_sum,normalization,mul_one,norm]
  have ord (q : ℕ → ℝ) (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k < 1) :
      ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k ≤ 1 :=
    fun k hk => ⟨(bounds k hk).1,(bounds k hk).2.1,(bounds k hk).2.2.le⟩
  have pos (q : ℕ → ℝ) (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k < 1) :
      ∀ k < m, 0 < q k ∧ q k < 1 := fun k hk =>
        ⟨(bounds k hk).1,(bounds k hk).2.1.trans_lt (bounds k hk).2.2⟩
  have errors (q : ℕ → ℝ) (f : Z → Bool)
      (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k < 1)
      (err : joint π m q (fun s x => event f (observed (p s) (grid n m) (matrixSlots (p s).first m x))) ≤
        2*Real.exp (-L)) :
      ∑ i, mass i * retained L (z (p i.1) m b q i.2) (risk (p i.1) m q f i.2) ≤
        Real.exp (L/8)*(2*Real.exp (-L)) := by
    have e (s : S) := mul_le_mul_of_nonneg_left (transfer (p s) m b q f bounds (L/8)) (hp s)
    have E := Finset.sum_le_sum (s:=univ) (fun s _ => e s)
    calc
      _ = joint π m b (fun s x => retained L (z (p s) m b q x) (risk (p s) m q f x)) :=
        joint_sum _ _ _ _
      _ ≤ Real.exp (L/8)*joint π m q (fun s x => event f (observed (p s) (grid n m) (matrixSlots (p s).first m x))) := by
        unfold joint retained
        rw [Finset.mul_sum]
        convert E using 1
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left err (Real.exp_pos _).le
  have T := one_test mass (fun i => z (p i.1) m b u i.2) (fun i => z (p i.1) m b v i.2)
    (fun i => kl (p i.1) m u v i.2) (fun i => risk (p i.1) m u (fun z => !(test z)) i.2)
    (fun i => risk (p i.1) m v test i.2)
    hL mass_nn mass_sum
    (fun i => z_nonneg _ _ _ _ (ord u hu) _) (fun i => z_nonneg _ _ _ _ (ord v hv) _)
    (fun i => kl_nonneg _ _ _ _ _ (pos u hu) (pos v hv))
    (fun i => risk_nonneg _ _ _ _ _ (pos u hu)) (fun i => risk_nonneg _ _ _ _ _ (pos v hv))
    (errors u _ hu errH) (errors v _ hv errL)
    (fun i => test_cost _ _ _ _ _ _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))
      (pos u hu) (pos v hv))
  simpa only [mass,Zcost,Kcost,untilted,m,u,v,joint,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum] using T

end ORClockPolicy
