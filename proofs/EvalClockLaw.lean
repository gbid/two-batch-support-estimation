import EvalClockPair
import EvalClockSum

namespace EvalClock
open ORDiscovery EvalPlan ORClockPolicy Finset
variable {n : ℕ} {S : Type*} [Fintype S] {Z : Type*}

theorem first_law (π : S → ℝ) (p : S → Family n Z) (M w : ℕ) (hw : 1 ≤ w)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hu : ∀ k < M+w, b k < 1)
    {θ Q : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (hp : ∀ s, 0 ≤ π s) (hQ : 0 ≤ Q)
    (pr : ∀ s m, m ≤ M+w → Prefix (p s m).first (p s (M+w)).first)
    (F : S → ℝ) (paid : ∀ s x, (hits (p s (M+w)).first x : ℝ) ≤ F s)
    (budget : ∑ s, π s*F s ≤ Q) :
    ∑ h ∈ range w, ∑ j ∈ range M, Zcost π p j h b θ ≤ 8*(w:ℝ)^3*Q := by
  let C := (w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2
  have H (s : S) := first_sum (p s) (M+w) w (range M) b hb hu hθ hm
    (fun j hj h hh => by have := mem_range.mp hj; omega) (pr s) (F s) (paid s)
  have nonneg : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ = ∑ s, π s * ∑ h ∈ range w, ∑ j ∈ range M, ∑ x,
        ORClockPrior.density n (fun k : Fin (j+h+1) => b k) x *
          z (p s (j+h+1)) b (Slots.honestAlt b j h θ) x := by
      unfold Zcost joint
      simp_rw [mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [sum_comm]
    _ ≤ ∑ s, π s * (C*F s) := sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (H s) (hp s))
    _ = C * ∑ s, π s * F s := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ C*Q := mul_le_mul_of_nonneg_left budget nonneg
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hQ
      have W : 1 ≤ (w:ℝ) := by exact_mod_cast hw
      have log := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      dsimp [C]
      calc
        _ ≤ (w:ℝ)*(2*w)*(4*w)*1 := by gcongr <;> linarith
        _ = _ := by ring

theorem second_law (π : S → ℝ) (p : S → Family n Z) (a : ℕ) (J : Finset ℕ)
    (hbJ : ∀ j ∈ J, j ≤ a) (b : ℕ → ℝ) (hb : ∀ k < a+1, 0 < b k ∧ b k ≤ 1/2)
    {θ Q : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (hp : ∀ s, 0 ≤ π s)
    (B : S → (Fin n → Fin (a+1) → Bool) → ℝ)
    (paid : ∀ s x y, let P := p s (a+1); let H := history P x
      (hits (P.second H) ((Clock n (a+1)).patch H y) : ℝ) ≤ B s x)
    (budget : ∀ x, ∑ s, π s*B s x ≤ Q) :
    ∑ j ∈ J, Kcost π p j (a-j) b θ ≤ 4*θ^2*Q := by
  let m := a+1
  let D (x : Fin n → Fin m → Bool) := ORClockPrior.density n (fun k : Fin m => b k) x
  let F (s : S) (x : Fin n → Fin m → Bool) (j : ℕ) :=
    kl (p s m) (Slots.honestBase b j (a-j)) (Slots.honestAlt b j (a-j) θ) x
  have Dnn (x) : 0 ≤ D x := ORClockPrior.density_nonneg n (fun k : Fin m => b k) (fun k =>
    ⟨(hb k k.isLt).1.le,(hb k k.isLt).2.trans (by norm_num)⟩) x
  have Dnorm : ∑ x, D x = 1 := ORClockPolicy.normalization m b
  have point (s : S) (x) : ∑ j ∈ J, F s x j ≤ 4*θ^2*B s x :=
    second_sum a (p s (a+1)) b J x hθ hm hb (B s x) (paid s x)
  have split (j : ℕ) (hj : j ∈ J) : Kcost π p j (a-j) b θ = ∑ s, π s * ∑ x, D x * F s x j := by
    unfold Kcost joint
    rw [show j+(a-j)=a by have := hbJ j hj; omega]
  calc
    _ = ∑ x, D x * ∑ s, π s * ∑ j ∈ J, F s x j := by
      rw [sum_congr rfl split]
      simp_rw [mul_sum,mul_left_comm (D _)]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [sum_comm]
    _ ≤ ∑ x, D x * ∑ s, π s * (4*θ^2*B s x) := by
      exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (point s x) (hp s)) (Dnn x))
    _ ≤ ∑ x, D x * (4*θ^2*Q) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (Dnn x)
      calc
        _ = 4*θ^2 * ∑ s, π s*B s x := by
          rw [mul_sum]
          apply sum_congr rfl
          intro s _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (budget _) (by positivity)
    _ = _ := by rw [←sum_mul,Dnorm,one_mul]

end EvalClock
