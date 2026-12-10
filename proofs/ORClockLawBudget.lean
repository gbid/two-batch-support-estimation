import ORClockPair

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots ORClockPrior TwoBatchPolicy Finset
variable {n : ℕ} {S : Type*} [Fintype S] {Z : Type*}

private theorem first_le (π : S → ℝ) (p : S → Policy (Pool n) Bool Z)
    (hp : ∀ s, 0 ≤ π s) {Q : ℝ} (budget : ∀ input : Pool n,
      ∑ s, π s*cost (p s) (reply input) ≤ Q) :
    ∑ s, π s*((p s).first.length : ℝ) ≤ Q := by
  refine (sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_left
    (show ((p s).first.length : ℝ) ≤ cost (p s) (reply ∅) by
      unfold cost; exact_mod_cast Nat.le_add_right _ _) (hp s))).trans (budget ∅)

theorem first_law_budget (π : S → ℝ) (p : S → Policy (Pool n) Bool Z)
    (M w : ℕ) (hw : 1 ≤ w) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hu : ∀ k < M+w, b k ≤ 1)
    {θ Q : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (hp : ∀ s, 0 ≤ π s)
    (budget : ∀ input : Pool n, ∑ s, π s*cost (p s) (reply input) ≤ Q) :
    ∑ h ∈ range w, ∑ j ∈ range M, Zcost π p j h b θ ≤ 8*(w:ℝ)^3*Q := by
  let C := (w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2
  have H (s : S) := sum_prefixPenalty (p s).first (M+w) w (range M) b hb hu hθ hm
    (fun j hj h hh => by have := mem_range.mp hj; omega)
  have f (j h : ℕ) : Zcost π p j h b θ =
      ∑ s, π s * prefixPenalty (p s).first (j+h+1) b (honestAlt b j h θ) := by
    unfold Zcost joint
    apply sum_congr rfl
    intro s _
    congr 1
    unfold prefixPenalty average z
    rw [grid_prior]
  have nonneg : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ = ∑ s, π s * ∑ h ∈ range w, ∑ j ∈ range M,
        prefixPenalty (p s).first (j+h+1) b (honestAlt b j h θ) := by
      simp_rw [f,Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
    _ ≤ ∑ s, π s * (C*(p s).first.length) :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (H s) (hp s))
    _ = C * ∑ s, π s * (p s).first.length := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ C*Q := mul_le_mul_of_nonneg_left (first_le π p hp budget) nonneg
    _ ≤ _ := by
      have q0 : 0 ≤ Q := (sum_nonneg fun s _ => mul_nonneg (hp s) (Nat.cast_nonneg _)).trans (first_le π p hp budget)
      apply mul_le_mul_of_nonneg_right _ q0
      have W : 1 ≤ (w:ℝ) := by exact_mod_cast hw
      have log := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      dsimp [C]
      calc
        _ ≤ (w:ℝ)*(2*w)*(4*w)*1 := by gcongr <;> linarith
        _ = _ := by ring

/-- Average the single-anchor conditional KL charge over the honest anchor
and the private seed. The width is bounded by the fixed-input worst expected
cost since the anchor's marked support is independent of the seed. -/
theorem second_law_budget (π : S → ℝ) (p : S → Policy (Pool n) Bool Z)
    (a : ℕ) (J : Finset ℕ) (hbJ : ∀ j ∈ J, j ≤ a)
    (b : ℕ → ℝ) (hb : ∀ k < a+1, 0 < b k ∧ b k ≤ 1/2) {θ Q : ℝ}
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (hp : ∀ s, 0 ≤ π s)
    (budget : ∀ input : Pool n, ∑ s, π s*cost (p s) (reply input) ≤ Q) :
    ∑ j ∈ J, Kcost π p j (a-j) b θ ≤ 4*θ^2*Q := by
  let m := a+1
  let D (x : Fin n → Fin m → Bool) := density n (fun k : Fin m => b k) x
  let F (s : S) (x : Fin n → Fin m → Bool) (j : ℕ) :=
    kl (p s) m (honestBase b j (a-j)) (honestAlt b j (a-j) θ) x
  let input (x : Fin n → Fin m → Bool) := univ.filter (fun i => ORClockPrior.active (x i))
  have Dnn (x) : 0 ≤ D x := density_nonneg n (fun k : Fin m => b k) (fun k =>
    ⟨(hb k k.isLt).1.le,(hb k k.isLt).2.trans (by norm_num)⟩) x
  have Dnorm : ∑ x, D x = 1 := normalization m b
  have point (s : S) (x) : ∑ j ∈ J, F s x j ≤ 4*θ^2*cost (p s) (reply (input x)) := by
    have H := sum_cost (p s) a b J x hθ hm hb
    rw [matrix_support] at H
    refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold cost
    exact_mod_cast Nat.le_add_left _ _
  have split (j : ℕ) (hj : j ∈ J) : Kcost π p j (a-j) b θ = ∑ s, π s * ∑ x, D x * F s x j := by
    unfold Kcost joint
    rw [show j+(a-j)=a by have := hbJ j hj; omega]
  calc
    _ = ∑ x, D x * ∑ s, π s * ∑ j ∈ J, F s x j := by
      rw [sum_congr rfl split]
      simp_rw [Finset.mul_sum,mul_left_comm (D _)]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ ≤ ∑ x, D x * ∑ s, π s * (4*θ^2*cost (p s) (reply (input x))) := by
      exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (point s x) (hp s)) (Dnn x))
    _ ≤ ∑ x, D x * (4*θ^2*Q) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (Dnn x)
      calc
        _ = 4*θ^2 * ∑ s, π s*cost (p s) (reply (input x)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro s _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (budget _) (by positivity)
    _ = _ := by rw [←sum_mul,Dnorm,one_mul]

end ORClockPolicy
