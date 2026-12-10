import EvalClockLaw
import ORClockRectangle

namespace EvalClock
open ORDiscovery EvalPlan ORClockPolicy ORClockPrior OROverlapAggregate Finset MeasureTheory
variable {n : ℕ} {S : Type*} [Fintype S]
noncomputable section
open scoped Classical

/-- Every tested dyadic stage forces a first-history likelihood penalty or a
second-design information cost. The only statistical premise is the submitted
policy's accuracy on every fixed support. -/
theorem dyadic_pair (π : S → ℝ) (p : S → Family n ℝ)
    (j h : ℕ) {d ε L shift : ℝ} (hd : 0 < d) (he : 0 < ε) (he1 : ε ≤ 1/32)
    (hL : 16 ≤ L) (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1)
    (small : dyadic d j ≤ 1/16) (large : 32*L ≤ n*dyadic d j*ε^2)
    (base : ∀ k < j+h+1, dyadic d k < 1)
    (hs : 4*shift ≤ n*dyadic d j)
    (acc : ∀ x : Fin n → Fin (j+h+1) → Bool, ∑ s, π s*TestingLower.errorIndicator ε
      (shift+count n x) (run (p s (j+h+1)) x) ≤ Real.exp (-L)) :
    L/2 ≤ 8*(Zcost π p j h (dyadic d) 0 + Zcost π p j h (dyadic d) (16*ε) +
      Kcost π p j h (dyadic d) (16*ε)) := by
  let m := j+h+1
  let : MeasurableSpace S := ⊤
  obtain ⟨μ,hμ,law⟩ := finiteMeasure π hp norm
  let : IsProbabilityMeasure μ := hμ
  let out (x : Fin n → Fin m → Bool) (s : S) := run (p s m) x
  have hevent (x : Fin n → Fin m → Bool) :
      μ.real {s | ε*(shift+count n x) < |out x s-(shift+count n x)|} ≤ Real.exp (-L) := by
    rw [law]
    convert acc x using 1
    apply sum_congr rfl
    intro s _
    simp only [out,TestingLower.errorIndicator]
    split_ifs <;> first | rfl | linarith
  obtain ⟨mid,hu,hv⟩ := dyadic_test μ hd.le he he1 n j h small large hs out hevent
  let test (z : ℝ) := decide (mid < z)
  apply one_pair π p j h (dyadic d) test hL hp norm (by positivity) (by linarith)
    (fun k hk => ⟨by unfold dyadic; positivity,base k hk⟩)
  · unfold joint
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [law] at hu
    convert hu using 1
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    change π s * (density n (high d j h) x * event (fun z => !(test z))
      (out x s)) = _
    simp only [event,test,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]
    ring
  · unfold joint
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [law] at hv
    convert hv using 1
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    change π s * (density n (low d ε j h) x * event test
      (out x s)) = _
    simp only [event,test,decide_eq_true_eq]
    ring

/-- Finite overlap bound for genuine chronological two-batch discovery
programs. A first plan at each anchor is a prefix of one longest plan.
The permitted bounds on first and second positive reads can depend on the
private seed, and the second allowance can also depend on the anchor input. -/
theorem rectangle_budget (π : S → ℝ) (p : S → Family n ℝ)
    (M w : ℕ) (hw : 1 ≤ w) (hm : w ≤ M) {d ε L Q shift : ℝ}
    (hd : 0 < d) (he : 0 < ε) (he1 : ε ≤ 1/32) (hL : 16 ≤ L) (hQ : 0 ≤ Q)
    (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1)
    (small : ∀ k < M+w, dyadic d k ≤ 1/16) (large : 32*L ≤ n*d*ε^2)
    (hs : 4*shift ≤ n*d)
    (acc : ∀ m ≤ M+w, ∀ x : Fin n → Fin m → Bool,
      ∑ s, π s*TestingLower.errorIndicator ε (shift+count n x) (run (p s m) x) ≤ Real.exp (-L))
    (pr : ∀ s m, m ≤ M+w → Prefix (p s m).first (p s (M+w)).first)
    (F : S → ℝ) (firstHits : ∀ s x, (hits (p s (M+w)).first x : ℝ) ≤ F s)
    (firstBudget : ∑ s, π s*F s ≤ Q)
    (B : (m : ℕ) → S → (Fin n → Fin m → Bool) → ℝ)
    (secondHits : ∀ a < M+w, ∀ s x y, let P := p s (a+1); let H := history P x
      (hits (P.second H) ((Clock n (a+1)).patch H y) : ℝ) ≤ B (a+1) s x)
    (secondBudget : ∀ a < M+w, ∀ x, ∑ s, π s*B (a+1) s x ≤ Q) :
    M*w*L ≤ 256*(w:ℝ)^3*Q + 32768*ε^2*M*Q := by
  let b := dyadic d
  have bp (k : ℕ) : 0 < b k := by dsimp [b,dyadic]; positivity
  apply rectangle M w hm hQ (fun j h => Zcost π p j h b 0) (fun j h => Zcost π p j h b (16*ε))
    (fun j h => Kcost π p j h b (16*ε))
  · intro j hj h hh
    have low : d ≤ dyadic d j := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
    have low' := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) n)
    exact dyadic_pair π p j h hd he he1 hL hp norm (small j (by omega))
      (large.trans (mul_le_mul_of_nonneg_right low' (sq_nonneg ε)))
      (fun k hk => (small k (by omega)).trans_lt (by norm_num)) (hs.trans low') (acc _ (by omega))
  · exact first_law π p M w hw b bp (fun k hk => (small k hk).trans_lt (by norm_num)) le_rfl
      (by norm_num) hp hQ pr F firstHits firstBudget
  · exact first_law π p M w hw b bp (fun k hk => (small k hk).trans_lt (by norm_num)) (by positivity)
      (by linarith) hp hQ pr F firstHits firstBudget
  · intro a ha
    exact second_law π p a _ (fun j hj => (mem_filter.mp hj).2.1) b
      (fun k hk => ⟨bp _,(small k (by omega)).trans (by norm_num)⟩)
      (by positivity) (by linarith) hp (B _) (secondHits a ha) (secondBudget a ha)

end
end EvalClock
