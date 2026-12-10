import ORClockLawBudget
import TestingLower
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots ORClockPrior OROverlapAggregate TwoBatchPolicy Finset MeasureTheory
variable {n : ℕ} {S : Type*} [Fintype S]
noncomputable section
open scoped Classical

private theorem finiteMeasure (π : S → ℝ) (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1) :
    letI : MeasurableSpace S := ⊤
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ ∀ P : S → Prop,
      μ.real {s | P s} = ∑ s, π s * if P s then (1:ℝ) else 0 := by
  letI : MeasurableSpace S := ⊤
  have E : ∑ s, ENNReal.ofReal (π s) = 1 := by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun s _ => hp s),norm,ENNReal.ofReal_one]
  let w := PMF.ofFintype (fun s => ENNReal.ofReal (π s)) E
  refine ⟨w.toMeasure,inferInstance,?_⟩
  intro P
  have meas : MeasurableSet {s : S | P s} := trivial
  rw [measureReal_def,PMF.toMeasure_ofFintype_apply E _ meas,tsum_fintype,ENNReal.toReal_sum]
  · apply sum_congr rfl
    intro s _
    by_cases h : P s <;> simp [Set.indicator_apply,h,ENNReal.toReal_ofReal (hp s)]
  · intro s _
    by_cases h : P s <;> simp [Set.indicator_apply,h]

/-- Every tested dyadic stage forces a first-history likelihood penalty or a
second-design information cost. The only statistical premise is the submitted
policy's accuracy on every fixed support. -/
theorem dyadic_pair (π : S → ℝ) (p : S → Policy (Pool n) Bool ℝ)
    (j h : ℕ) {d ε L : ℝ} (hd : 0 < d) (he : 0 < ε) (he1 : ε ≤ 1/32)
    (hL : 16 ≤ L) (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1)
    (small : dyadic d j ≤ 1/16) (large : 32*L ≤ n*dyadic d j*ε^2)
    (base : ∀ k < j+h+1, dyadic d k < 1)
    (acc : ∀ input : Pool n, ∑ s, π s * TestingLower.errorIndicator ε input.card
      (output (p s) (reply input) (reply input)) ≤ Real.exp (-L)) :
    L/2 ≤ 8*(Zcost π p j h (dyadic d) 0 + Zcost π p j h (dyadic d) (16*ε) +
      Kcost π p j h (dyadic d) (16*ε)) := by
  let m := j+h+1
  letI : MeasurableSpace S := ⊤
  obtain ⟨μ,hμ,law⟩ := finiteMeasure π hp norm
  letI : IsProbabilityMeasure μ := hμ
  let marked (x : Fin n → Fin m → Bool) := univ.filter (fun i => ORClockPrior.active (x i))
  let out (x : Fin n → Fin m → Bool) (s : S) := output (p s) (reply (marked x)) (reply (marked x))
  have card (x : Fin n → Fin m → Bool) : ((marked x).card:ℝ) = count n x := by
    simpa only [matrix_support,marked] using matrix_count ([] : List (Pool n)) m x
  have hevent (x : Fin n → Fin m → Bool) :
      μ.real {s | ε*(0+count n x) < |out x s-(0+count n x)|} ≤ Real.exp (-L) := by
    rw [law]
    convert acc (marked x) using 1
    apply sum_congr rfl
    intro s _
    simp only [zero_add,out,TestingLower.errorIndicator,card]
    split_ifs <;> first | rfl | linarith
  obtain ⟨mid,hu,hv⟩ := dyadic_test μ hd.le he he1 n j h small large (shift:=0)
    (by have z : 0 ≤ dyadic d j := by unfold dyadic; positivity
        simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) z) out hevent
  let test (z : ℝ) := decide (mid < z)
  have Obs (s : S) (x : Fin n → Fin m → Bool) :
      observed (p s) (grid n m) (matrixSlots (p s).first m x) = out x s := by
    simp only [observed,matrix_support,out,marked]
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
      (observed (p s) (grid n m) (matrixSlots (p s).first m x))) = _
    rw [Obs]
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
      (observed (p s) (grid n m) (matrixSlots (p s).first m x))) = _
    rw [Obs]
    simp only [event,test,decide_eq_true_eq]
    ring

/-- Two-batch overlap inequality on a rectangular dyadic grid, with actual
worst-input expected widths and arbitrarily intersecting ordinary OR pools. -/
theorem rectangle_budget (π : S → ℝ) (p : S → Policy (Pool n) Bool ℝ)
    (M w : ℕ) (hw : 1 ≤ w) (hm : w ≤ M) {d ε L Q : ℝ}
    (hd : 0 < d) (he : 0 < ε) (he1 : ε ≤ 1/32) (hL : 16 ≤ L)
    (hp : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1)
    (small : ∀ k < M+w, dyadic d k ≤ 1/16) (large : 32*L ≤ n*d*ε^2)
    (acc : ∀ input : Pool n, ∑ s, π s*TestingLower.errorIndicator ε input.card
      (output (p s) (reply input) (reply input)) ≤ Real.exp (-L))
    (budget : ∀ input : Pool n, ∑ s, π s*cost (p s) (reply input) ≤ Q) :
    M*w*L ≤ 256*(w:ℝ)^3*Q + 32768*ε^2*M*Q := by
  let b := dyadic d
  have B (k : ℕ) : 0 < b k := by dsimp [b,dyadic]; positivity
  have q0 : 0 ≤ Q := (sum_nonneg fun s _ => mul_nonneg (hp s) (Nat.cast_nonneg _)).trans (budget ∅)
  apply rectangle M w hm q0 (fun j h => Zcost π p j h b 0) (fun j h => Zcost π p j h b (16*ε))
    (fun j h => Kcost π p j h b (16*ε))
  · intro j hj h hh
    have low : d ≤ dyadic d j := by
      exact le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
    have strong := large.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) n)) (sq_nonneg ε))
    exact dyadic_pair π p j h hd he he1 hL hp norm (small j (by omega)) strong
      (fun k hk => (small k (by omega)).trans_lt (by norm_num)) acc
  · exact first_law_budget π p M w hw b B
      (fun k hk => (small k hk).trans (by norm_num)) le_rfl (by norm_num) hp budget
  · exact first_law_budget π p M w hw b B
      (fun k hk => (small k hk).trans (by norm_num)) (by positivity) (by linarith) hp budget
  · intro a ha
    apply second_law_budget π p a _ (fun j hj => (mem_filter.mp hj).2.1) b
    · exact fun k hk => ⟨B k,(small k (by omega)).trans (by norm_num)⟩
    · positivity
    · linarith
    · exact hp
    · exact budget

end
end ORClockPolicy
