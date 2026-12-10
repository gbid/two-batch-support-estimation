import ORClockDecision
import ORAnchorBudget
import Mathlib.Algebra.Ring.GeomSum

/-! Honest stage probabilities for an anchor and a tested offset. -/
namespace ORClockPrior

open Finset ORDiscovery.Slots
noncomputable section
open scoped Classical

def dyadic (d : ℝ) (k : ℕ) := d * 2^k

def high (d : ℝ) (j h : ℕ) (k : Fin (j+h+1)) :=
  honestBase (dyadic d) j h k

def pivot (j h : ℕ) : Fin (j+h+1) := ⟨j, by omega⟩

def low (d ε : ℝ) (j h : ℕ) (k : Fin (j+h+1)) :=
  honestAlt (dyadic d) j h (16*ε) k

@[simp] theorem high_pivot (d : ℝ) (j h : ℕ) : high d j h (pivot j h) = dyadic d j := by
  simp [high,pivot,honestBase]

theorem low_eq_update (d ε : ℝ) (j h : ℕ) :
    low d ε j h = Function.update (high d j h) (pivot j h) ((1-16*ε)*dyadic d j) := by
  funext k
  by_cases hk : k = pivot j h
  · subst k; simp [low,honestAlt,tilted,honestBase,pivot]
  · have hn : (k : ℕ) ≠ j := by intro e; exact hk (Fin.ext e)
    simp [low,high,honestAlt,tilted,hn,Function.update_of_ne hk]

private theorem dyadic_sum (d : ℝ) (m : ℕ) :
    ∑ i ∈ range m, dyadic d i = d * (2^m-1) := by
  simp only [dyadic,←Finset.mul_sum]
  have z := geom_sum_mul (2:ℝ) m
  norm_num at z
  rw [z]

theorem high_sum (d : ℝ) (hd : 0 ≤ d) (j h : ℕ) :
    ∑ k, high d j h k ≤ 3*dyadic d j := by
  unfold high
  rw [Fin.sum_univ_eq_sum_range (honestBase (dyadic d) j h)]
  rw [show j+h+1 = (j+1)+h by omega,Finset.sum_range_add]
  have hu : ∑ k ∈ range (j+1), honestBase (dyadic d) j h k =
      ∑ k ∈ range (j+1), dyadic d k := by
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    simp [honestBase,show ¬ j<k by omega]
  have hv : ∑ k ∈ range h, honestBase (dyadic d) j h (j+1+k) =
      (d * 2^(j+1) * (2^h-1)) / 2^(h+3) := by
    calc
      _ = ∑ k ∈ range h, dyadic (d * 2^(j+1)) k / 2^(h+3) := by
        apply sum_congr rfl
        intro k hk
        have := mem_range.mp hk
        simp [honestBase,show j < j+1+k by omega,show j+1+k ≤ j+h by omega,
          dyadic,pow_add,mul_assoc]
      _ = _ := by rw [←sum_div,dyadic_sum]
  rw [hu,hv,dyadic_sum]
  unfold dyadic
  rw [add_comm _ (_ / _),←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  rw [pow_add (2:ℝ) h 3,pow_succ]
  nlinarith [mul_nonneg hd (show 0 ≤ (2:ℝ)^j by positivity),
    mul_nonneg (mul_nonneg hd (show 0 ≤ (2:ℝ)^j by positivity)) (show 0 ≤ (2:ℝ)^h by positivity),
    mul_nonneg hd (show 0 ≤ (2:ℝ)^h by positivity)]

theorem high_bounds {d : ℝ} (hd : 0 ≤ d) (j h : ℕ) (small : dyadic d j ≤ 1/16) :
    ∀ k, 0 ≤ high d j h k ∧ high d j h k ≤ 1 := by
  have pos (k : Fin (j+h+1)) : 0 ≤ high d j h k := by
    unfold high honestBase dyadic
    split <;> positivity
  intro k
  exact ⟨pos k, (single_le_sum (f:=high d j h) (fun i _ => pos i) (mem_univ k)).trans
    ((high_sum d hd j h).trans (by linarith))⟩

theorem dyadic_gap {d ε : ℝ} (hd : 0 ≤ d) (he : 0 ≤ ε) (j h : ℕ) (small : dyadic d j ≤ 1/16) :
    4*ε*bias (high d j h) ≤ bias (high d j h) - bias (low d ε j h) := by
  have s := high_sum d hd j h
  have b := isolated_stage (high d j h) (pivot j h) he (high_bounds hd j h small)
    (by linarith only [s,small]) (by simpa only [high_pivot] using s)
  simpa only [low_eq_update,high_pivot] using b

theorem bias_ge_stage {K : Type*} [Fintype K] (p : K → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : K) : p k ≤ bias p := by
  classical
  unfold bias
  rw [←mul_prod_erase _ (fun j => 1-p j) (mem_univ k)]
  have h := prod_le_one₀ (s:=univ.erase k) (f:=fun i => 1-p i)
    (fun i _ => sub_nonneg.mpr (hp i).2) (fun i _ => by linarith [(hp i).1])
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hp k).2)]

theorem low_bounds {d ε : ℝ} (hd : 0 ≤ d) (he : 0 ≤ ε) (he1 : ε ≤ 1/32)
    (j h : ℕ) (small : dyadic d j ≤ 1/16) :
    ∀ k, 0 ≤ low d ε j h k ∧ low d ε j h k ≤ 1 := by
  intro k
  rw [low_eq_update]
  by_cases hk : k = pivot j h
  · subst k
    rw [Function.update_self]
    have h := high_bounds hd j h small (pivot j h)
    rw [high_pivot] at h
    exact ⟨mul_nonneg (by linarith) h.1,by nlinarith [mul_nonneg he h.1]⟩
  · rw [Function.update_of_ne hk]
    exact high_bounds hd j h small k

set_option maxHeartbeats 100000 in
/-- At every retained scale the two honest matrix priors give opposite
threshold decisions with error at most twice the per-support error. -/
theorem dyadic_test {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {d ε L shift : ℝ}
    (hd : 0 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1/32) (n j h : ℕ)
    (small : dyadic d j ≤ 1/16) (large : 32*L ≤ n*dyadic d j*ε^2)
    (hs : 4*shift ≤ n*dyadic d j)
    (out : (Fin n → Fin (j+h+1) → Bool) → Ω → ℝ)
    (acc : ∀ x, μ.real {ω | ε*(shift+count n x) < |out x ω-(shift+count n x)|} ≤ Real.exp (-L)) :
    ∃ mid : ℝ,
      (∑ x, density n (high d j h) x * μ.real {ω | out x ω ≤ mid}) ≤ 2*Real.exp (-L) ∧
      (∑ x, density n (low d ε j h) x * μ.real {ω | mid < out x ω}) ≤ 2*Real.exp (-L) := by
  let p := high d j h
  let q := low d ε j h
  have hp := high_bounds hd j h small
  have hq := low_bounds hd he.le he1 j h small
  have up : dyadic d j ≤ bias p := by simpa only [p,high_pivot] using bias_ge_stage p hp (pivot j h)
  have dn : (1-16*ε)*dyadic d j ≤ bias q := by
    simpa only [q,low_eq_update,Function.update_self] using bias_ge_stage q hq (pivot j h)
  have dy : 0 ≤ dyadic d j := by unfold dyadic; positivity
  have half : dyadic d j/2 ≤ bias q := by
    nlinarith [mul_le_mul_of_nonneg_right he1 dy]
  have uu := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg n (α:=ℝ))
  have dd := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg n (α:=ℝ))
  have t := midpoint_test n p q hp hq μ out he he1 (Real.exp_pos (-L)).le
    (by linarith only [hs,uu]) (dyadic_gap hd he.le j h small) acc
  have e (b : ℝ) (hb : n*dyadic d j/2 ≤ n*b) :
      Real.exp (-(n*b)*(ε/4)^2) ≤ Real.exp (-L) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [large,mul_le_mul_of_nonneg_right hb (sq_nonneg ε)]
  have ep := e (bias p) (by linarith [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) dy])
  have eq := e (bias q) (by linarith only [dd])
  let mid := shift + (n*bias p + n*bias q)/2
  let riskP := ∑ x, density n p x * μ.real {ω | out x ω ≤ mid}
  let riskQ := ∑ x, density n q x * μ.real {ω | mid < out x ω}
  let errP := Real.exp (-(n*bias p)*(ε/4)^2)
  let errQ := Real.exp (-(n*bias q)*(ε/4)^2)
  let δ := Real.exp (-L)
  change riskQ ≤ δ + errQ ∧ riskP ≤ δ + errP at t
  refine ⟨mid, ?_⟩
  change riskP ≤ 2*δ ∧ riskQ ≤ 2*δ
  constructor
  · exact t.2.trans ((add_le_add_right ep δ).trans_eq (two_mul δ).symm)
  · exact t.1.trans ((add_le_add_right eq δ).trans_eq (two_mul δ).symm)

end
end ORClockPrior
