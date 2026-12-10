import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Cardinality tests for the honest finite clock priors. For each label, a
stage may independently mark it. The input to the oracle is the union of
the marks. All estimates below refer to that union. -/
namespace ORClockPrior

open Finset
noncomputable section
open scoped Classical

variable {K : Type*} [Fintype K] [DecidableEq K]

def weight (p : K → ℝ) (x : K → Bool) : ℝ := ∏ k, if x k then p k else 1 - p k

theorem weight_sum (p : K → ℝ) : ∑ x, weight p x = 1 := by
  classical
  unfold weight
  rw [← Fintype.prod_sum (fun k (b : Bool) => if b then p k else 1 - p k)]
  simp

def active (x : K → Bool) : Bool := decide (x ≠ fun _ => false)

def bias (p : K → ℝ) := 1 - ∏ k, (1 - p k)

theorem one_label (p : K → ℝ) (f : Bool → ℝ) :
    ∑ x, weight p x * f (active x) = (1-bias p)*f false + bias p*f true := by
  classical
  let z : K → Bool := fun _ => false
  have point (x : K → Bool) : weight p x * f (active x) =
      weight p x * f true + if x = z then weight p z * (f false-f true) else 0 := by
    by_cases h : x = z
    · subst x; simp [active,z]; ring
    · simp [active,show x ≠ (fun _ => false) from h,h]
  simp_rw [point]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum]
  simp [bias,weight,z]
  ring

def density (n : ℕ) (p : K → ℝ) (x : Fin n → K → Bool) := ∏ i, weight p (x i)

def count (n : ℕ) (x : Fin n → K → Bool) : ℝ := ∑ i, if active (x i) then 1 else 0

theorem moment (n : ℕ) (p : K → ℝ) (t : ℝ) :
    ∑ x, density n p x * Real.exp (t * count n x) =
      (1 + bias p * (Real.exp t - 1))^n := by
  classical
  let f (b : Bool) : ℝ := Real.exp (t * (if b then 1 else 0))
  have point (x : Fin n → K → Bool) : density n p x * Real.exp (t * count n x) =
      ∏ i, weight p (x i) * f (active (x i)) := by
    simp only [density,count,Finset.mul_sum,Real.exp_sum,f,Finset.prod_mul_distrib]
  simp_rw [point]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (y : K → Bool) => weight p y * f (active y))]
  simp_rw [one_label p f]
  simp [f]
  ring

theorem density_nonneg (n : ℕ) (p : K → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x) :
    0 ≤ density n p x := by
  apply prod_nonneg
  intro i _
  apply prod_nonneg
  intro j _
  split <;> linarith [(hp j).1, (hp j).2]

theorem bias_bounds (p : K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    0 ≤ bias p ∧ bias p ≤ 1 := by
  constructor
  · apply sub_nonneg.mpr
    exact prod_le_one₀ (fun i _ => sub_nonneg.mpr (hp i).2) (fun i _ => by linarith [(hp i).1])
  · unfold bias
    linarith [prod_nonneg (s := (univ : Finset K)) (f := fun i => 1-p i)
      (fun i _ => sub_nonneg.mpr (hp i).2)]

/-- Both signs of the multiplicative Chernoff estimate. Squaring the bias in
the exponent would lose the sparse scales needed in the overlap proof. -/
theorem signed_tail (n : ℕ) (p : K → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∑ x, density n p x * (if 2 * t^2 * (n*bias p) ≤ t*(count n x - n*bias p)
      then (1:ℝ) else 0) ≤ Real.exp (-(n*bias p)*t^2) := by
  classical
  let μ : ℝ := n*bias p
  let c := t*μ + 2*t^2*μ
  have hb := bias_bounds p hp
  have point (x : Fin n → K → Bool) :
      (if 2*t^2*μ ≤ t*(count n x-μ) then (1:ℝ) else 0) ≤
        Real.exp (-c)*Real.exp (t*count n x) := by
    rw [←Real.exp_add]
    split
    · apply Real.one_le_exp_iff.mpr; dsimp [c]; linarith
    · exact (Real.exp_pos _).le
  have h := Finset.sum_le_sum (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (point x) (density_nonneg n p hp x))
  simp_rw [show ∀ x : Fin n → K → Bool, density n p x * (Real.exp (-c)*Real.exp (t*count n x)) =
    Real.exp (-c)*(density n p x *Real.exp (t*count n x)) by intro x; ring] at h
  rw [←Finset.mul_sum, moment] at h
  have expbd := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)
  have base : 1 + bias p*(Real.exp t-1) ≤ Real.exp (bias p*(t+t^2)) := by
    linarith [mul_le_mul_of_nonneg_left expbd hb.1, Real.add_one_le_exp (bias p*(t+t^2))]
  have pos : 0 ≤ 1 + bias p*(Real.exp t-1) := by
    nlinarith [mul_nonneg hb.1 (Real.exp_pos t).le,hb.2]
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos base n) (Real.exp_pos _).le).trans ?_)
  rw [←Real.exp_nat_mul,←Real.exp_add]
  apply le_of_eq
  congr 1
  dsimp [c,μ]; ring

omit [Fintype K] in
private theorem union_bound (s : Finset K) (p : K → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∏ i ∈ s, (1-p i) ≤ ∑ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h := prod_le_one₀ (s:=s) (f:=fun i => 1-p i)
      (fun i _ => sub_nonneg.mpr (hp i).2) (fun i _ => by linarith [(hp i).1])
    nlinarith [mul_le_mul_of_nonneg_left h (hp i).1]

/-- Lowering a single stage changes the marking probability precisely when
all other stages miss. -/
theorem one_stage_gap (p : K → ℝ) (i : K) (θ : ℝ) :
    bias p - bias (Function.update p i ((1-θ)*p i)) =
    θ*p i * ∏ j ∈ univ.erase i, (1-p j) := by
  classical
  unfold bias
  rw [←mul_prod_erase _ (fun j => 1-p j) (mem_univ i),
    ←mul_prod_erase _ (fun j => 1-Function.update p i ((1-θ)*p i) j) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (1-Function.update p i ((1-θ)*p i) j)) =
      ∏ j ∈ univ.erase i, (1-p j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,Function.update_self]
  ring

theorem isolated_stage (p : K → ℝ) (i : K) {ε : ℝ} (he : 0 ≤ ε)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (sparse : ∑ k, p k ≤ 1/4) (scale : ∑ k, p k ≤ 3*p i) :
    4*ε*bias p ≤ bias p - bias (Function.update p i ((1-16*ε)*p i)) := by
  classical
  have b := union_bound univ p hp
  change bias p ≤ _ at b
  have h := union_bound (univ.erase i) p hp
  have hh : ∑ j ∈ univ.erase i, p j ≤ ∑ j, p j :=
    sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun j _ _ => (hp j).1)
  have surv : 3/4 ≤ ∏ j ∈ univ.erase i, (1-p j) := by linarith
  rw [one_stage_gap]
  nlinarith [mul_le_mul_of_nonneg_left (b.trans scale) he,
    mul_le_mul_of_nonneg_left surv (mul_nonneg he (hp i).1)]

/-- The probability of a wrong threshold decision, even if the estimator may
return a wrong answer with probability δ on each fixed support. The lower
tail chooses a negative exponential tilt. -/
theorem threshold_risk (n : ℕ) (p : K → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    {t δ : ℝ} (ht : |t| ≤ 1) (risk : (Fin n → K → Bool) → ℝ)
    (bounded : ∀ x, risk x ≤ 1) (hδ : 0 ≤ δ)
    (separated : ∀ x, t*(count n x - n*bias p) < 2*t^2*(n*bias p) → risk x ≤ δ) :
    ∑ x, density n p x * risk x ≤ δ + Real.exp (-(n*bias p)*t^2) := by
  classical
  have h (x : Fin n → K → Bool) : risk x ≤ δ +
      if 2*t^2*(n*bias p) ≤ t*(count n x - n*bias p) then (1:ℝ) else 0 := by
    split_ifs with h
    · linarith [bounded x]
    · simpa using separated x (lt_of_not_ge h)
  have hn : ∑ x, density n p x = 1 := by simpa using moment n p 0
  have b := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (h x) (density_nonneg n p hp x))
  simp only [mul_add,sum_add_distrib,←sum_mul,hn,one_mul] at b
  exact b.trans (add_le_add_right (signed_tail n p hp ht) _)

end
end ORClockPrior
