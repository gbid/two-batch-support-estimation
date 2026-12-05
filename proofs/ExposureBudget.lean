import Std

namespace ExposureBudget

/-- Fix the independent random tape. Each internal node is a fresh independent
bit reveal and carries the next prediction chosen before seeing that bit. -/
inductive Tree where
  | leaf (queryCost : Nat)
  | read (prediction : Bool) (zero one : Tree)

def avg (p x y : Rat) : Rat := (1-p)*x + p*y

def reads (p : Rat) : Tree → Rat
  | .leaf _ => 0
  | .read _ z o => 1 + avg p (reads p z) (reads p o)

def hits (p : Rat) : Tree → Rat
  | .leaf _ => 0
  | .read b z o => (if b then p else 1-p) + avg p (hits p z) (hits p o)

def cost (p : Rat) : Tree → Rat
  | .leaf q => q
  | .read _ z o => avg p (cost p z) (cost p o)

/-- Along every root-leaf path, the total hits can be paid by the actual
number of oracle queries on that leaf, including its initial match count. -/
def WithinCost : Tree → Nat → Prop
  | .leaf q, k => k ≤ q
  | .read b z o, k => WithinCost z (k + (if b then 0 else 1)) ∧
      WithinCost o (k + (if b then 1 else 0))

private theorem avg_mono {p x y a b : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hx : x ≤ a) (hy : y ≤ b) : avg p x y ≤ avg p a b := by
  have h := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-p by grind)
  have h' := Rat.mul_le_mul_of_nonneg_left hy h0
  unfold avg
  grind

theorem charge_per_read (t : Tree) {p c : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hc0 : c ≤ 1-p) (hc1 : c ≤ p) : c * reads p t ≤ hits p t := by
  induction t with
  | leaf => simp [reads, hits]
  | read b z o iz io =>
    have h := avg_mono h0 h1 iz io
    cases b <;> simp only [reads, hits, Bool.false_eq_true, ↓reduceIte] <;>
      unfold avg at * <;> grind

theorem matches_le_cost (t : Tree) {p : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {k : Nat} (hpaid : WithinCost t k) : (k : Rat) + hits p t ≤ cost p t := by
  induction t generalizing k with
  | leaf q =>
    simp [WithinCost] at hpaid
    simpa [hits, cost, Rat.add_zero] using (show (k : Rat) ≤ (q : Rat) by exact_mod_cast hpaid)
  | read b z o iz io =>
    rcases hpaid with ⟨hz, ho⟩
    have h := avg_mono h0 h1 (iz hz) (io ho)
    cases b <;> simp [hits, cost, avg] at * <;> grind

theorem read_budget (t : Tree) {p c : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hc0 : c ≤ 1-p) (hc1 : c ≤ p) (hpaid : WithinCost t 0) :
    c * reads p t ≤ cost p t := by
  have h := matches_le_cost t h0 h1 hpaid
  exact Rat.le_trans (charge_per_read t h0 h1 hc0 hc1) (by simpa [Rat.zero_add] using h)

/-- Additive transcript score under the product prior. A one and a zero
may receive arbitrary rational scores. This is the algebraic stopped-sum
identity; the probabilistic argument takes logarithms as the two scores. -/
def expectedScore (p a b : Rat) : Tree → Rat
  | .leaf _ => 0
  | .read _ z o => avg p (a + expectedScore p a b z) (b + expectedScore p a b o)

theorem expectedScore_eq (t : Tree) (p a b : Rat) :
    expectedScore p a b t = avg p a b * reads p t := by
  induction t with
  | leaf => simp [expectedScore, reads]
  | read next z o iz io => simp only [expectedScore, reads, iz, io]; unfold avg; grind

end ExposureBudget
