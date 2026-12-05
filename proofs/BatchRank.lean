import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace BatchRank
noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

structure Column (V : Type*) where
  vector : V
  mask : Bool
  residual : Bool

private def addColumn (s : Submodule F V) (x : V) := s ⊔ Submodule.span F {x}

private theorem addColumn_mono {s t : Submodule F V} (h : s ≤ t) (x : V) :
    addColumn s x ≤ addColumn t x := sup_le_sup_right h _

private theorem alreadySpanned {s : Submodule F V} {x : V} (hx : x ∈ s) :
    addColumn s x = s := by
  apply sup_eq_left.mpr
  rw [Submodule.span_le]
  simpa using hx

/-- Greedy column basis, recording the selected vectors in chronological order. -/
def ordinary (span : Submodule F V) : List (Column V) → List V
  | [] => []
  | c :: cs => by
    classical
    exact if c.vector ∈ span then ordinary span cs
      else if c.mask || c.residual then c.vector :: ordinary (addColumn span c.vector) cs
      else ordinary span cs

/-- Inspect residual bits only on columns outside the earlier public-mask span. -/
def masked (publicSpan fullSpan : Submodule F V) : List (Column V) → List V
  | [] => []
  | c :: cs => by
    classical
    exact if c.vector ∈ publicSpan then masked publicSpan fullSpan cs
      else
        let pub' := if c.mask then addColumn publicSpan c.vector else publicSpan
        if c.vector ∈ fullSpan then masked pub' fullSpan cs
        else if c.mask || c.residual then c.vector :: masked pub' (addColumn fullSpan c.vector) cs
        else masked pub' fullSpan cs

theorem masked_basis_eq (cs : List (Column V)) (s t : Submodule F V) (h : s ≤ t) :
    masked s t cs = ordinary t cs := by
  classical
  induction cs generalizing s t with
  | nil => rfl
  | cons c cs ih =>
    by_cases hs : c.vector ∈ s
    · simp [masked, ordinary, hs, h hs, ih s t h]
    · by_cases ht : c.vector ∈ t
      · cases hb : c.mask
        · simp [masked, ordinary, hs, ht, hb, ih s t h]
        · have hz : addColumn s c.vector ≤ t := (addColumn_mono h c.vector).trans (alreadySpanned ht).le
          simp [masked, ordinary, hs, ht, hb, ih _ _ hz]
      · cases hb : c.mask
        · cases hr : c.residual
          · simp [masked, ordinary, hs, ht, hb, hr, ih s t h]
          · have hz : s ≤ addColumn t c.vector := h.trans le_sup_left
            simp [masked, ordinary, hs, ht, hb, hr, ih _ _ hz]
        · simp [masked, ordinary, hs, ht, hb, ih _ _ (addColumn_mono h c.vector)]

/-- Independently select each upcoming column with probability 1/8.
The recursion stores the expectation multiplied by 8^length. The first
component counts inspected columns; the second counts actual rank increments. -/
def charges (s : Submodule F V) : List V → Nat × Nat
  | [] => (0,0)
  | x :: xs => by
    classical
    let a := charges s xs
    exact if x ∈ s then (8*a.1, 8*a.2)
      else
        let b := charges (addColumn s x) xs
        (8^(xs.length+1) + 7*a.1 + b.1, 8^xs.length + 7*a.2 + b.2)

theorem expected_exposures_eq_eight_increments (s : Submodule F V) (xs : List V) :
    (charges s xs).1 = 8 * (charges s xs).2 := by
  classical
  induction xs generalizing s with
  | nil => simp [charges]
  | cons x xs ih =>
    by_cases hx : x ∈ s
    · simp [charges, hx, ih s]
    · simp [charges, hx, ih s, ih (addColumn s x), pow_succ]
      omega

private def room [FiniteDimensional F V] (s : Submodule F V) :=
  Module.finrank F V - Module.finrank F s

theorem increments_le_dimension [FiniteDimensional F V] (s : Submodule F V) (xs : List V) :
    (charges s xs).2 ≤ 8^xs.length * room s := by
  classical
  induction xs generalizing s with
  | nil => simp [charges]
  | cons x xs ih =>
    by_cases hx : x ∈ s
    · simp [charges, hx, pow_succ]
      nlinarith [ih s]
    · have hmem : x ∈ addColumn s x := (show Submodule.span F {x} ≤ addColumn s x from le_sup_right)
          (Submodule.subset_span (by simp))
      have grow : s < addColumn s x := lt_of_le_not_ge le_sup_left (fun rev => hx (rev hmem))
      have dimension := Submodule.finrank_lt_finrank_of_lt grow
      have total := (addColumn s x).finrank_le
      have smaller : room (addColumn s x)+1 ≤ room s := by unfold room; omega
      have scale := Nat.mul_le_mul_left (8^xs.length) smaller
      rw [Nat.mul_add, Nat.mul_one] at scale
      simp only [charges, hx, ↓reduceIte, List.length_cons, pow_succ]
      nlinarith [ih s, ih (addColumn s x)]

theorem expected_exposures_le_eight_dimension [FiniteDimensional F V]
    (s : Submodule F V) (xs : List V) :
    (charges s xs).1 ≤ 8 * (8^xs.length * (Module.finrank F V - Module.finrank F s)) := by
  rw [expected_exposures_eq_eight_increments]
  exact Nat.mul_le_mul_left _ (increments_le_dimension s xs)

#print axioms masked_basis_eq
#print axioms expected_exposures_le_eight_dimension
end
end BatchRank
