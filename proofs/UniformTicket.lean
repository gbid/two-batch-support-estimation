import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace UniformTicket

variable {α : Type} [Fintype α] [DecidableEq α]

def first (basis : List α) (eligible : α → Bool) (π : Equiv.Perm α) : Option α :=
  (basis.map π).find? eligible

omit [Fintype α] in
private theorem keep_swap (s : α → Bool) {a b : α} (ha : s a = true) (hb : s b = true) :
    ∀ x, s (Equiv.swap a b x) = s x := by
  intro x
  by_cases hx : x = a
  · subst x; simp [ha,hb]
  by_cases hy : x = b
  · subst x; simp [ha,hb]
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

omit [Fintype α] in
theorem first_relabel (basis : List α) (s : α → Bool) (π : Equiv.Perm α) {a b : α}
    (ha : s a = true) (hb : s b = true) :
    first basis s (π.trans (Equiv.swap a b)) = (first basis s π).map (Equiv.swap a b) := by
  unfold first
  have hh : basis.map (π.trans (Equiv.swap a b)) = (basis.map π).map (Equiv.swap a b) := by
    rw [List.map_map]; rfl
  rw [hh,List.find?_map]
  have he : s ∘ Equiv.swap a b = s := funext (keep_swap s ha hb)
  rw [he]

omit [Fintype α] [DecidableEq α] in
theorem first_isSome (basis : List α) (all : ∀ a, a ∈ basis) (s : α → Bool) (π : Equiv.Perm α)
    (nonempty : ∃ a, s a = true) : (first basis s π).isSome := by
  obtain ⟨a,ha⟩ := nonempty
  exact List.find?_isSome.mpr ⟨a,List.mem_map.mpr ⟨π.symm a,all _,π.apply_symm_apply a⟩,ha⟩

private def swapOrders (basis : List α) (s : α → Bool) {a b : α} (ha : s a = true) (hb : s b = true) :
    {π : Equiv.Perm α // first basis s π = some a} ≃ {π : Equiv.Perm α // first basis s π = some b} where
  toFun π := ⟨π.1.trans (Equiv.swap a b), by simp [first_relabel basis s π.1 ha hb,π.2]⟩
  invFun π := ⟨π.1.trans (Equiv.swap a b), by simp [first_relabel basis s π.1 ha hb,π.2]⟩
  left_inv π := by apply Subtype.ext; ext x; simp
  right_inv π := by apply Subtype.ext; ext x; simp

/-- All eligible tickets have identical probability under a uniformly random
permutation. The equality is between exact counts of permutation preimages. -/
theorem equal_ticket_count (basis : List α) (s : α → Bool) {a b : α} (ha : s a = true) (hb : s b = true) :
    Fintype.card {π : Equiv.Perm α // first basis s π = some a} =
    Fintype.card {π : Equiv.Perm α // first basis s π = some b} :=
  Fintype.card_congr (swapOrders basis s ha hb)

/-- When all tickets are present, there is no missing mass. Thus the exact
permutation count for a given eligible ticket times the number of eligible
tickets equals the number of all permutations. -/
theorem ticket_count_times_eligible (basis : List α) (all : ∀ a, a ∈ basis) (s : α → Bool)
    {a : α} (ha : s a = true) :
    Fintype.card {π : Equiv.Perm α // first basis s π = some a} * Fintype.card {v : α // s v} =
    Fintype.card (Equiv.Perm α) := by
  classical
  let select (π : Equiv.Perm α) : {v : α // s v} := ⟨(first basis s π).get (first_isSome basis all s π ⟨a,ha⟩),
    List.find?_some (Option.some_get _).symm⟩
  have hsel (π : Equiv.Perm α) : first basis s π = some (select π).1 := (Option.some_get _).symm
  have he (v : {v : α // s v}) : {π : Equiv.Perm α // select π = v} ≃ {π : Equiv.Perm α // first basis s π = some v.1} :=
    Equiv.subtypeEquivRight (fun π => by rw [hsel]; simp only [Option.some.injEq]; exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩)
  have hf (v : {v : α // s v}) : Fintype.card {π : Equiv.Perm α // select π = v} =
      Fintype.card {π : Equiv.Perm α // first basis s π = some a} :=
    (Fintype.card_congr (he v)).trans (equal_ticket_count basis s v.2 ha)
  have ht := Fintype.card_congr (Equiv.sigmaFiberEquiv select)
  simpa [Fintype.card_sigma,hf,Nat.mul_comm] using ht

end UniformTicket
