import Mathlib.Tactic

namespace MasterTree

/-- An empty sequence of widths describes a depth-zero leaf. -/
def capacity : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, t => ((List.range (t+1)).map (fun b => (3*b+1)*capacity r (t-b))).foldr max 1

private theorem le_fold_max {a : Nat} {xs : List Nat} (h : a ∈ xs) :
    a ≤ xs.foldr max 1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact le_max_left _ _
    · exact (ih hi).trans (le_max_right _ _)

theorem one_step {r t b : Nat} (hb : b ≤ t) :
    (3*b+1)*capacity r (t-b) ≤ capacity (r+1) t := by
  rw [capacity]
  apply le_fold_max
  exact List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega),rfl⟩

/-- Abstract existence of a tree with total sum of widths S. It can branch
less often than the maximum and pick different widths in every child. -/
inductive Realizable : Nat → Nat → Nat → Prop
  | stop (r t) : Realizable r t 0
  | node {r t b : Nat} (children : List Nat) (budget : b ≤ t)
      (branching : children.length ≤ 3*b+1)
      (subtrees : ∀ s ∈ children, Realizable r (t-b) s) :
      Realizable (r+1) t (b+children.sum)

private theorem child_sum (a : Nat) (xs : List Nat) (h : ∀ x ∈ xs, 3*x+1 ≤ a) :
    3*xs.sum + xs.length ≤ xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

private theorem cap_positive (r t : Nat) : 1 ≤ capacity r t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simpa using (ih t).trans (by simpa using one_step (r:=r) (t:=t) (b:=0) (by omega))

theorem total_le_capacity {r t S : Nat} (tree : Realizable r t S) :
    3*S+1 ≤ capacity r t := by
  induction tree with
  | stop r t => simpa using cap_positive r t
  | @node r t b children budget branching subtrees ih =>
    have hs := child_sum (capacity r (t-b)) children ih
    have hpos := cap_positive r (t-b)
    have hm := Nat.mul_le_mul_right (capacity r (t-b)-1) branching
    have hrewrite (k : Nat) : k * capacity r (t-b) = k*(capacity r (t-b)-1)+k := by
      conv_lhs => rw [show capacity r (t-b) = (capacity r (t-b)-1)+1 by omega]
      ring
    rw [hrewrite] at hs
    apply le_trans _ (one_step budget)
    rw [hrewrite]
    omega

#print axioms total_le_capacity
end MasterTree
