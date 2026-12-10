import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! Deterministic two-batch policies after fixing their private randomness.
A table gives the reply to a potential query at a given position and round.
All comparisons in the cap reduction are pathwise, so no independence,
finite seed support, or hard bound on the original widths is required. -/

namespace TwoBatchPolicy

structure Policy (Q R Z : Type*) where
  first : List Q
  second : List R → List Q
  estimate : List R → List R → Z

variable {Q R Z : Type*}

def answers (reply : ℕ → Q → R) (qs : List Q) : List R :=
  qs.zipIdx.map fun qi => reply qi.2 qi.1

def cost (p : Policy Q R Z) (firstReply : ℕ → Q → R) : ℕ :=
  p.first.length + (p.second (answers firstReply p.first)).length

def output (p : Policy Q R Z) (firstReply secondReply : ℕ → Q → R) : Z :=
  let h := answers firstReply p.first
  p.estimate h (answers secondReply (p.second h))

/-- If either proposed batch is too large, ask an exact census in that round.
The test for clipping the second round uses only first-round information. -/
def cap (p : Policy Q R Z) (queries : List Q) (decode : List R → Z) : Policy Q R Z where
  first := if queries.length < p.first.length then queries else p.first
  second h := if queries.length < p.first.length then []
    else if queries.length < (p.second h).length then queries else p.second h
  estimate h k := if queries.length < p.first.length then decode h
    else if queries.length < (p.second h).length then decode k else p.estimate h k

theorem cap_widths (p : Policy Q R Z) (qs : List Q) (decode : List R → Z) :
    (cap p qs decode).first.length ≤ qs.length ∧
    ∀ h, ((cap p qs decode).second h).length ≤ qs.length := by
  constructor
  · simp only [cap]; split <;> omega
  · intro h
    simp only [cap]
    split
    · simp
    · split <;> omega

theorem cap_cost_le (p : Policy Q R Z) (qs : List Q) (decode : List R → Z)
    (a : ℕ → Q → R) : cost (cap p qs decode) a ≤ cost p a := by
  by_cases h : qs.length < p.first.length
  · simp [cap, cost, h]; omega
  · simp only [cap, cost, if_neg h]
    split <;> omega

theorem cap_output (p : Policy Q R Z) (qs : List Q) (decode : List R → Z)
    (a b : ℕ → Q → R) (target : Z) (ha : decode (answers a qs) = target)
    (hb : decode (answers b qs) = target) :
    output (cap p qs decode) a b = target ∨ output (cap p qs decode) a b = output p a b := by
  by_cases h : qs.length < p.first.length
  · left; simp [cap, output, h, ha]
  · by_cases k : qs.length < (p.second (answers a p.first)).length
    · left; simp [cap, output, h, k, hb]
    · right; simp [cap, output, h, k]

/-- Census of the singleton queries, in the public label order. -/
def singletons (n : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).map fun i => {i}

@[simp] theorem singletons_length (n : ℕ) : (singletons n).length = n := by
  simp [singletons]

def countHits (hit : R → Bool) (rs : List R) : ℝ := rs.countP hit

/-- Only supported singleton replies matter. An OR returns its bit. An exact
conditional response is a hit if it reports a sample rather than failure. -/
theorem singleton_count {n : ℕ} (support : Finset (Fin n)) (hit : R → Bool)
    (a : ℕ → Finset (Fin n) → R)
    (ha : ∀ j i, hit (a j {i}) = decide (i ∈ support)) :
    countHits hit (answers a (singletons n)) = support.card := by
  classical
  have aux (l : List (Fin n)) (j : ℕ) :
      (((l.map (fun i => ({i} : Finset (Fin n)))).zipIdx j).map
        (fun qi => a qi.2 qi.1)).countP hit = l.countP (fun i => decide (i ∈ support)) := by
    induction l generalizing j with
    | nil => simp
    | cons i l ih => simp [List.zipIdx_cons, List.countP_cons, ha, ih]
  unfold countHits answers singletons
  rw [aux]
  congr 1
  rw [List.countP_eq_length_filter]
  have nodup := (List.nodup_finRange n).filter (fun i => decide (i ∈ support))
  rw [← List.toFinset_card_of_nodup nodup]
  congr 1
  ext i
  simp

end TwoBatchPolicy
