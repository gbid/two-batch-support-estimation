import Std

namespace ChainCapacity

/-- The input is an index on a fixed increasing chain of marked sets. -/
structure Test where
  run : Nat → Bool
  upward : ∀ {i j}, i ≤ j → run i = true → run j = true

def answers (tests : List Test) (i : Nat) := tests.map (fun t => t.run i)

def weight (tests : List Test) (i : Nat) := (answers tests i).count true

theorem weight_mono (tests : List Test) {i j : Nat} (h : i ≤ j) :
    weight tests i ≤ weight tests j := by
  induction tests with
  | nil => simp [weight, answers]
  | cons t ts ih =>
    have ht := t.upward h
    cases hi : t.run i <;> cases hj : t.run j <;>
      simp_all [weight, answers] <;> omega

private theorem equal_answers_of_ordered {i j : Nat} (h : i ≤ j) (ts : List Test)
    (he : weight ts i = weight ts j) : answers ts i = answers ts j := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hm := weight_mono ts h
    have ht := t.upward h
    cases hi : t.run i <;> cases hj : t.run j <;>
      simp_all [weight, answers] <;> omega

theorem equal_answers_of_equal_weight (ts : List Test) {i j : Nat}
    (h : weight ts i = weight ts j) : answers ts i = answers ts j := by
  rcases Nat.le_total i j with hij | hji
  · exact equal_answers_of_ordered hij ts h
  · exact (equal_answers_of_ordered hji ts h.symm).symm

/-- A deterministic batched protocol can branch on its entire answer vector. -/
inductive Protocol : List Nat → Type where
  | done (output : Nat) : Protocol []
  | ask {q : Nat} {rest : List Nat} (tests : List Test) (within : tests.length ≤ q)
      (next : List Bool → Protocol rest) : Protocol (q :: rest)

def run {widths : List Nat} (p : Protocol widths) (i : Nat) : Nat :=
  match p with
  | .done z => z
  | .ask ts _ next => run (next (answers ts i)) i

def capacity : List Nat → Nat
  | [] => 1
  | q :: rest => (q + 1) * capacity rest

noncomputable def representative (ts : List Test) (k : Nat) : List Bool := by
  classical
  exact if h : ∃ i, weight ts i = k then answers ts (Classical.choose h) else []

theorem representative_weight (ts : List Test) (i : Nat) :
    representative ts (weight ts i) = answers ts i := by
  classical
  have h : ∃ j, weight ts j = weight ts i := ⟨i, rfl⟩
  simp only [representative, dite_eq_left h]
  exact equal_answers_of_equal_weight ts (Classical.choose_spec h)

private theorem flatMap_bound (l : List Nat) (f : Nat → List Nat) (k : Nat)
    (hf : ∀ i, (f i).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (hf x) ih

/-- Every output of the protocol on this chain belongs to a list of size at
most the product of one plus the batch widths, irrespective of branch choices. -/
theorem output_cover {widths : List Nat} (p : Protocol widths) :
    ∃ cover : List Nat, cover.length ≤ capacity widths ∧ ∀ i, run p i ∈ cover := by
  classical
  induction p with
  | done z => exact ⟨[z], by simp [capacity], by simp [run]⟩
  | @ask q rest ts hlen next ih =>
    let covers := fun k => Classical.choose (ih (representative ts k))
    have spec := fun k => Classical.choose_spec (ih (representative ts k))
    refine ⟨(List.range (q+1)).flatMap covers, ?_, ?_⟩
    · simpa [capacity] using flatMap_bound (List.range (q+1)) covers (capacity rest)
        (fun k => (spec k).1)
    · intro i
      apply List.mem_flatMap.mpr
      refine ⟨weight ts i, List.mem_range.mpr ?_, ?_⟩
      · have hb := List.count_le_length (a := true) (l := answers ts i)
        simp [answers] at hb
        change (answers ts i).count true < q+1
        simpa [answers] using Nat.lt_succ_of_le (Nat.le_trans hb hlen)
      · have hi := (spec (weight ts i)).2 i
        change run (next (answers ts i)) i ∈ covers (weight ts i)
        change run (next (representative ts (weight ts i))) i ∈ covers (weight ts i) at hi
        rw [representative_weight] at hi
        exact hi

end ChainCapacity
