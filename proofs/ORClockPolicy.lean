import ORClockTest
import TwoBatchPolicy

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots TwoBatchPolicy Finset
variable {n : ℕ}

abbrev Pool (n : ℕ) := Finset (Fin n)
abbrev Tick (n : ℕ) := ℕ × Fin n

def column (qs : List (Pool n)) (i : Fin n) : Finset (Fin qs.length) :=
  univ.filter (fun j => i ∈ qs.get j)

@[reducible] def design (qs : List (Pool n)) : List (Tick n) → Slots (Fin qs.length)
  | [] => .nil
  | (_,i)::rest => .step (column qs i) (design qs rest)

def times (qs : List (Pool n)) : (l : List (Tick n)) → (design qs l).Stages
  | [] => PUnit.unit
  | (k,_)::rest => (k,times qs rest)

def columns (qs qs' : List (Pool n)) : (l : List (Tick n)) →
    (design qs l).Columns (Fin qs'.length)
  | [] => PUnit.unit
  | (_,i)::rest => (column qs' i, columns qs qs' rest)

def support (qs : List (Pool n)) : (l : List (Tick n)) → (design qs l).Bits → Pool n
  | [], _ => ∅
  | (_,i)::rest, (b,x) => (if b then {i} else ∅) ∪ support qs rest x

def reply (s : Pool n) (_ : ℕ) (q : Pool n) : Bool := decide ((q ∩ s).Nonempty)

private theorem members (qs qs' : List (Pool n)) (l : List (Tick n))
    (x : (design qs l).Bits) (j : Fin qs'.length) :
    j ∈ secondHits _ (columns qs qs' l) x ↔ ((qs'.get j) ∩ support qs l x).Nonempty := by
  induction l with
  | nil => simp [secondHits,columns,support,design]
  | cons event rest ih =>
    obtain ⟨k,i⟩ := event
    obtain ⟨b,x⟩ := x
    cases b
    · simpa [secondHits,columns,support] using ih x
    · simp only [design,columns,secondHits,support,↓reduceIte,column,mem_filter,mem_union,mem_univ,
        true_and,ih]
      constructor
      · rintro (hi|⟨a,ha⟩)
        · exact ⟨i,mem_inter.mpr ⟨hi,mem_union_left _ (mem_singleton_self _)⟩⟩
        · exact ⟨a,mem_inter.mpr ⟨(mem_inter.mp ha).1,mem_union_right _ (mem_inter.mp ha).2⟩⟩
      · rintro ⟨a,ha⟩
        obtain ⟨h1,h2⟩ := mem_inter.mp ha
        rcases mem_union.mp h2 with h|h
        · rw [mem_singleton.mp h] at h1
          exact Or.inl h1
        · exact Or.inr ⟨a,mem_inter.mpr ⟨h1,h⟩⟩

private theorem selfColumns (qs : List (Pool n)) (l : List (Tick n))
    (x : (design qs l).Bits) :
    secondHits _ (columns qs qs l) x = hitPools _ x := by
  induction l with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨k,i⟩ := event
    obtain ⟨b,x⟩ := x
    simp [design,columns,secondHits,hitPools,ih]

def word (qs : List (Pool n)) (positive : Finset (Fin qs.length)) :=
  List.ofFn (fun j : Fin qs.length => decide (j ∈ positive))

private theorem listAnswers (s : Pool n) (qs : List (Pool n)) :
    answers (reply s) qs = qs.map (reply s 0) := by
  have aux (l : List (Pool n)) (i : ℕ) :
      (l.zipIdx i).map (fun qi => reply s qi.2 qi.1) = l.map (reply s 0) := by
    induction l generalizing i with
    | nil => simp
    | cons h t ih => simp only [List.zipIdx_cons,List.map_cons,ih]; rfl
  exact aux qs 0

theorem word_second (qs qs' : List (Pool n)) (l : List (Tick n)) (x : (design qs l).Bits) :
    word qs' (secondHits _ (columns qs qs' l) x) =
      answers (reply (support qs l x)) qs' := by
  rw [listAnswers]
  apply List.ext_getElem
  · simp [word]
  · intro j h1 h2
    have hj : j < qs'.length := by simpa using h2
    simp [word,reply,members qs qs' l x ⟨j,hj⟩,List.get_eq_getElem]

def firstWord (qs : List (Pool n)) (l : List (Tick n)) (h : (design qs l).History) :=
  word qs (univ \ decodeFirst _ univ h)

theorem firstWord_trace (qs : List (Pool n)) (l : List (Tick n)) (x : (design qs l).Bits) :
    firstWord qs l (trace _ univ x) = answers (reply (support qs l x)) qs := by
  rw [←word_second qs qs l x,selfColumns,firstWord,decodeFirst_trace,unanswered_eq]
  congr 1
  ext i
  simp

/-- At fixed first history the second batch, including its length, is exactly
the one submitted by the given policy under ordinary OR semantics. -/
theorem policy_second {Z : Type*} (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (x : (design p.first l).Bits) :
    p.second (firstWord p.first l (trace _ univ x)) =
      p.second (answers (reply (support p.first l x)) p.first) := by rw [firstWord_trace]

theorem policy_width {Z : Type*} (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (x : (design p.first l).Bits) :
    p.first.length + (p.second (firstWord p.first l (trace _ univ x))).length =
      cost p (reply (support p.first l x)) := by rw [policy_second]; rfl

/-- Concrete conditional decision function, fixed once the first history
is fixed. The free-slot input and the forced winners are its only oracle data. -/
def decode {Z : Type*} (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History)
    (hits : Finset (Fin (p.second (firstWord p.first l h)).length)) : Z :=
  let w := firstWord p.first l h
  p.estimate w (word (p.second w) hits)

theorem policy_output {Z : Type*} (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (x : (design p.first l).Bits) :
    let h := trace _ univ x
    let cs := columns p.first (p.second (firstWord p.first l h)) l
    decode p l h (secondHits _ cs x) =
      output p (reply (support p.first l x)) (reply (support p.first l x)) := by
  dsimp only [decode,output]
  rw [word_second,firstWord_trace]

end ORClockPolicy
