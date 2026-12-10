import FirstActive
import TestingLower

namespace FirstActivePrecision
open FirstActive ConditionalCompile ConditionalMass PivotReplay
noncomputable section

/-- Ordered flexible tickets implement exactly a first-active query under
the fixed-input ticket semantics of the finite testing lower bound. -/
def ordered {m : ℕ} (s : Pool m) : List (Fin m) :=
  if h : s.Nonempty then let i := s.min' h; i::ordered (s.erase i) else []
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (s.min'_mem h)

def orderTickets {m : ℕ} (s : Pool m) : List TestingLower.Ticket := (ordered s).map (fun i => (i.val,true))

/-- Every ticket in a generated pool belongs to the declared universe. -/
theorem bounded {m : ℕ} (s : Pool m) : ∀ z∈orderTickets s,z.1 < m := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact i.isLt

def restrict {m : ℕ} (x : TestingLower.Bits) (i : Fin m) : Bool := x i.val

def readIndex {m : ℕ} (r : TestingLower.Reply) : Option (Fin m) :=
  match r with
  | none => none
  | some ((i,_),_) => if h : i < m then some ⟨i,h⟩ else none

/-- The ordered ticket scan returns the first active coordinate. -/
theorem tickets_eq {m : ℕ} (x : TestingLower.Bits) (s : Pool m) :
    readIndex (TestingLower.directTickets x Prod.snd (orderTickets s)) = oracle (restrict x) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let i := s.min' h
      have hi : i∈s := s.min'_mem h
      have ord : orderTickets s=(i.val,true)::orderTickets (s.erase i) := by
        unfold orderTickets; rw [ordered]; simp [h,i]
      rw [ord,TestingLower.directTickets]
      cases hx : x i.val with
      | true =>
        have hit : i∈available (restrict x) s := Finset.mem_filter.mpr ⟨hi,hx⟩
        obtain ⟨j,hj⟩ := Finset.min_of_mem hit
        have hjmem := Finset.mem_filter.mp (show j∈available (restrict x) s from Finset.mem_of_min hj)
        have hji := Finset.min_le hit
        rw [hj] at hji
        have he : i=j := le_antisymm (s.min'_le _ hjmem.1) (WithTop.coe_le_coe.mp hji)
        rw [←he] at hj
        simp [TestingLower.landed,TestingLower.record,readIndex,i.isLt,oracle,hj]; rfl
      | false =>
        have he : available (restrict x) s=available (restrict x) (s.erase i) := by
          ext j
          constructor
          · intro hj
            obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hj
            have ne : j≠i := by
              rintro rfl
              change x i.val=true at hm
              simp [hx] at hm
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,hs⟩,hm⟩
          · intro hj
            obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs,hm⟩
        simpa [TestingLower.landed,hx,oracle,he] using ih (s.erase i) (Finset.erase_ssubset hi)
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simp [orderTickets,ordered,TestingLower.directTickets,readIndex,oracle,available]; rfl

def estimator {m d : ℕ} {α : Type} (out : α→ℝ) : Tree m α d → TestingLower.Estimator m
  | .done a => .halt (out a)
  | .read s next => .tickets (orderTickets s) (bounded s) Prod.snd (fun reply => estimator out (next (readIndex reply)))

theorem estimator_correct {m d : ℕ} {α : Type} (out : α→ℝ) (tr : Tree m α d) (x : TestingLower.Bits)
    (f : ℝ→ℕ→ℝ) (paid : ℕ) : TestingLower.estimatorExpect (estimator out tr) x f paid =
      f (out (runTree (oracle (restrict x)) tr)) (paid+d) := by
  induction tr generalizing paid with
  | done a => rfl
  | @read d s next ih =>
    simp only [estimator,TestingLower.estimatorExpect,tickets_eq,ih,runTree]
    congr 1; omega

/-- The fair product testing experiment uses the same cardinality as the
conditional model's ordinary active labels. -/
theorem count_eq {m : ℕ} (x : TestingLower.Bits) :
    TestingLower.countBits true (List.range m) x = (available (restrict x) (Finset.univ : Pool m)).card := by
  have list_count (l : List ℕ) : TestingLower.countBits true l x = (l.filter x).length := by
    induction l with
    | nil => rfl
    | cons i l ih => cases h : x i <;> simp [TestingLower.countBits,h,ih,Nat.add_comm]
  rw [list_count]
  let e : Fin m ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : ((List.range m).filter x).toFinset = (available (restrict x) (Finset.univ : Pool m)).map e := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Finset.mem_map,available,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hi,hx⟩; exact ⟨⟨i,hi⟩,hx,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨j.isLt,hj⟩
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter x),he,Finset.card_map]

end
end FirstActivePrecision
