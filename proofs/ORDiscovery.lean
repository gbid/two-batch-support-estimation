import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Tauto

/-! A finite ordered clock for arbitrary OR pools. An entry specifies the pool
indices containing its label. Repeated entries, including repeated labels, are
allowed. A slot rings independently; its ring marks its label. An eligible
ring satisfies every remaining pool containing that label. -/

namespace ORDiscovery

open Finset
variable {ι : Type*} [DecidableEq ι]

inductive Slots (ι : Type*) where
  | nil
  | step (members : Finset ι) (tail : Slots ι)

namespace Slots
/-- Each slot's bit is a fresh independent coin. -/
@[reducible] def Bits : Slots ι → Type
  | nil => PUnit
  | step _ tail => Bool × tail.Bits

@[reducible] def Params : Slots ι → Type
  | nil => PUnit
  | step _ tail => ℝ × tail.Params

/-- Only eligible slots reveal a bit. -/
@[reducible] def History : Slots ι → Type
  | nil => PUnit
  | step _ tail => Option Bool × tail.History

def active (remaining members : Finset ι) : Bool := decide ((remaining ∩ members).Nonempty)

def next (remaining members : Finset ι) (bit : Bool) :=
  if bit then remaining \ members else remaining

def trace : (s : Slots ι) → Finset ι → s.Bits → s.History
  | nil, _, _ => PUnit.unit
  | step m tail, r, (b,x) =>
    (if active r m then some b else none, trace tail (next r m b) x)

def unanswered : (s : Slots ι) → Finset ι → s.Bits → Finset ι
  | nil, r, _ => r
  | step m tail, r, (b,x) => unanswered tail (next r m b) x

def hitPools : (s : Slots ι) → s.Bits → Finset ι
  | nil, _ => ∅
  | step m tail, (b,x) => (if b then m else ∅) ∪ hitPools tail x

/-- The scan returns exactly the ordinary OR answers for these labeled slots. -/
theorem unanswered_eq (s : Slots ι) (r : Finset ι) (x : s.Bits) :
    unanswered s r x = r \ hitPools s x := by
  induction s generalizing r with
  | nil => simp [unanswered,hitPools]
  | step m tail ih =>
    obtain ⟨b,x⟩ := x
    cases b <;> ext i <;> simp [unanswered,hitPools,next,ih]
    tauto

def accept : (s : Slots ι) → s.History → s.Bits → Prop
  | nil, _, _ => True
  | step _ t, (d,h), (b,x) => (d = none ∨ d = some b) ∧ accept t h x

theorem inactive_next (r m : Finset ι) (h : active r m = false) (b : Bool) :
    next r m b = r := by
  have empty : r ∩ m = ∅ := by simpa [active] using h
  cases b
  · rfl
  · simp only [next,↓reduceIte]
    ext i
    simp only [Finset.mem_sdiff]
    constructor
    · exact And.left
    · intro hi
      exact ⟨hi, fun hm => by simpa [empty] using Finset.mem_inter.mpr ⟨hi,hm⟩⟩

/-- A realized discovery history is a cylinder. All skipped bits are completely
free, even after conditioning on the whole history, including its end. -/
theorem fiber (s : Slots ι) (r : Finset ι) (x y : s.Bits) :
    trace s r y = trace s r x ↔ accept s (trace s r x) y := by
  induction s generalizing r with
  | nil => simp [trace,accept,History]
  | step m tail ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    cases h : active r m with
    | false =>
      simpa [trace,accept,h,inactive_next r m h,Prod.mk.injEq] using ih r x y
    | true =>
      by_cases eq : a = b
      · subst b
        simpa [trace,accept,h,Prod.mk.injEq] using ih (next r m a) x y
      · simp [trace,accept,h,eq,Ne.symm eq,Prod.mk.injEq]

def wins : (s : Slots ι) → s.History → ℕ
  | nil, _ => 0
  | step _ t, (d,h) => (if d = some true then 1 else 0) + wins t h

/-- One successful eligible clock can be charged to a previously unanswered
pool, regardless of label reuse or pool intersections. -/
theorem wins_le (s : Slots ι) (r : Finset ι) (x : s.Bits) :
    wins s (trace s r x) + (unanswered s r x).card ≤ r.card := by
  induction s generalizing r with
  | nil => simp [wins,unanswered]
  | step m tail ih =>
    obtain ⟨b,x⟩ := x
    have I := ih (next r m b) x
    cases h : active r m with
    | false => simpa [wins,trace,unanswered,h,inactive_next r m h] using
        (show wins tail (trace tail (next r m b) x) +
          (unanswered tail (next r m b) x).card ≤ r.card by
            simpa [inactive_next r m h] using I)
    | true =>
      cases b
      · simpa [next,wins,trace,unanswered,h] using I
      · have hn : (r ∩ m).Nonempty := by simpa [active] using h
        obtain ⟨i,hi⟩ := hn
        obtain ⟨hir,him⟩ := Finset.mem_inter.mp hi
        have strict : r \ m ⊂ r := by
          refine Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr ⟨i,hir,?_⟩
          simp [him]
        have lt := Finset.card_lt_card strict
        simp only [next,↓reduceIte] at I
        simp [trace,wins,unanswered,h,next]
        omega

noncomputable def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

noncomputable def prob : (s : Slots ι) → s.Params → s.Bits → ℝ
  | nil, _, _ => 1
  | step _ t, (p,ps), (b,x) => coin p b * prob t ps x

/-- Density of a common first history under independent eligible clocks. -/
noncomputable def histProb : (s : Slots ι) → s.Params → s.History → ℝ
  | nil, _, _ => 1
  | step _ t, (p,ps), (d,h) =>
    (match d with | none => 1 | some b => coin p b) * histProb t ps h

/-- The conditional product law fixes the revealed bits and independently
samples each skipped bit with its own original clock probability. -/
noncomputable def residual : (s : Slots ι) → s.Params → s.History → s.Bits → ℝ
  | nil, _, _, _ => 1
  | step _ t, (p,ps), (d,h), (b,x) =>
    (match d with | none => coin p b | some a => if b = a then 1 else 0) *
      residual t ps h x

/-- Probability of the complete auxiliary marked process. Only eligible bits
receive the common high-clock law, all other bits use the ordinary law. -/
noncomputable def artificial : (s : Slots ι) → Finset ι → s.Params → s.Params → s.Bits → ℝ
  | nil, _, _, _, _ => 1
  | step m t, r, (p,ps), (q,qs), (b,x) =>
    coin (if active r m then p else q) b * artificial t (next r m b) ps qs x

open Classical in
theorem disintegrate (s : Slots ι) (r : Finset ι) (p q : s.Params) (x y : s.Bits) :
    histProb s p (trace s r x) * residual s q (trace s r x) y =
      if trace s r y = trace s r x then artificial s r p q y else 0 := by
  induction s generalizing r with
  | nil => simp [trace,histProb,residual,artificial]
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨q,qs⟩ := q
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    cases h : active r m with
    | false =>
      simp only [trace,h,Bool.false_eq_true,↓reduceIte,inactive_next r m h,
        histProb,residual,artificial,one_mul,Prod.mk.injEq,true_and]
      rw [mul_left_comm, ih]
      split_ifs <;> simp
    | true =>
      by_cases eq : b = a
      · subst b
        simp only [trace,h,↓reduceIte,histProb,residual,artificial,
          one_mul,Prod.mk.injEq,true_and]
        rw [mul_assoc,ih]
        split_ifs <;> simp
      · simp [trace,h,histProb,residual,eq,Prod.mk.injEq]

def valid : (s : Slots ι) → s.Params → Prop
  | nil, _ => True
  | step _ t, (p,ps) => 0 ≤ p ∧ p ≤ 1 ∧ valid t ps

/-- The ratio bound for complete marked histories is pathwise. Eligible
failures contribute a factor at most one. -/
noncomputable def penalty : (s : Slots ι) → s.Params → s.Params → s.History → ℝ
  | nil, _, _, _ => 1
  | step _ t, (p,ps), (q,qs), (d,h) =>
    (if d = some true then p/q else 1) * penalty t ps qs h

def ordered : (s : Slots ι) → s.Params → s.Params → Prop
  | nil, _, _ => True
  | step _ t, (p,ps), (q,qs) => 0 < q ∧ q ≤ p ∧ p ≤ 1 ∧ ordered t ps qs

theorem penalty_domination (s : Slots ι) (r : Finset ι) (p q : s.Params) (x : s.Bits)
    (h : ordered s p q) :
    artificial s r p q x ≤ penalty s p q (trace s r x) * prob s q x := by
  induction s generalizing r with
  | nil => simp [artificial,penalty,prob]
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨q,qs⟩ := q
    obtain ⟨b,x⟩ := x
    obtain ⟨hq,hqp,hp,ht⟩ := h
    have I := ih (next r m b) ps qs x ht
    have nn (t : Slots ι) (r : Finset ι) (ps qs : t.Params) (x : t.Bits)
        (ht : ordered t ps qs) : 0 ≤ artificial t r ps qs x := by
      induction t generalizing r with
      | nil => simp [artificial]
      | step m t ii =>
        obtain ⟨u,us⟩ := ps
        obtain ⟨v,vs⟩ := qs
        obtain ⟨b,x⟩ := x
        obtain ⟨hv,hvu,hu,hh⟩ := ht
        apply mul_nonneg _ (ii _ us vs x hh)
        cases b <;> cases active r m <;> simp [coin]
        all_goals linarith
    have nnR := (nn t _ ps qs x ht).trans I
    have localBound : coin (if active r m then p else q) b ≤
        (if (if active r m then some b else none) = some true then p/q else 1) * coin q b := by
      cases active r m <;> cases b <;> simp [coin,hq.ne']
      linarith
    have nnCoin : 0 ≤ coin (if active r m then p else q) b := by
      cases active r m <;> cases b <;> simp [coin]
      all_goals linarith
    calc
      _ ≤ coin (if active r m then p else q) b *
          (penalty t ps qs (trace t (next r m b) x) * prob t qs x) :=
        mul_le_mul_of_nonneg_left I nnCoin
      _ ≤ _ := (mul_le_mul_of_nonneg_right localBound nnR).trans_eq (by
        simp only [penalty,prob,trace]
        ac_rfl)

/-- Unweighted sum over assignments to all clock bits. -/
noncomputable def total : (s : Slots ι) → (s.Bits → ℝ) → ℝ
  | nil, f => f PUnit.unit
  | step _ t, f => total t (fun x => f (false,x)) + total t (fun x => f (true,x))

omit [DecidableEq ι] in
theorem total_mul (s : Slots ι) (c : ℝ) (f : s.Bits → ℝ) :
    total s (fun x => c * f x) = c * total s f := by
  induction s with
  | nil => rfl
  | step m t ih => simp only [total,ih,mul_add]

omit [DecidableEq ι] in
/-- Every residual law has total mass one, including histories that condition
all or none of the slots. -/
theorem residual_total (s : Slots ι) (p : s.Params) (h : s.History) :
    total s (residual s p h) = 1 := by
  induction s with
  | nil => rfl
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨d,h⟩ := h
    cases d with
    | none => simp [total,residual,total_mul,coin,ih]
    | some b => cases b <;> simp only [total,residual,Bool.false_eq_true,Bool.true_eq_false,
        ↓reduceIte,total_mul,ih] <;> norm_num

open Classical in
/-- The probability of a realized first history is exactly its anchor
probability, for every choice of honest laws used in the skipped slots. -/
theorem common_history (s : Slots ι) (r : Finset ι) (p q : s.Params) (x : s.Bits) :
    total s (fun y => if trace s r y = trace s r x then artificial s r p q y else 0) =
      histProb s p (trace s r x) := by
  simp_rw [← disintegrate]
  rw [total_mul,residual_total,mul_one]

end Slots
end ORDiscovery
