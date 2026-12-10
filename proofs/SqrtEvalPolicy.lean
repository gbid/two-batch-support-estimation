import TwoBatchPolicy
import ConditionalTransfer

/-! Serialize a two-batch numerical policy for the geometric EVAL simulator.
Each phase has `b` positions; the empty padding queries are discarded before
decoding. The first and second outputs and the *unpadded* total width jointly
have their original distribution. -/
namespace SqrtEvalPolicy
open ConditionalMass ConditionalTransfer PivotReplay
noncomputable section
open scoped Classical

abbrev Policy (m : ℕ) (Z : Type*) := TwoBatchPolicy.Policy (Query m) (Reply m) Z

def dummy (m : ℕ) : Query m := ⟨false,∅⟩

def pad {m : ℕ} (b : ℕ) (qs : List (Query m)) : List (Query m) :=
  qs.take b ++ List.replicate (b-qs.length) (dummy m)

@[simp] theorem length_pad {m : ℕ} (b : ℕ) (qs : List (Query m)) : (pad b qs).length=b := by
  simp [pad]; omega

theorem mem_pad {m b : ℕ} {qs : List (Query m)} {q : Query m} (h : q ∈ pad b qs) : q∈qs ∨ q=dummy m := by
  rcases List.mem_append.mp h with h|h
  · exact Or.inl (List.mem_of_mem_take h)
  · exact Or.inr ((List.mem_replicate.mp h).2)

def firstHistory {m : ℕ} {Z : Type*} (p : Policy m Z) (hist : List (Reply m)) := hist.reverse.take p.first.length

def encode {m : ℕ} {Z : Type*} (b : ℕ) (p : Policy m Z) : ConditionalCompile.Policy m := fun hist =>
  if hist.length<b then ((pad b p.first)[hist.length]?).getD (dummy m)
  else ((pad b (p.second (firstHistory p hist)))[hist.length-b]?).getD (dummy m)

def observe {m : ℕ} {Z : Type*} (b : ℕ) (p : Policy m Z) (hist : List (Reply m)) : Z × ℕ :=
  let h := firstHistory p hist
  let width := (p.second h).length
  (p.estimate h ((hist.reverse.drop b).take width),p.first.length+width)

/-- Along all possible continuations, the next scalar queries form this
fixed batch. The scalar simulator's stored history is in reverse order. -/
def Follows {m : ℕ} (p : ConditionalCompile.Policy m) (hist : List (Reply m)) (qs : List (Query m)) :=
  ∀ (seen : List (Reply m)) (h : seen.length < qs.length), p (seen.reverse ++ hist) = qs[seen.length]

theorem first_follows {m : ℕ} {Z : Type*} (b : ℕ) (p : Policy m Z) : Follows (encode b p) [] (pad b p.first) := by
  intro seen h
  have hh : seen.length < b := by simpa using h
  simp [encode,hh]

theorem first_frozen {m b : ℕ} {Z : Type*} (p : Policy m Z) (bounded : p.first.length≤b)
    (first seen : List (Reply m)) (hlen : first.length=b) :
    firstHistory p (seen.reverse++first.reverse) = first.take p.first.length := by
  simp [firstHistory,List.take_append_of_le_length (show p.first.length≤first.length by omega)]

theorem second_follows {m b : ℕ} {Z : Type*} (p : Policy m Z) (bounded : p.first.length≤b)
    (first : List (Reply m)) (hlen : first.length=b) :
    Follows (encode b p) first.reverse (pad b (p.second (first.take p.first.length))) := by
  intro seen h
  have hg : ¬seen.length+first.length<b := by omega
  simp only [encode,List.length_append,List.length_reverse,ite_eq_right hg,first_frozen p bounded first seen hlen]
  simp [hlen,List.getElem?_eq_getElem h]

theorem observe_split {m b : ℕ} {Z : Type*} (p : Policy m Z) (bounded : p.first.length≤b)
    (first second : List (Reply m)) (hlen : first.length=b) :
    let h := first.take p.first.length
    observe b p (second.reverse++first.reverse) = (p.estimate h (second.take (p.second h).length),p.first.length+(p.second h).length) := by
  simp only [observe,first_frozen p bounded first second hlen,List.reverse_append,List.reverse_reverse]
  rw [← hlen,List.drop_append_length]

/-- Honest replies to one fixed batch, in submission order, integrated
against an arbitrary terminal payoff. -/
def batch {m : ℕ} (x : Fin m → Bool) (w : Vec m) : List (Query m) → (List (Reply m) → ℝ) → ℝ
  | [],f => f []
  | q::qs,f => ∑ a∈names m, prob x w q a * batch x w qs (fun rs => f (reported x w q a::rs))

theorem batch_congr {m : ℕ} (x : Fin m → Bool) (w : Vec m) (qs : List (Query m)) (f g : List (Reply m) → ℝ)
    (h : ∀ rs,rs.length=qs.length → f rs=g rs) : batch x w qs f=batch x w qs g := by
  induction qs generalizing f g with
  | nil => exact h [] rfl
  | cons q qs ih =>
    simp only [batch]; apply Finset.sum_congr rfl; intro a _
    rw [ih _ (fun rs => g (reported x w q a::rs)) (fun rs hr => h _ (by simp [hr]))]

theorem batch_append {m : ℕ} (x : Fin m → Bool) (w : Vec m) (a b : List (Query m)) (f : List (Reply m) → ℝ) :
    batch x w (a++b) f = batch x w a (fun rs => batch x w b (fun vs => f (rs++vs))) := by
  induction a generalizing f with
  | nil => simp [batch]
  | cons q a ih => simp only [List.cons_append,batch,ih]

theorem batch_const {m : ℕ} (x : Fin m → Bool) (w : Vec m) (qs : List (Query m)) (a : ℝ) :
    batch x w qs (fun _ => a)=a := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [batch,ih,←Finset.sum_mul,prob_sum]

theorem batch_pad {m : ℕ} (x : Fin m → Bool) (w : Vec m) {b : ℕ} (qs : List (Query m)) (hq : qs.length≤b)
    (f : List (Reply m) → ℝ) : batch x w (pad b qs) (fun rs => f (rs.take qs.length)) = batch x w qs f := by
  rw [pad,List.take_of_length_le hq,batch_append]
  apply batch_congr; intro rs hr
  simp [←hr,batch_const]

private theorem follows_cons {m : ℕ} {p : ConditionalCompile.Policy m} {hist : List (Reply m)}
    {q : Query m} {qs : List (Query m)} (h : Follows p hist (q::qs)) (r : Reply m) :
    Follows p (r::hist) qs := by
  intro seen hn
  have he := h (r::seen) (by simpa using hn)
  simpa [List.append_assoc] using he

/-- A fixed prefix of scalar oracle calls has exactly the honest batch law,
including arbitrary adaptive behavior after this prefix. -/
theorem true_prefix {m : ℕ} (x : Fin m → Bool) (w : Vec m) (p : ConditionalCompile.Policy m)
    (E : List (Reply m) → Prop) [DecidablePred E] (t : ℕ) (hist : List (Reply m))
    (qs : List (Query m)) (follows : Follows p hist qs) :
    trueEvent x w p E hist (qs.length+t) = batch x w qs (fun rs => trueEvent x w p E (rs.reverse++hist) t) := by
  induction qs generalizing hist with
  | nil => simp [batch]
  | cons q qs ih =>
    have hq : p hist=q := by simpa using follows [] (by simp)
    rw [List.length_cons,show qs.length+1+t=(qs.length+t)+1 by omega,trueEvent,hq,batch]
    apply Finset.sum_congr rfl; intro a _
    rw [ih _ (follows_cons follows _)]
    simp [List.append_assoc]

def payoff {m : ℕ} {Z : Type*} (p : Policy m Z) (x : Fin m→Bool) (w : Vec m) (f : Z×ℕ → ℝ) :=
  batch x w p.first fun h => batch x w (p.second h) fun v => f (p.estimate h v,p.first.length+(p.second h).length)

/-- Exact joint event identity for the original public two-round model and
the serialized scalar numerical oracle. -/
theorem true_encoded {m : ℕ} {Z : Type*} (b : ℕ) (p : Policy m Z) (h1 : p.first.length≤b)
    (h2 : ∀ h,(p.second h).length≤b) (x : Fin m→Bool) (w : Vec m) (E : Z×ℕ → Prop) :
    trueEvent x w (encode b p) (fun hist => E (observe b p hist)) [] (2*b) =
      payoff p x w (fun z => if E z then 1 else 0) := by
  rw [show 2*b=(pad b p.first).length+b by simp; omega,true_prefix _ _ _ _ _ _ _ (first_follows b p)]
  rw [payoff,←batch_pad x w p.first h1]
  apply batch_congr; intro rs hr
  have hr' : rs.length=b := by simpa using hr
  simp only [List.append_nil]
  let qs := p.second (rs.take p.first.length)
  have hh := true_prefix x w (encode b p) (fun hist => E (observe b p hist)) 0 rs.reverse (pad b qs) (second_follows p h1 rs hr')
  simp only [length_pad,Nat.add_zero] at hh
  rw [hh]
  rw [←batch_pad x w qs (h2 _)]
  apply batch_congr; intro vs hv
  simp [trueEvent,observe_split p h1 rs vs hr',qs]

end
end SqrtEvalPolicy
