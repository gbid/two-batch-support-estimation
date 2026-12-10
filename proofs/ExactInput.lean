import SqrtEvalPolicy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Public input and cost semantics for exact conditional sampling. One of the
m+1 public labels is distinguished in the coordinates. Its mass is the
normalizing remainder and may be zero. Every probability vector on these
labels is admitted. Only oracle responses are supplied to the policy. -/
namespace ExactInput
open ConditionalMass ConditionalTransfer PivotReplay Finset
noncomputable section
open scoped Classical

structure Distribution (m : ℕ) where
  active : Fin m → Bool
  weight : Vec m
  positive : ∀ i, active i = true → 0 < weight i
  normalized : markedSum active weight univ ≤ 1

variable {m : ℕ}

def make (w : Vec m) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i ≤ 1) : Distribution m where
  active i := decide (0 < w i)
  weight := w
  positive i hi := of_decide_eq_true hi
  normalized := by
    have e (i : Fin m) : masked (fun j => decide (0<w j)) w i = w i := by
      by_cases h : 0 < w i
      · simp [masked,h]
      · simp [masked,le_antisymm (le_of_not_gt h) (hw i)]
    simpa only [markedSum,e] using hs

def size (D : Distribution m) : ℕ :=
  (available D.active univ).card + if 0 < anchor D.active D.weight then 1 else 0

def payoff (D : Distribution m) (p : SqrtEvalPolicy.Policy m ℝ) (f : ℝ × ℕ → ℝ) :=
  SqrtEvalPolicy.payoff p D.active D.weight f

theorem anchor_nonneg (D : Distribution m) : 0 ≤ anchor D.active D.weight :=
  sub_nonneg.mpr D.normalized

theorem masked_nonneg (D : Distribution m) (i : Fin m) : 0 ≤ masked D.active D.weight i := by
  by_cases h : D.active i
  · simpa [masked,h] using (D.positive i h).le
  · simp [masked,h]

theorem mass_nonneg (D : Distribution m) (q : Query m) :
    0 ≤ mass D.active D.weight q.includeAnchor q.pool := by
  have sm := Finset.sum_nonneg (s:=q.pool) (fun i _ => masked_nonneg D i)
  cases q with
  | mk a s => cases a <;> simp [mass,markedSum] at * <;> linarith [anchor_nonneg D]

theorem law_nonneg (D : Distribution m) (q : Query m) (a : Sample m) :
    0 ≤ prob D.active D.weight q a := by
  unfold prob
  split
  · split <;> norm_num
  · apply div_nonneg _ (mass_nonneg D q)
    cases a with
    | failure => exact le_rfl
    | anchorPoint => simp only [unnormalized]; split <;> first | exact anchor_nonneg D | norm_num
    | label i => simp only [unnormalized]; split <;> first | exact masked_nonneg D i | norm_num

theorem batch_mono (D : Distribution m) (qs : List (Query m)) (f g : List (Reply m) → ℝ)
    (hle : ∀ rs, f rs ≤ g rs) :
    SqrtEvalPolicy.batch D.active D.weight qs f ≤ SqrtEvalPolicy.batch D.active D.weight qs g := by
  induction qs generalizing f g with
  | nil => exact hle []
  | cons q qs ih =>
    apply sum_le_sum; intro a _
    exact mul_le_mul_of_nonneg_left (ih _ _ (fun rs => hle _)) (law_nonneg D q a)

def singleton : Option (Fin m) → Query m
  | none => ⟨true,∅⟩
  | some i => ⟨false,{i}⟩

def positiveName (D : Distribution m) : Option (Fin m) → Sample m
  | none => if 0 < anchor D.active D.weight then .anchorPoint else .failure
  | some i => if D.active i then .label i else .failure

theorem singleton_probability (D : Distribution m) (i : Option (Fin m)) (a : Sample m) :
    prob D.active D.weight (singleton i) a = if a = positiveName D i then 1 else 0 := by
  cases i with
  | none =>
    have nn := anchor_nonneg D
    by_cases h : 0 < anchor D.active D.weight
    · cases a <;> simp [prob,singleton,positiveName,mass,markedSum,unnormalized,h,h.ne']
    · have eq := le_antisymm (le_of_not_gt h) nn
      simp [prob,singleton,positiveName,mass,markedSum,eq]
  | some i =>
    by_cases h : D.active i = true
    · have pos := D.positive i h
      cases a with
      | failure => simp [prob,singleton,positiveName,mass,markedSum,masked,unnormalized,h,pos.ne']
      | anchorPoint => simp [prob,singleton,positiveName,mass,markedSum,masked,unnormalized,h,pos.ne']
      | label j =>
        by_cases e : j = i
        · subst j; simp [prob,singleton,positiveName,mass,markedSum,masked,unnormalized,h,pos.ne']
        · simp [prob,singleton,positiveName,mass,markedSum,masked,unnormalized,h,pos.ne',e]
    · simp [prob,singleton,positiveName,mass,markedSum,masked,h]

def labels (m : ℕ) : List (Option (Fin m)) := none :: (List.finRange m).map some

def census (m : ℕ) : List (Query m) := (labels m).map singleton

def decode (rs : List (Reply m)) : ℝ := rs.countP (fun r => decide (r.name ≠ .failure))

def censusReply (D : Distribution m) (i : Option (Fin m)) :=
  reported D.active D.weight (singleton i) (positiveName D i)

theorem census_value (D : Distribution m) :
    decode ((labels m).map (censusReply D)) = size D := by
  have hit (i : Fin m) : decide ((censusReply D (some i)).name ≠ .failure) = D.active i := by
    cases h : D.active i <;> simp [censusReply,reported,positiveName,h]
  have hits : (List.finRange m).countP D.active = (available D.active univ).card := by
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.nodup_finRange m |>.filter D.active)]
    congr 1; ext i; simp [available]
  unfold decode size labels
  simp only [List.map_cons,List.map_map,List.countP_cons,List.countP_map,Function.comp_def,hit,hits]
  by_cases h : 0 < anchor D.active D.weight <;>
    simp [censusReply,reported,positiveName,h,Nat.add_comm]

theorem singleton_batch (D : Distribution m) (qs : List (Option (Fin m))) (f : List (Reply m) → ℝ) :
    SqrtEvalPolicy.batch D.active D.weight (qs.map singleton) f = f (qs.map (censusReply D)) := by
  induction qs generalizing f with
  | nil => rfl
  | cons i qs ih =>
    simp only [List.map_cons,SqrtEvalPolicy.batch,singleton_probability,ite_mul,one_mul,zero_mul,ih]
    have mem : positiveName D i ∈ names m := by cases positiveName D i <;> simp [names]
    simp [mem,censusReply]

def capped (p : SqrtEvalPolicy.Policy m ℝ) := TwoBatchPolicy.cap p (census m) decode

@[simp] theorem census_length : (census m).length = m+1 := by simp [census,labels]

theorem capped_widths (p : SqrtEvalPolicy.Policy m ℝ) :
    (capped p).first.length ≤ m+1 ∧ ∀ h, ((capped p).second h).length ≤ m+1 := by
  simpa only [capped,census_length] using TwoBatchPolicy.cap_widths p (census m) decode

/-- The singleton census can replace an oversized batch without raising
error or cost. This compares expectations for each input and deterministic
policy separately, so it remains valid at arbitrarily small failure rates. -/
theorem cap_payoff (D : Distribution m) (p : SqrtEvalPolicy.Policy m ℝ) (f : ℝ × ℕ → ℝ)
    (dom : ∀ a b : ℕ, a ≤ b → ∀ z, f (size D,a) ≤ f (z,b)) :
    payoff D (capped p) f ≤ payoff D p f := by
  let eval := SqrtEvalPolicy.batch D.active D.weight
  by_cases big : m+1 < p.first.length
  · have eq : payoff D (capped p) f = f (size D,m+1) := by
      unfold payoff SqrtEvalPolicy.payoff capped TwoBatchPolicy.cap
      simp only [census_length,big,↓reduceIte,SqrtEvalPolicy.batch,List.length_nil,Nat.add_zero]
      exact (singleton_batch D (labels m) _).trans (by rw [census_value])
    rw [eq]
    calc
      _ = eval p.first (fun _ => f (size D,m+1)) := (SqrtEvalPolicy.batch_const ..).symm
      _ ≤ _ := by
        apply batch_mono
        intro h
        rw [←SqrtEvalPolicy.batch_const D.active D.weight (p.second h) (f (size D,m+1))]
        apply batch_mono
        intro rs; exact dom _ _ (by omega) _
  · unfold payoff SqrtEvalPolicy.payoff
    simp only [capped,TwoBatchPolicy.cap,census_length,big,↓reduceIte]
    apply batch_mono
    intro h
    by_cases more : m+1 < (p.second h).length
    · simp only [more,↓reduceIte,census_length]
      rw [show census m = (labels m).map singleton by rfl,singleton_batch,census_value]
      rw [← SqrtEvalPolicy.batch_const D.active D.weight (p.second h) (f (size D,p.first.length+(m+1)))]
      exact batch_mono D _ _ _ (fun rs => dom _ _ (by omega) _)
    · simp [more]

def risk (D : Distribution m) (ε : ℝ) (p : SqrtEvalPolicy.Policy m ℝ) :=
  payoff D p fun z => if ε*size D < |z.1-size D| then 1 else 0

def expectedCost (D : Distribution m) (p : SqrtEvalPolicy.Policy m ℝ) :=
  payoff D p fun z => (z.2:ℝ)

theorem capped_risk (D : Distribution m) {ε : ℝ} (he : 0 ≤ ε) (p : SqrtEvalPolicy.Policy m ℝ) :
    risk D ε (capped p) ≤ risk D ε p := by
  apply cap_payoff
  intro a b hab z
  have he' : 0 ≤ ε*(size D:ℝ) := mul_nonneg he (Nat.cast_nonneg _)
  simp only [sub_self,abs_zero,not_lt.mpr he',↓reduceIte]
  split <;> norm_num

theorem capped_cost (D : Distribution m) (p : SqrtEvalPolicy.Policy m ℝ) :
    expectedCost D (capped p) ≤ expectedCost D p :=
  cap_payoff D p _ (fun _ _ h _ => Nat.cast_le.mpr h)

end
end ExactInput
