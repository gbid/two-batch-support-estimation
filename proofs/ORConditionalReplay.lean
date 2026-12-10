import ORScaleBudget

namespace ORDiscovery.Slots

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Supply second-pool memberships for the same ordered label slots. -/
@[reducible] def Columns (κ : Type u) : Slots ι → Type u
  | nil => PUnit
  | step _ t => Finset κ × t.Columns κ

def patch : (s : Slots ι) → s.History → s.Bits → s.Bits
  | nil, _, _ => PUnit.unit
  | step _ t, (d,h), (b,x) => (d.getD b, patch t h x)

/-- Every ordinary OR answer is a function of the first discovery history. -/
def decodeFirst : (s : Slots ι) → Finset ι → s.History → Finset ι
  | nil, r, _ => r
  | step m t, r, (d,h) => decodeFirst t (if d = some true then r \ m else r) h

theorem decodeFirst_trace (s : Slots ι) (r : Finset ι) (x : s.Bits) :
    decodeFirst s r (trace s r x) = unanswered s r x := by
  induction s generalizing r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨b,x⟩ := x
    cases h : active r m with
    | false => simp [decodeFirst,trace,unanswered,h,inactive_next r m h,ih]
    | true => cases b <;> simp [decodeFirst,trace,unanswered,h,next,ih]

omit [DecidableEq ι] [DecidableEq κ] in
theorem total_zero (s : Slots ι) : total s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | step _ t ih => simp [total,ih]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Sampling the first conditional law means fixing its probed bits and
sampling all skipped slots independently with their original honest rates. -/
theorem patch_expect (s : Slots ι) (p : s.Params) (h : s.History) (f : s.Bits → ℝ) :
    total s (fun x => residual s p h x * f x) =
      total s (fun x => prob s p x * f (patch s h x)) := by
  induction s with
  | nil => cases h; simp [total,prob,residual,patch]
  | step m t ih =>
    obtain ⟨v,p⟩ := p
    obtain ⟨d,h⟩ := h
    cases d with
    | none =>
      simp only [total,residual,prob,patch,Option.getD_none,mul_assoc,total_mul,ih]
    | some b =>
      cases b <;> simp only [total,residual,prob,patch,Option.getD_some,Bool.false_eq_true,
          Bool.true_eq_false,↓reduceIte,zero_mul,one_mul,total_zero,zero_add,add_zero,
          mul_assoc,total_mul,ih,coin]
      all_goals ring

def secondHits : (s : Slots ι) → s.Columns κ → s.Bits → Finset κ
  | nil, _, _ => ∅
  | step _ t, (m,cols), (b,x) => (if b then m else ∅) ∪ secondHits t cols x

@[reducible] def freeSlots : (s : Slots ι) → (h : s.History) → s.Columns κ → Slots κ
  | nil, _, _ => nil
  | step _ t, (d,h), (m,cols) =>
    step (if d = none then m else ∅) (freeSlots t h cols)

def forced : (s : Slots ι) → s.History → s.Columns κ → Finset κ
  | nil, _, _ => ∅
  | step _ t, (d,h), (m,cols) =>
    (if d = some true then m else ∅) ∪ forced t h cols

def freeBits : (s : Slots ι) → (h : s.History) → (cols : s.Columns κ) →
    s.Bits → (freeSlots s h cols).Bits
  | nil, _, _, _ => PUnit.unit
  | step _ t, (_,h), (_,cols), (b,x) => (b,freeBits t h cols x)

omit [DecidableEq ι] in
/-- Pathwise second OR vector at any common history, for arbitrary second
pool columns. All unknown bits enter only through the fixed free-slot batch. -/
theorem replay (s : Slots ι) (h : s.History) (cols : s.Columns κ) (x : s.Bits) :
    secondHits s cols (patch s h x) =
      forced s h cols ∪ hitPools (freeSlots s h cols) (freeBits s h cols x) := by
  induction s with
  | nil => simp [secondHits,forced,hitPools]
  | step _ t ih =>
    obtain ⟨d,h⟩ := h
    obtain ⟨m,cols⟩ := cols
    obtain ⟨b,x⟩ := x
    cases d with
    | none => cases b <;> simp [secondHits,patch,forced,freeBits,hitPools,ih,
        Finset.union_left_comm]
    | some a => cases a <;> cases b <;> simp [secondHits,patch,forced,freeBits,hitPools,ih,
        Finset.union_assoc]

def freeStages : (s : Slots ι) → (h : s.History) → (cols : s.Columns κ) → s.Stages →
    (freeSlots s h cols).Stages
  | nil, _, _, _ => PUnit.unit
  | step _ t, (_,h), (_,cols), (k,ks) => (k,freeStages t h cols ks)

omit [DecidableEq ι] [DecidableEq κ] in
theorem free_chronological (s : Slots ι) (h : s.History) (cols : s.Columns κ)
    (ks : s.Stages) (k : ℕ) (hc : chronological s k ks) :
    chronological _ k (freeStages s h cols ks) := by
  induction s generalizing k with
  | nil => trivial
  | step _ t ih =>
    obtain ⟨d,h⟩ := h
    obtain ⟨m,cols⟩ := cols
    obtain ⟨j,ks⟩ := ks
    exact ⟨hc.1, ih h cols ks j hc.2⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transporting the slot vector to its second-pool incidence matrix preserves
the entire honest marked-slot distribution. -/
theorem free_total (s : Slots ι) (h : s.History) (cols : s.Columns κ) (ks : s.Stages)
    (q : ℕ → ℝ) (f : (freeSlots s h cols).Bits → ℝ) :
    total s (fun x => prob s (rates s ks q) x * f (freeBits s h cols x)) =
      total (freeSlots s h cols) (fun y =>
        prob _ (rates _ (freeStages s h cols ks) q) y * f y) := by
  induction s with
  | nil => rfl
  | step _ t ih =>
    obtain ⟨d,h⟩ := h
    obtain ⟨m,cols⟩ := cols
    obtain ⟨k,ks⟩ := ks
    simp only [freeBits,freeStages,total,rates,prob,mul_assoc,total_mul]
    rw [ih h cols ks (fun x => f (false,x)),ih h cols ks (fun x => f (true,x))]

omit [DecidableEq ι] in
/-- The expected value of any decision based on the ordinary second OR answers,
conditional on the first history, equals its value on the free-slot scan. -/
theorem conditional_second (s : Slots ι) (h : s.History) (cols : s.Columns κ)
    (ks : s.Stages) (q : ℕ → ℝ) (f : Finset κ → ℝ) :
    total s (fun x => residual s (rates s ks q) h x * f (secondHits s cols x)) =
      total (freeSlots s h cols) (fun y => prob _ (rates _ (freeStages s h cols ks) q) y *
        f (forced s h cols ∪ hitPools _ y)) := by
  rw [patch_expect]
  simp_rw [replay]
  exact free_total s h cols ks q (fun y => f (forced s h cols ∪ hitPools _ y))

end ORDiscovery.Slots
