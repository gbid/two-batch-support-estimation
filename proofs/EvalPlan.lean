import ORConditionalReplay

/-! A predictable scan of an ordered finite clock. The two branches of a read
cover the same remaining slots, and a skipped slot has just one continuation. -/

namespace EvalPlan

open ORDiscovery

variable {ι : Type*}

inductive Plan {ι : Type*} : Slots ι → Type _
  | done : Plan .nil
  | skip {members : Finset ι} {t : Slots ι} (next : Plan t) : Plan (.step members t)
  | read {members : Finset ι} {t : Slots ι} (zero one : Plan t) : Plan (.step members t)

def trace : {s : Slots ι} → Plan s → s.Bits → s.History
  | _, .done, _ => PUnit.unit
  | _, .skip t, (_,x) => (none,trace t x)
  | _, .read z o, (b,x) => (some b,if b then trace o x else trace z x)

def hits {s : Slots ι} (p : Plan s) (x : s.Bits) := s.wins (trace p x)

noncomputable def artificial : {s : Slots ι} → Plan s → s.Params → s.Params → s.Bits → ℝ
  | _, .done, _, _, _ => 1
  | _, .skip t, (_,ps), (q,qs), (b,x) => Slots.coin q b * artificial t ps qs x
  | _, .read z o, (p,ps), (_,qs), (b,x) => Slots.coin p b * (if b then artificial o ps qs x else artificial z ps qs x)

noncomputable def charge : {s : Slots ι} → Plan s → s.Params → s.Params → ℝ
  | _, .done, _, _ => 0
  | _, .skip t, (_,ps), (_,vs) => charge t ps vs
  | _, .read z o, (p,ps), (v,vs) => v + (1-p)*charge z ps vs + p*charge o ps vs

open Classical in
theorem factor {s : Slots ι} (p : Plan s) (β γ : s.Params) (x y : s.Bits) :
    Slots.histProb s β (trace p x) * Slots.residual s γ (trace p x) y =
      if trace p y = trace p x then artificial p β γ y else 0 := by
  induction p with
  | done => simp [trace,Slots.histProb,Slots.residual,artificial]
  | skip t ih =>
    obtain ⟨_,β⟩ := β
    obtain ⟨q,γ⟩ := γ
    obtain ⟨_,x⟩ := x
    obtain ⟨b,y⟩ := y
    simp only [trace,Slots.histProb,Slots.residual,artificial,one_mul,Prod.mk.injEq,true_and]
    rw [mul_left_comm,ih]
    split_ifs <;> simp
  | read z o iz io =>
    obtain ⟨p,β⟩ := β
    obtain ⟨q,γ⟩ := γ
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    cases a <;> cases b <;> simp [trace,Slots.histProb,Slots.residual,artificial,mul_assoc,iz,io]

/-- Setting the probed coordinates to their recorded bits recreates the
entire trace, however the conditional law fills the free slots. -/
theorem patch_trace {s : Slots ι} (p : Plan s) (x y : s.Bits) :
    trace p (Slots.patch s (trace p x) y) = trace p x := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
    simp [Slots.patch,trace,ih]
  | read z o iz io =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
    cases a <;> simp [Slots.patch,trace,iz,io]

/-- Compile a scan on patched second-stage bits to a scan on fresh bits.
Forced reads become skips, preserving their chronological position. -/
def free : {s : Slots ι} → s.History → Plan s → Plan s
  | .nil, _, .done => .done
  | .step _ _, (_,h), .skip t => .skip (free h t)
  | .step _ _, (none,h), .read z o => .read (free h z) (free h o)
  | .step _ _, (some false,h), .read z _ => .skip (free h z)
  | .step _ _, (some true,h), .read _ o => .skip (free h o)

def complete : {s : Slots ι} → s.History → Plan s → s.History → s.History
  | .nil, _, .done, _ => PUnit.unit
  | .step _ _, (_,h), .skip t, (_,f) => (none,complete h t f)
  | .step _ _, (d,h), .read z o, (e,f) =>
    let b := d.getD (e.getD false)
    (some b,if b then complete h o f else complete h z f)

theorem free_replay {s : Slots ι} (p : Plan s) (h : s.History) (x : s.Bits) :
    trace p (Slots.patch s h x) = complete h p (trace (free h p) x) := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨d,h⟩ := h; obtain ⟨b,x⟩ := x
    simp [Slots.patch,trace,complete,free,ih]
  | read z o iz io =>
    obtain ⟨d,h⟩ := h; obtain ⟨b,x⟩ := x
    cases d with
    | none => cases b <;> simp [Slots.patch,trace,complete,free,iz,io]
    | some a => cases a <;> simp [Slots.patch,trace,complete,free,iz,io]

theorem free_hits_le {s : Slots ι} (p : Plan s) (h : s.History) (x : s.Bits) :
    hits (free h p) x ≤ hits p (Slots.patch s h x) := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨d,h⟩ := h; obtain ⟨b,x⟩ := x
    simpa [hits,free,trace,Slots.patch,Slots.wins] using ih h x
  | read z o iz io =>
    obtain ⟨d,h⟩ := h; obtain ⟨b,x⟩ := x
    obtain _ | a := d
    · cases b <;> simpa [hits,free,trace,Slots.patch,Slots.wins] using
        (by first | exact iz h x | exact io h x)
    · cases a
      · simpa [hits,free,trace,Slots.patch,Slots.wins] using iz h x
      · simpa [hits,free,trace,Slots.patch,Slots.wins] using
          (io h x).trans (Nat.le_add_left _ 1)

end EvalPlan
