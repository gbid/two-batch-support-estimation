import EvalClockScan
import EvalClockProgram
import ExactHardInputs

/-! Concrete numerical EVAL policy as a chronological two-pass program. -/

namespace EvalClockBridge

open EvalSlotOracle EvalPlan EvalClockScan EvalPolicyReplay
open ORClockPolicy

variable {G n : ℕ} {Z : Type*}

noncomputable section
open scoped Classical


private def branch (label : Label G n) (qs : List (ConditionalMass.Query n))
    (N : ℕ) (u : Fin (N+1) → Tick n) (k : ℕ) (h : Bits G) (hg : k < G) :
    Plan (ORDiscovery.Slots.step (column [] (u 0).2) (Shape N (fun i => u i.succ))) :=
  if ask label qs h ⟨k,hg⟩ then .read (plan label qs N (fun i => u i.succ) (k+1) h)
    (plan label qs N (fun i => u i.succ) (k+1) (Function.update h ⟨k,hg⟩ true))
  else .skip (plan label qs N (fun i => u i.succ) (k+1) h)

private theorem active_step (label : Label G n) (qs : List (ConditionalMass.Query n))
    (N : ℕ) (u : Fin (N+1) → Tick n) (k : ℕ) (h : Bits G) (hg : k < G) :
    plan label qs (N+1) u k h = branch label qs N u k h hg :=
  dite_eq_left (t:=branch label qs N u k h) (e:=fun _ => Plan.skip
    (plan label qs N (fun i => u i.succ) (k+1) h)) hg

private theorem skipped_step (label : Label G n) (qs : List (ConditionalMass.Query n))
    (N : ℕ) (u : Fin (N+1) → Tick n) (k : ℕ) (h : Bits G) (hg : ¬k < G) :
    plan label qs (N+1) u k h = Plan.skip (members:=column [] (u 0).2)
      (plan label qs N (fun i => u i.succ) (k+1) h) :=
  dite_eq_right (t:=branch label qs N u k h) (e:=fun _ => Plan.skip
    (plan label qs N (fun i => u i.succ) (k+1) h)) hg

private theorem plan_prefix (label : Label G n) (qs : List (ConditionalMass.Query n))
    (N M : ℕ) (u : Fin N → Tick n) (v : Fin M → Tick n) (hn : N ≤ M) (k : ℕ) (h : Bits G) :
    EvalClock.Prefix (plan label qs N u k h) (plan label qs M v k h) := by
  induction N generalizing M k h with
  | zero => exact .done _
  | succ N ih =>
    cases M with
    | zero => omega
    | succ M =>
      have bound : N ≤ M := by omega
      by_cases hg : k < G
      · rw [active_step _ _ _ _ _ _ hg,active_step _ _ _ _ _ _ hg]
        unfold branch
        split
        · exact .read (ih M _ _ bound _ _) (ih M _ _ bound _ _)
        · exact .skip (ih M _ _ bound _ _)
      · rw [skipped_step _ _ _ _ _ _ hg,skipped_step _ _ _ _ _ _ hg]
        exact .skip (ih M _ _ bound _ _)

def program (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G) (b m : ℕ) :
    EvalClock.Program n m (Z × ℕ) where
  first := plan label p.first (m*n) (gridTick n m) 0 (fun _ => false)
  second h :=
    let first := firstRead label p v b (readout (m*n) (gridTick n m) h)
    plan label (secondMenu p first) (m*n) (gridTick n m) 0 (fun _ => false)
  decode h r :=
    let first := firstRead label p v b (readout (m*n) (gridTick n m) h)
    lastRead label p v b first (readout (m*n) (gridTick n m) r)

theorem first_prefix (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G)
    (b : ℕ) {m M : ℕ} (hm : m ≤ M) :
    EvalClock.Prefix (program label p v b m).first (program label p v b M).first :=
  plan_prefix label _ _ _ _ _ (Nat.mul_le_mul_right _ hm) _ _

def clockBits (G : ℕ) (m : ℕ) (x : Fin n → Fin m → Bool) : Bits G := zeroExtend (matrixFlat n m x)

theorem clockBits_eq_embed (s m : ℕ) (x : Fin n → Fin m → Bool) :
    clockBits (s*n) m x = ExactHardInputs.embed n m s x := by
  funext j
  have hn : 0 < n := by
    by_contra! h
    have := j.isLt
    simp [Nat.eq_zero_of_le_zero h] at this
  have eq : j.val < m*n ↔ j.val / n < m := (Nat.div_lt_iff_lt_mul hn).symm
  by_cases h : j.val < m*n
  · simp [clockBits,zeroExtend,ExactHardInputs.embed,h,eq.mp h,ORClockPolicy.matrixFlat]
    rfl
  · simp [clockBits,zeroExtend,ExactHardInputs.embed,h,mt eq.mpr h]

private theorem input_eq (m : ℕ) (x : Fin n → Fin m → Bool) :
    EvalClockScan.raw (G:=G) (m*n) (gridTick n m) (EvalClock.fillMatrix x) = clockBits G m x := by
  unfold EvalClockScan.raw EvalClock.fillMatrix matrixSlots clockBits
  simp

/-- On every finite clock input the compiled program returns the original
scalar geometric mock's estimate and actual submitted total width. -/
theorem run_actual (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G)
    (b m : ℕ) (hm : m*n ≤ G) (hfirst : p.first.length ≤ b) (x : Fin n → Fin m → Bool) :
    EvalClock.run (program label p v b m) x =
      SqrtEvalPolicy.observe b p (hist label (firstOnly label (clockBits G m x)) v (SqrtEvalPolicy.encode b p) (2*b)) := by
  unfold EvalClock.run EvalClock.raw program
  simp only [readout_correct _ _ _ _ hm,input_eq]
  exact last_actual label _ p v b hfirst

theorem first_cost (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G)
    (b m : ℕ) (hm : m*n ≤ G) (x : (EvalClock.Clock n m).Bits) :
    hits (program label p v b m).first x ≤ 2*p.first.length + 3 := by
  change hits (plan label p.first _ (gridTick n m) 0 _) x ≤ _
  have := EvalClockScan.hit_bound label p.first _ (gridTick n m) hm x
  omega

def width (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G)
    (b m : ℕ) (h : (EvalClock.Clock n m).History) : ℕ :=
  (secondMenu p (firstRead label p v b (readout (m*n) (gridTick n m) h))).length

theorem second_cost (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G)
    (b m : ℕ) (hm : m*n ≤ G) (h : (EvalClock.Clock n m).History) (x : (EvalClock.Clock n m).Bits) :
    hits ((program label p v b m).second h) x ≤ 2*width label p v b m h + 3 := by
  simpa [program,width,Nat.mul_add] using EvalClockScan.hit_bound label
    (secondMenu p (firstRead label p v b (readout (m*n) (gridTick n m) h))) _ (gridTick n m) hm x

theorem width_is_cost (label : Label G n) (p : SqrtEvalPolicy.Policy n Z) (v : PivotReplay.Vec G)
    (b m : ℕ) (hm : m*n ≤ G) (hf : p.first.length ≤ b) (x : Fin n → Fin m → Bool) :
    width label p v b m (EvalClock.history (program label p v b m) x) =
      (EvalClock.run (program label p v b m) x).2 := by
  let a := firstOnly label (clockBits G m x)
  let e := SqrtEvalPolicy.encode b p
  let first := hist label a v e b
  let full := hist label a v e (2*b)
  rw [run_actual _ _ _ _ _ hm hf]
  unfold width EvalClock.history program
  simp only [readout_correct _ _ _ _ hm,input_eq,first_actual,secondMenu,List.length_append]
  change p.first.length + (p.second (SqrtEvalPolicy.firstHistory p first)).length =
    p.first.length + (p.second (SqrtEvalPolicy.firstHistory p full)).length
  have len : first.length = b := hist_length _ _ _ _ _
  obtain ⟨more,he⟩ := hist_extension label a v e (show b ≤ 2*b by omega)
  change full = more ++ first at he
  rw [he]
  simp [SqrtEvalPolicy.firstHistory,List.take_append_of_le_length (show p.first.length ≤ first.reverse.length by simp [len,hf])]

end
end EvalClockBridge
