import SqrtProbe
import EvalClockScan

/-! The numerical chronological EVAL scan as a coordinate-probe procedure.
The same input coordinate map is shared by every invocation in a master. -/
namespace SqrtEvalScan
open ORDiscovery EvalPlan ORClockPolicy EvalClockScan SqrtProbe
variable {m : ℕ} {ι : Type*}

@[reducible] def Coordinates (m : ℕ) : Slots ι → Type
  | .nil => PUnit
  | .step _ s => Fin m × Coordinates m s

def assignment (s : Slots ι) (ids : Coordinates m s) (x : Fin m → Bool) : s.Bits :=
  match s,ids with
  | .nil,_ => PUnit.unit
  | .step _ t,(i,is) => (x i,assignment t is x)

def historyProbe {s : Slots ι} : (p : Plan s) → Coordinates m s → Probe m s.History
  | .done,_ => .pure PUnit.unit
  | .skip t,(_,is) => bind (historyProbe t is) (fun h => .pure (none,h))
  | .read z o,(i,is) => .read i
      (bind (historyProbe z is) (fun h => .pure (some false,h)))
      (bind (historyProbe o is) (fun h => .pure (some true,h)))

private theorem observed {s : Slots ι} (p : Plan s) (ids : Coordinates m s) (x : Fin m → Bool) :
    run (historyProbe p ids) x = trace p (assignment s ids x) := by
  induction p with
  | done => rfl
  | skip t ih => obtain ⟨i,is⟩ := ids; simp [historyProbe,assignment,trace,bind_run,run,ih]
  | read z o iz io => obtain ⟨i,is⟩ := ids; cases h : x i <;> simp [historyProbe,assignment,trace,bind_run,run,h,iz,io]

private theorem charged {s : Slots ι} (p : Plan s) (ids : Coordinates m s) (x : Fin m → Bool) :
    SqrtProbe.hits (historyProbe p ids) x = EvalPlan.hits p (assignment s ids x) := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨i,is⟩ := ids
    simp [historyProbe,assignment,trace,SqrtProbe.hits,EvalPlan.hits,Slots.wins,ih]
  | read z o iz io =>
    obtain ⟨i,is⟩ := ids
    cases h : x i <;> simp [historyProbe,assignment,trace,SqrtProbe.hits,EvalPlan.hits,Slots.wins,h,iz,io]

def coordinates : (N : ℕ) → (u : Fin N → Tick m) → Coordinates m (Shape N u)
  | 0,_ => PUnit.unit
  | N+1,u => ((u 0).2,coordinates N (fun i => u i.succ))

private theorem assigned (N : ℕ) (u : Fin N → Tick m) (x : Fin m → Bool) :
    assignment (Shape N u) (coordinates N u) x = fill [] N u (fun i => x (u i).2) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change (x (u 0).2,_) = (x (u 0).2,_)
    exact congrArg (fun z => (x (u 0).2,z)) (ih (fun i => u i.succ))

def tick (m : ℕ) (i : Fin m) : Tick m := (0,i)

noncomputable def scanTree (qs : List (ConditionalMass.Query m)) : Probe m (Fin m → Bool) :=
  let u := tick m
  bind (historyProbe (plan (id : Fin m → Fin m) qs m u 0 (fun _ => false)) (coordinates m u))
    (fun h => .pure (readout m u h))

theorem scan_run (qs : List (ConditionalMass.Query m)) (x : Fin m → Bool) :
    run (scanTree qs) x = EvalPolicyReplay.scan id qs x := by
  unfold scanTree
  rw [bind_run,observed]
  change readout _ _ (trace _ (assignment _ _ x)) = _
  rw [assigned,readout_correct _ _ _ _ le_rfl]
  apply congrArg (EvalPolicyReplay.scan id qs)
  funext i
  simp [EvalClockScan.raw,zeroExtend,tick,i.isLt]

theorem scan_hits (qs : List (ConditionalMass.Query m)) (x : Fin m → Bool) :
    SqrtProbe.hits (scanTree qs) x ≤ 2*qs.length+3 := by
  unfold scanTree
  rw [bind_hits]
  simp only [SqrtProbe.hits,Nat.add_zero,charged]
  have H := EvalClockScan.hit_bound (id : Fin m → Fin m) qs m (tick m) le_rfl
    (assignment _ (coordinates m (tick m)) x)
  omega

theorem scan_count (qs : List (ConditionalMass.Query m)) (x : Fin m → Bool) :
    (Finset.univ.filter (fun i => run (scanTree qs) x i = true)).card ≤ 2*qs.length+3 := by
  classical
  simp_rw [scan_run]
  let menu := EvalPolicyReplay.menu qs
  have H := EvalBatchReplay.public_hit_bound (id : Fin m → Fin m) menu x
  have eq : Finset.univ.filter (fun i => EvalPolicyReplay.scan id qs x i = true) =
      Finset.univ.filter (fun i => x i = true ∧ EvalRepeatedScan.inspect
        (id : Fin m → Fin m) (EvalBatchReplay.columns menu) x (EvalBatchReplay.pools menu) i) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,EvalPolicyReplay.scan,EvalRepeatedScan.scan_exact,
      EvalRepeatedScan.recorded,EvalWitnessScan.prune,EvalRepeatedScan.hit_iff_selected,menu]
  rw [eq]
  omega

end SqrtEvalScan
