import SqrtEvalPrefix
import SqrtEvalScan
import SqrtProduct

/-! One shared master experiment evaluates every numerical cutoff. For a
fixed successful first scan, construct a second scan only for each distinct
first record. Refusing an over-budget branch returns the upper sentinel. -/
namespace SqrtEvalMaster

open SqrtProbe SqrtEvalPrefix EvalRepeatedScan EvalSlotOracle SqrtEvalScan
noncomputable section
open scoped Classical

variable {m : ℕ}

private def gather {ι : Type} [DecidableEq ι] (get : ι → Probe m (ℕ → ℝ)) :
    List ι → Probe m (ι → ℕ → ℝ)
  | [] => .pure (fun _ _ => 0)
  | j::js => bind (get j) fun f =>
      bind (gather get js) fun g => .pure (Function.update g j f)

private theorem gather_get {ι : Type} [DecidableEq ι] (get : ι → Probe m (ℕ → ℝ)) (js : List ι)
    (x : Bits m) (i : ι) (hi : i ∈ js) : run (gather get js) x i = run (get i) x := by
  induction js with
  | nil => simp at hi
  | cons j js ih =>
    simp only [gather,bind_run]
    change Function.update _ j _ i = _
    by_cases h : i = j
    · subst i; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact ih (List.mem_cons.mp hi |>.resolve_left h)

private theorem gather_budget {ι : Type} [DecidableEq ι] (get : ι → Probe m (ℕ → ℝ)) (js : List ι)
    (x : Bits m) (B : ℕ) (bound : ∀ i, hits (get i) x ≤ B) :
    hits (gather get js) x ≤ js.length*B := by
  induction js with
  | nil => simp [gather,hits]
  | cons j js ih =>
    simp only [gather,bind_hits,hits,Nat.add_zero,List.length_cons,Nat.succ_mul]
    have := bound j
    omega

private def second (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ) (r : Bits m) :
    Probe m (ℕ → ℝ) :=
  if c < (menuFor p v b r).length then .pure (fun _ => 2*(m:ℝ)+3)
  else bind (scanTree (menuFor p v b r)) fun last =>
    .pure (fun k => (EvalPolicyReplay.lastRead id p v b (first p v b r) (truncate k last)).1)

private theorem second_budget (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ)
    (r x : Bits m) : hits (second p v b c r) x ≤ 2*c+3 := by
  unfold second; split_ifs
  · simp [hits]
  · simp only [bind_hits,hits,Nat.add_zero]
    have bound := scan_hits (menuFor p v b r) x
    omega

def probe (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ) :
    Probe m (ℕ → ℝ) :=
  if c < p.first.length then .pure (fun _ => 2*(m:ℝ)+3)
  else bind (scanTree p.first) fun a =>
    bind (gather (second p v b c) (records a).toList) fun outputs =>
      .pure (fun k => outputs (truncate k a) k)

def clipped (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ)
    (x : Bits m) (k : ℕ) :=
  let z := SqrtEvalGrid.result b p (truncate k x) v
  if c < z.2 then 2*(m:ℝ)+3 else z.1

theorem probe_correct (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ)
    (hb : p.first.length ≤ b) (x : Bits m) : run (probe p v b c) x = clipped p v b c x := by
  funext k
  let y := truncate k x
  let a := EvalPolicyReplay.scan id p.first x
  let r := truncate k a
  have hr : r = EvalPolicyReplay.scan id p.first y := (scan_truncate p.first x k).symm
  have width : (menuFor p v b r).length = (SqrtEvalGrid.result b p y v).2 := hr ▸ width_true p v b hb y
  by_cases overflow : c < p.first.length
  · have too : c < (SqrtEvalGrid.result b p y v).2 := by
      rw [←width]; change c < (p.first ++ _).length; simp; omega
    simp [probe,clipped,overflow,run,show c < (SqrtEvalGrid.result b p (truncate k x) v).2 from too]
  · simp only [probe,overflow,↓reduceIte,bind_run,scan_run,run]
    have u := gather_get (second p v b c) (records a).toList x r
      (Finset.mem_toList.mpr (mem_records a k))
    change run (gather (second p v b c) (records a).toList) x r k = _
    rw [u]
    change _ = if c < (SqrtEvalGrid.result b p y v).2 then _ else _
    by_cases high : c < (menuFor p v b r).length
    · simp [second,high,run,←width]
    · simp only [second,high,↓reduceIte,bind_run,scan_run,run,←width]
      rw [←scan_truncate,hr]
      exact congrArg Prod.fst (final_true p v b hb y)

theorem probe_budget (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ)
    (x : Bits m) : hits (probe p v b c) x ≤ 32*(c+1)^2 := by
  unfold probe; split_ifs with h
  · simp [hits]
  · let a := run (scanTree p.first) x
    have length : (records a).toList.length ≤ (2*c+3)+1 := by
      rw [Finset.length_toList]
      have cnt := scan_count p.first x
      exact (card_records a).trans (by dsimp [a]; omega)
    simp only [bind_hits,hits,Nat.add_zero]
    have bound := gather_budget (second p v b c) (records a).toList x (2*c+3) (fun r => second_budget p v b c r x)
    have firstBudget := scan_hits p.first x
    change hits (scanTree p.first) x + hits (gather _ (records a).toList) x ≤ _
    have z := Nat.mul_le_mul_right (2*c+3) length
    nlinarith only [z,bound,firstBudget,Nat.le_of_not_gt h]

/-- Every cutoff is evaluated on one actual product input, with cached
coordinates shared between all potential second designs. -/
theorem master (p : SqrtEvalPolicy.Policy m ℝ) (v : PivotReplay.Vec m) (b c : ℕ)
    (hb : p.first.length ≤ b) :
    ∃ t : SqrtBand.Tree (ℕ → ℝ), SqrtBand.Within t (32*(c+1)^2) ∧
      ∀ (rates : ℕ → ℝ) (f : (ℕ → ℝ) → ℝ), SqrtBand.mean rates f t =
        SqrtProduct.avg rates (List.range m) (fun _ => false)
          (fun x => f (clipped p v b c (fun i => x i.val))) := by
  let t := probe p v b c
  refine ⟨compile t,compile_within t (probe_budget p v b c),?_⟩
  intro rates f
  rw [←SqrtProduct.deferred _ rates f _ List.nodup_range (compile_fresh t) (fun _ => false)]
  simp_rw [compile_actual,t,probe_correct p v b c hb]

end
end SqrtEvalMaster
