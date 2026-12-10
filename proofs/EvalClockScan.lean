import EvalPlan
import EvalPolicyReplay
import ORClockGrid

/-! Compile the chronological numerical mask scanner to a finite adaptive clock
plan. All anchors share one global slot numbering and one set of virtual weights. -/

namespace EvalClockScan

open ORDiscovery EvalPlan EvalSlotOracle EvalRepeatedScan
open EvalBatchReplay (columns pools)
open EvalPolicyReplay (menu)

variable {G n : ℕ}

noncomputable section
open scoped Classical

abbrev Shape (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) :=
  ORClockPolicy.design [] (ORClockPolicy.scheduled N tick)

def ask (label : Label G n) (qs : List (ConditionalMass.Query n)) (h : Bits G) (i : Fin G) :=
  inspect label (columns (menu qs)) h (pools (menu qs)) i

def plan (label : Label G n) (qs : List (ConditionalMass.Query n)) :
    (N : ℕ) → (tick : Fin N → ORClockPolicy.Tick n) → ℕ → Bits G → Plan (Shape N tick)
  | 0, _, _, _ => .done
  | N+1, tick, k, h =>
    let next := plan label qs N (fun i => tick i.succ) (k+1)
    if hk : k < G then
      let i : Fin G := ⟨k,hk⟩
      if ask label qs h i then .read (next h) (next (Function.update h i true))
      else .skip (next h)
    else .skip (next h)

def number (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) (h : (Shape N tick).History) :
    Fin N → Bool := match N with
  | 0 => fun i => i.elim0
  | N+1 => Fin.cons (decide (h.1 = some true)) (number N (fun i => tick i.succ) h.2)

private theorem wins_number (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n)
    (h : (Shape N tick).History) :
    Slots.wins (Shape N tick) h = (Finset.univ.filter (fun i => number N tick h i = true)).card := by
  rw [Finset.card_filter]
  induction N with
  | zero => simp [Shape,ORClockPolicy.scheduled,ORClockPolicy.design,Slots.wins]
  | succ N ih =>
    obtain ⟨d,h⟩ := h
    change (if d = some true then 1 else 0) + _ = _
    rw [ih,Fin.sum_univ_succ]
    simp [number]

/-- Restrict or extend an array by zero using one common universe of slots. -/
def zeroExtend {N : ℕ} (y : Bits N) : Bits G := fun i =>
  if h : i.val < N then y ⟨i.val,h⟩ else false

def readout (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) (h : (Shape N tick).History) : Bits G :=
  zeroExtend (number N tick h)

def raw (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) (x : (Shape N tick).Bits) : Bits G :=
  zeroExtend ((ORClockPolicy.fill [] N tick).symm x)

def load (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) (k : ℕ) (x : Bits G) : (Shape N tick).Bits :=
  ORClockPolicy.fill [] N tick (fun i => if hi : k+i.val < G then x ⟨k+i.val,hi⟩ else false)

private theorem step_state (label : Label G n) (qs : List (ConditionalMass.Query n)) (x : Bits G)
    (k : ℕ) (hk : k < G) :
    let sc := EvalRepeatedScan.scan label (columns (menu qs)) (pools (menu qs)) x
    let i : Fin G := ⟨k,hk⟩
    sc (k+1) = if ask label qs (sc k) i ∧ x i = true then Function.update (sc k) i true else sc k := by
  dsimp only
  let i : Fin G := ⟨k,hk⟩
  let sc := EvalRepeatedScan.scan label (columns (menu qs)) (pools (menu qs)) x
  have hz : sc k i = false := by simp [sc,scan_prefix,i]
  unfold ask
  rw [EvalRepeatedScan.scan,dite_eq_left hk]
  by_cases accept : inspect label (columns (menu qs)) (sc k) (pools (menu qs)) i
  · cases b : x i
    · simp [i,sc] at accept hz b
      simp [accept,b,←hz,Function.update_eq_self]
    · simp [i,sc] at accept b
      simp [accept,b]
  · simp [i,sc] at accept
    simp [accept]

private theorem observed (label : Label G n) (qs : List (ConditionalMass.Query n)) (x : Bits G)
    (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) (k : ℕ) (bound : k+N ≤ G) :
    let sc := EvalRepeatedScan.scan label (columns (menu qs)) (pools (menu qs)) x
    ∀ j : Fin N, number N tick (trace (plan label qs N tick k (sc k)) (load N tick k x)) j =
      recorded label (columns (menu qs)) x (pools (menu qs)) ⟨k+j.val, by omega⟩ := by
  induction N generalizing k with
  | zero => exact fun j => j.elim0
  | succ N ih =>
    dsimp only
    let i : Fin G := ⟨k,by omega⟩
    let sc := EvalRepeatedScan.scan label (columns (menu qs)) (pools (menu qs)) x
    let h := sc k
    let next := plan label qs N (fun j => tick j.succ) (k+1)
    let rest := load N (fun j => tick j.succ) (k+1) x
    have hload : load (N+1) tick k x = (x i,rest) := by
      change ((if h : k+0<G then x ⟨k+0,h⟩ else false),_) = _
      apply Prod.ext
      · simp [i,show k<G by omega]
      · apply congrArg (ORClockPolicy.fill [] N (fun j => tick j.succ))
        funext j
        have h1 : k+j.succ.val<G := by have := j.isLt; simp [Fin.val_succ]; omega
        have h2 : (k+1)+j.val<G := by have := j.isLt; omega
        simp only [dite_eq_left h1,dite_eq_left h2]
        exact congrArg x (Fin.ext (by simp [Fin.val_succ]; omega))
    have old (u : Fin G) (hu : u < i) : h u = recorded label (columns (menu qs)) x (pools (menu qs)) u := by
      simpa [h,sc,show u.val < k from hu] using scan_prefix label (columns (menu qs)) (pools (menu qs)) x k u
    have he : ask label qs h i ↔ inspect label (columns (menu qs)) x (pools (menu qs)) i :=
      (inspect_past _ _ _ old).trans (inspect_recorded _ _ _ _ _)
    have hbit : (x i = true ∧ ask label qs h i) ↔ recorded label (columns (menu qs)) x (pools (menu qs)) i = true :=
      (and_congr Iff.rfl he).trans (hit_iff_selected _ _ _ _ _)
    have hn := step_state label qs x k i.isLt
    change sc (k+1) = if ask label qs h i ∧ x i = true then Function.update h i true else h at hn
    have restOK := ih (fun j => tick j.succ) (k+1) (by omega)
    rw [hload]
    have unroll : plan label qs (N+1) tick k h =
        (if ask label qs h i then Plan.read (members:=ORClockPolicy.column [] (tick 0).2)
          (next h) (next (Function.update h i true)) else Plan.skip (next h)) := by
      exact dite_eq_left (c:=k<G) (t:=fun hk =>
        if ask label qs h ⟨k,hk⟩ then Plan.read (members:=ORClockPolicy.column [] (tick 0).2)
          (next h) (next (Function.update h ⟨k,hk⟩ true)) else Plan.skip (next h))
        (e:=fun _ => Plan.skip (next h)) (by omega)
    change ∀ j : Fin (N+1), number (N+1) tick (trace (plan label qs (N+1) tick k h) (x i,rest)) j = _
    rw [unroll]
    intro j
    refine Fin.cases ?_ (fun u => ?_) j
    · by_cases ha : ask label qs h i <;> cases b : x i <;>
        simp_all [number,trace,i,sc,h]
    · have ru := restOK u
      change number N (fun j => tick j.succ) (trace (next (sc (k+1))) rest) u = _ at ru
      by_cases ha : ask label qs h i <;> cases b : x i <;>
        simp only [ha,b,↓reduceIte,true_and,false_and,Bool.false_eq_true,
          trace,number,Fin.cons_succ] at hn ⊢ <;>
        simpa [hn,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ru

theorem readout_correct (label : Label G n) (qs : List (ConditionalMass.Query n))
    (N : ℕ) (tick : Fin N → ORClockPolicy.Tick n) (hN : N ≤ G) (y : (Shape N tick).Bits) :
    readout N tick (trace (plan label qs N tick 0 (fun _ => false)) y) =
      EvalPolicyReplay.scan label qs (raw N tick y) := by
  let x : Bits G := raw N tick y
  have loadEq : load N tick 0 x = y := by
    unfold load
    rw [← (ORClockPolicy.fill [] N tick).apply_symm_apply y]
    apply congrArg (ORClockPolicy.fill [] N tick)
    funext j
    simp [x,raw,zeroExtend,show j.val<G by omega]
  funext j
  rw [EvalPolicyReplay.scan,scan_exact]
  by_cases hj : j.val < N
  · have eq := observed label qs x N tick 0 (by omega) ⟨j.val,hj⟩
    simpa [readout,zeroExtend,hj,loadEq,EvalRepeatedScan.scan] using eq
  · have hz : x j = false := by simp [x,raw,zeroExtend,hj]
    have hn : recorded label (columns (menu qs)) x (pools (menu qs)) j ≠ true :=
      fun h => by have := ((hit_iff_selected _ _ _ _ _).mpr h).1; simp [hz] at this
    simp [readout,zeroExtend,hj,x,Bool.eq_false_of_not_eq_true hn]

theorem hit_bound (label : Label G n) (qs : List (ConditionalMass.Query n)) (N : ℕ)
    (tick : Fin N → ORClockPolicy.Tick n) (hN : N ≤ G) (y : (Shape N tick).Bits) :
    hits (plan label qs N tick 0 (fun _ => false)) y ≤ 2*(qs.length+1)+1 := by
  let h := trace (plan label qs N tick 0 (fun _ => false)) y
  let x : Bits G := raw N tick y
  change Slots.wins _ h ≤ _
  rw [wins_number]
  let src := Finset.univ.filter (fun i => number N tick h i = true)
  let dst := Finset.univ.filter (fun i => EvalPolicyReplay.scan label qs x i = true)
  have sub : src.card ≤ dst.card := by
    refine Finset.card_le_card_of_injOn (Fin.castLE hN) (fun i hi => ?_) (Fin.castLE_injective _).injOn
    have hh := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [←readout_correct label qs N tick hN y]
    simpa [readout,zeroExtend, h,i.isLt] using hh.2
  have bound := EvalBatchReplay.public_hit_bound label (menu qs) x
  have eq : dst = Finset.univ.filter (fun i => x i = true ∧
      inspect label (columns (menu qs)) x (pools (menu qs)) i) := by
    ext i
    simp only [dst,Finset.mem_filter,Finset.mem_univ,true_and,EvalPolicyReplay.scan,scan_exact,
      recorded,EvalWitnessScan.prune,hit_iff_selected]
  exact sub.trans (eq ▸ bound)

end
end EvalClockScan
