import ConditionalTransfer

/-! A finite ordered clock may contain several potential rings for the same
public label. The first marked ring for a label supplies its point mass.
Projecting the slot oracle gives the unrestricted numerical oracle on labels. -/

namespace EvalSlotOracle

open PivotReplay ConditionalMass ConditionalCompile ConditionalTransfer

variable {m n : ℕ}

noncomputable section
open scoped Classical

abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Label (m n : ℕ) := Fin m → Fin n

def candidateSlots (label : Label m n) (x : Bits m) (j : Fin n) :=
  Finset.univ.filter (fun i => x i = true ∧ label i = j)

def representative (label : Label m n) (x : Bits m) (j : Fin n) : Option (Fin m) :=
  (candidateSlots label x j).min

theorem representative_data {label : Label m n} {x : Bits m} {i : Fin m} {j : Fin n}
    (h : representative label x j = some i) : x i = true ∧ label i = j :=
  (Finset.mem_filter.mp (Finset.mem_of_min h : i ∈ candidateSlots label x j)).2

def firstOnly (label : Label m n) (x : Bits m) (i : Fin m) : Bool :=
  decide (representative label x (label i) = some i)

def present (label : Label m n) (x : Bits m) (j : Fin n) : Bool :=
  (representative label x j).isSome

theorem present_iff (label : Label m n) (x : Bits m) (j : Fin n) :
    present label x j = true ↔ ∃ i, x i = true ∧ label i = j := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h
    exact ⟨i,representative_data hi⟩
  · rintro ⟨i,ha,hj⟩
    have hm : i ∈ candidateSlots label x j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hj⟩
    obtain ⟨k,hk⟩ := Finset.min_of_mem hm
    exact Option.isSome_iff_exists.mpr ⟨k,hk⟩

theorem firstOnly_iff (label : Label m n) (x : Bits m) (i : Fin m) :
    firstOnly label x i = true ↔ x i = true ∧
      ∀ k < i, label k = label i → x k ≠ true := by
  classical
  simp only [firstOnly,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(representative_data h).1,?_⟩
    intro k hk he hx
    have mem : k ∈ candidateSlots label x (label i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,he⟩
    exact hk.not_ge (Finset.min_le_of_eq mem h)
  · rintro ⟨hi,hprev⟩
    have mem : i ∈ candidateSlots label x (label i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,rfl⟩
    obtain ⟨k,hk⟩ := Finset.min_of_mem mem
    have le := Finset.min_le_of_eq mem hk
    have hd := representative_data (show representative label x (label i) = some k from hk)
    have eq : k = i := le_antisymm le (not_lt.mp (fun h => hprev k h hd.2 hd.1))
    exact eq ▸ hk

theorem earlier_first_of_repeat (label : Label m n) (x : Bits m) (j : Fin m) (hx : x j = true)
    (hj : firstOnly label x j ≠ true) :
    ∃ i < j, firstOnly label x i = true ∧ label i = label j := by
  have mem : j ∈ candidateSlots label x (label j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,rfl⟩
  obtain ⟨i,hi⟩ := Finset.min_of_mem mem
  have hh : representative label x (label j) = some i := hi
  have he := (representative_data hh).2
  have selected : firstOnly label x i = true := by simp [firstOnly,he,hh]
  refine ⟨i,lt_of_le_of_ne (Finset.min_le_of_eq mem hi) (fun eq => hj (eq ▸ selected)),selected,he⟩

def weights (label : Label m n) (x : Bits m) (w : Vec m) : Vec n :=
  fun j => (representative label x j).elim 0 w

def liftQuery (label : Label m n) (q : Query n) : Query m :=
  ⟨q.includeAnchor, Finset.univ.filter (fun i => label i ∈ q.pool)⟩

def mapName (label : Label m n) : Sample m → Sample n
  | .failure => .failure
  | .anchorPoint => .anchorPoint
  | .label i => .label (label i)

def mapReply (label : Label m n) (r : Reply m) : Reply n :=
  ⟨mapName label r.name, r.unconditionalMass, r.conditionalMass⟩

def liftPolicy (label : Label m n) (p : Policy n) : Policy m :=
  fun h => liftQuery label (p (h.map (mapReply label)))

/-- Each physical label contributes exactly once even if its clock rings repeatedly. -/
theorem sum_representatives (label : Label m n) (x : Bits m) (f : Fin m → ℝ) :
    ∑ j, (representative label x j).elim 0 f = ∑ i, if firstOnly label x i then f i else 0 := by
  classical
  have one (j : Fin n) : (representative label x j).elim 0 f =
      ∑ i, if representative label x j = some i then f i else 0 := by
    cases h : representative label x j with
    | none => simp
    | some i => simp
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (label i)]
  · simp [firstOnly]
  · intro j _ hj
    exact ite_eq_right (fun h => hj (representative_data h).2.symm)
  · simp

private theorem marked_projection (label : Label m n) (x : Bits m) (w : Vec m)
    (s : Finset (Fin n)) :
    markedSum (present label x) (weights label x w) s =
      markedSum (firstOnly label x) w (Finset.univ.filter (fun i => label i ∈ s)) := by
  let f (i : Fin m) := if label i ∈ s then w i else 0
  have term (j : Fin n) : (if j ∈ s then masked (present label x) (weights label x w) j else 0) =
      (representative label x j).elim 0 f := by
    cases h : representative label x j with
    | none => simp [masked,present,h]
    | some i => simp [masked,present,weights,h,f,(representative_data h).2]
  calc
    _ = ∑ j, if j ∈ s then masked (present label x) (weights label x w) j else 0 := by
      simp [markedSum]
    _ = ∑ j, (representative label x j).elim 0 f := Finset.sum_congr rfl (fun j _ => term j)
    _ = _ := by
      rw [sum_representatives]
      simp only [markedSum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      cases h : firstOnly label x i <;> simp [h,f,masked]

theorem anchor_projection (label : Label m n) (x : Bits m) (w : Vec m) :
    anchor (present label x) (weights label x w) = anchor (firstOnly label x) w := by
  simp [anchor,marked_projection]

theorem mass_projection (label : Label m n) (x : Bits m) (w : Vec m) (q : Query n) :
    mass (present label x) (weights label x w) q.includeAnchor q.pool =
    mass (firstOnly label x) w (liftQuery label q).includeAnchor (liftQuery label q).pool := by
  simp [mass,anchor_projection,marked_projection,liftQuery]; rfl

private theorem names_sum (k : ℕ) (g : Sample k → ℝ) :
    ∑ a ∈ names k, g a = g .failure + g .anchorPoint + ∑ i, g (.label i) := by
  have inj : Function.Injective (Sample.label (m:=k)) := fun _ _ h => Sample.label.inj h
  simp [names,Finset.sum_image inj.injOn, add_assoc]

/-- Pulling a physical query back to the slot universe preserves the whole
single-query law of its name and both exact masses, including probability-zero
queries, for every test function of a numerical response. -/
theorem one_query (label : Label m n) (x : Bits m) (w : Vec m) (q : Query n)
    (K : Reply n → ℝ) :
    ∑ a ∈ names n, prob (present label x) (weights label x w) q a *
      K (reported (present label x) (weights label x w) q a) =
    ∑ a ∈ names m, prob (firstOnly label x) w (liftQuery label q) a *
      K (mapReply label (reported (firstOnly label x) w (liftQuery label q) a)) := by
  classical
  rw [names_sum,names_sum]
  let d := mass (firstOnly label x) w (liftQuery label q).includeAnchor (liftQuery label q).pool
  have hd0 : mass (firstOnly label x) w (liftQuery label q).includeAnchor (liftQuery label q).pool = d := rfl
  have inpool (i : Fin m) : i ∈ (liftQuery label q).pool ↔ label i ∈ q.pool := by simp [liftQuery]
  by_cases hd : d = 0
  · simp [prob,reported,mapReply,mapName,sampledMass,mass_projection,hd0,hd]
  · let f (i : Fin m) :=
      (if label i ∈ q.pool then w i else 0) / d * K ⟨.label (label i), w i, w i / d⟩
    have pub (j : Fin n) : prob (present label x) (weights label x w) q (.label j) *
        K (reported (present label x) (weights label x w) q (.label j)) =
        (representative label x j).elim 0 f := by
      cases h : representative label x j with
      | none =>
        simp [prob,reported,sampledMass,mass_projection,show
          mass (firstOnly label x) w (liftQuery label q).includeAnchor (liftQuery label q).pool = d
          from rfl,hd,unnormalized,present,weights,masked,h]
      | some i =>
        simp [prob,reported,sampledMass,mass_projection,show
          mass (firstOnly label x) w (liftQuery label q).includeAnchor (liftQuery label q).pool = d
          from rfl,hd,unnormalized,present,weights,masked,h,f,(representative_data h).2]
    have ghost (i : Fin m) : prob (firstOnly label x) w (liftQuery label q) (.label i) *
        K (mapReply label (reported (firstOnly label x) w (liftQuery label q) (.label i))) =
        if firstOnly label x i then f i else 0 := by
      cases h : firstOnly label x i <;>
        simp [prob,reported,sampledMass,hd0,hd,unnormalized,mapReply,mapName,masked,h,f,inpool]
    simp_rw [pub,ghost]
    rw [sum_representatives]
    simp [prob,reported,unnormalized,sampledMass,mass_projection,mapReply,mapName,anchor_projection,
      liftQuery]; rfl

/-- Equality of genuine adaptive experiment probabilities after relabelling.
No restriction is imposed on the policy's use of the numbers in previous answers. -/
theorem true_project (label : Label m n) (x : Bits m) (w : Vec m) (p : Policy n)
    (E : List (Reply n) → Prop) [DecidablePred E] (t : ℕ) (hist : List (Reply m)) :
    trueEvent (present label x) (weights label x w) p E (hist.map (mapReply label)) t =
    trueEvent (firstOnly label x) w (liftPolicy label p) (fun h => E (h.map (mapReply label))) hist t := by
  induction t generalizing hist with
  | zero => rfl
  | succ t ih =>
    rw [trueEvent,trueEvent]
    rw [one_query label x w _ (fun reply =>
      trueEvent (present label x) (weights label x w) p E (reply :: hist.map (mapReply label)) t)]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (_ * ·) (ih (reported (firstOnly label x) w _ a :: hist))

/-- The actual public numerical oracle transfers on a single rational grid,
chosen before the policy, the test, the hidden marks and the slot-to-label map. -/
theorem public_oracle_simulation {m P : ℕ} (hP : 2 ≤ P) (t : ℕ) :
    ∃ D R : ℕ, 0 < D ∧ 4*m+1 < R ∧
      ∀ {n : ℕ} (label : Label m n) (x : Bits m) (p : Policy n)
        (E : List (Reply n) → Prop) [DecidablePred E],
      let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
      let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
      (∑ u ∈ B, trueEvent (present label x) (weights label x (W u)) p E [] t)*(P:ℝ) ≤
        ((B.filter (fun v => E ((mockTrace (firstOnly label x) (W v) (liftPolicy label p) t).map
          (mapReply label)))).card : ℝ)*P + (2*m+1)*B.card := by
  obtain ⟨D,R,hD,hR,comp⟩ := true_oracle_simulation (m:=m) hP t
  refine ⟨D,R,hD,hR,?_⟩
  intro n label x p E _
  have proj (w : Vec m) := true_project label x w p E t []
  simp only [List.map_nil] at proj
  simp_rw [proj]
  exact comp (firstOnly label x) (liftPolicy label p) (fun h => E (h.map (mapReply label)))

end
end EvalSlotOracle
