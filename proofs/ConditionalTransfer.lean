import ConditionalCompile

namespace ConditionalTransfer
open ConditionalMass ConditionalCompile PivotReplay
noncomputable section

def names (m : ℕ) : Finset (Sample m) :=
  insert .failure (insert .anchorPoint (Finset.univ.image .label))

private theorem mem_names {m : ℕ} (a : Sample m) : a∈names m := by
  cases a <;> simp [names]

def unnormalized {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) : Sample m → ℝ
  | .failure => 0
  | .anchorPoint => if q.includeAnchor then anchor x w else 0
  | .label i => if i∈q.pool then masked x w i else 0

private theorem total {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    ∑ a∈names m,unnormalized x w q a=mass x w q.includeAnchor q.pool := by
  have hi : Function.Injective (Sample.label (m:=m)) := fun _ _ h => Sample.label.inj h
  simp [names,Finset.sum_image hi.injOn,unnormalized,mass,markedSum]

private theorem canonical_weight {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    unnormalized x w q (trueCanonicalName x q)=sampledMass x w (trueCanonicalName x q) := by
  cases h : q.includeAnchor with
  | true => simp [trueCanonicalName,h,unnormalized,sampledMass]
  | false =>
    simp only [trueCanonicalName,h,Bool.false_eq_true,↓reduceIte]
    cases hj : (available x q.pool).min with
    | top => rfl
    | coe j =>
      have hm := Finset.mem_filter.mp (show j∈available x q.pool from Finset.mem_of_min hj)
      simp [unnormalized,sampledMass,hm.1,hm.2,masked]

def prob {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) (a : Sample m) : ℝ :=
  if mass x w q.includeAnchor q.pool=0 then (if a=.failure then 1 else 0)
  else unnormalized x w q a/mass x w q.includeAnchor q.pool

/-- The conditional oracle distribution includes its empty-query failure. -/
theorem prob_sum {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    ∑ a∈names m,prob x w q a=1 := by
  unfold prob
  split
  · simp [mem_names]
  · rename_i h; rw [←Finset.sum_div,total,div_self h]

private theorem prob_pos {m : ℕ} {κ : ℝ} (hκ : 0<κ) (hκ1 : κ≤1) (hs : 4*m*κ≤1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (MassSimulation.geom κ))
    (q : Query m) (a : Sample m) : 0≤prob x w q a := by
  have hp (s : Query m) := nonnegative_mass hκ.le hκ1 hs x w hw s
  unfold prob
  split
  · split <;> norm_num
  · apply div_nonneg _ (hp q)
    cases a with
    | failure => simp [unnormalized]
    | anchorPoint =>
      have hh := hp ⟨true,∅⟩
      simp [mass,markedSum] at hh
      simp only [unnormalized]; split <;> simp_all
    | label i =>
      have hh := hp ⟨false,{i}⟩
      simp [mass,markedSum] at hh
      simp only [unnormalized]; split <;> simp_all

private theorem prob_canonical {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    prob x w q (trueCanonicalName x q)=probabilityCanonical x w q := by
  simp only [prob,probabilityCanonical,canonical_weight]

def reported {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) (a : Sample m) : Reply m :=
  ⟨a,sampledMass x w a,sampledMass x w a/mass x w q.includeAnchor q.pool⟩

/-- True event probability obtained by summing the exact conditional law for
every possible returned label, including the zero-pool failure convention. -/
def trueEvent {m : ℕ} (x : Fin m → Bool) (w : Vec m) (policy : Policy m)
    (event : List (Reply m) → Prop) [DecidablePred event] (hist : List (Reply m)) : ℕ → ℝ
  | 0 => if event hist then 1 else 0
  | t+1 => let q := policy hist
           ∑ a∈names m,prob x w q a * trueEvent x w policy event (reported x w q a :: hist) t

private theorem event_le_one {m : ℕ} {κ : ℝ} (hκ : 0<κ) (hκ1 : κ≤1) (hs : 4*m*κ≤1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (MassSimulation.geom κ))
    (policy : Policy m) (event : List (Reply m) → Prop) [DecidablePred event] (hist : List (Reply m)) (t : ℕ) :
    trueEvent x w policy event hist t≤1 := by
  induction t generalizing hist with
  | zero => simp [trueEvent]; split <;> norm_num
  | succ t ih =>
    rw [trueEvent,←prob_sum x w (policy hist)]
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_of_le_one_right (prob_pos hκ hκ1 hs x w hw _ _) (ih _)

theorem event_mono {m : ℕ} {κ : ℝ} (hκ : 0<κ) (hκ1 : κ≤1) (hs : 4*m*κ≤1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (MassSimulation.geom κ))
    (policy : Policy m) (E F : List (Reply m) → Prop) [DecidablePred E] [DecidablePred F]
    (imp : ∀ h,E h → F h) (hist : List (Reply m)) (t : ℕ) :
    trueEvent x w policy E hist t ≤ trueEvent x w policy F hist t := by
  induction t generalizing hist with
  | zero =>
    by_cases h : E hist
    · simp [trueEvent,h,imp _ h]
    · simp [trueEvent,h]; split <;> norm_num
  | succ t ih =>
    simp only [trueEvent]
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (ih _) (prob_pos hκ hκ1 hs x w hw _ _)

def next {m : ℕ} (x : Fin m → Bool) (w : Vec m) (policy : Policy m) (hist : List (Reply m)) :=
  canonicalReply x w (policy hist) :: hist

private theorem iter_trace {m : ℕ} (x : Fin m → Bool) (w : Vec m) (policy : Policy m) (t : ℕ) :
    (next x w policy)^[t] [] = canonicalTrace x w policy t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih]; rfl

/-- Pointwise comparison for the genuine adaptive oracle (both reported
masses and the sampled name are available to subsequent query decisions). -/
theorem true_canonical {m : ℕ} {κ : ℝ} (hκ : 0<κ) (hκ1 : κ≤1) (hs : 4*m*κ≤1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (MassSimulation.geom κ))
    (policy : Policy m) (event : List (Reply m) → Prop) [DecidablePred event] (t : ℕ) :
    trueEvent x w policy event [] t ≤ (if event (canonicalTrace x w policy t) then 1 else 0)+t*(4*m*κ) := by
  classical
  let e := 4*(m:ℝ)*κ
  have he : 0≤e := by unfold e; positivity
  have comp (h : List (Reply m)) (l : ℕ) (bad : ¬event ((next x w policy)^[l] h)) :
      trueEvent x w policy event h l≤l*e := by
    induction l generalizing h with
    | zero =>
      change ¬event h at bad
      simp [trueEvent,bad]
    | succ l ih =>
      let q := policy h
      let a := trueCanonicalName x q
      let p := prob x w q a
      have hnext : reported x w q a :: h = next x w policy h := rfl
      have hrec : trueEvent x w policy event (reported x w q a :: h) l≤l*e := by
        apply ih
        simpa [hnext,Function.iterate_succ_apply] using bad
      let others := (names m).erase a
      have hoff : ∑ b∈others,prob x w q b * trueEvent x w policy event (reported x w q b::h) l ≤
          ∑ b∈others,prob x w q b := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_of_le_one_right (prob_pos hκ hκ1 hs x w hw _ _) (event_le_one hκ hκ1 hs x w hw _ _ _ _)
      have hsum : (∑ b∈others,prob x w q b)+p=1 := by change (∑ b∈(names m).erase a,prob x w q b)+prob x w q a=1; rw [Finset.sum_erase_add _ _ (mem_names a),prob_sum]
      have hp0 : 0≤p := prob_pos hκ hκ1 hs x w hw _ _
      have hp1 : p≤1 := by linarith [Finset.sum_nonneg (s:=others) (fun b _ => prob_pos hκ hκ1 hs x w hw q b)]
      have hp : 1-e≤p := (single_query_agrees hκ hκ1 hs x w hw q).trans_eq (prob_canonical x w q).symm
      rw [trueEvent,←Finset.sum_erase_add _ _ (mem_names a)]
      change _ + p * trueEvent x w policy event (reported x w q a :: h) l ≤ _
      have hm := mul_le_mul_of_nonneg_left hrec hp0
      have ht := mul_le_mul_of_nonneg_right hp1 (show 0≤(l:ℝ)*e by positivity)
      push_cast
      linarith
  by_cases hh : event (canonicalTrace x w policy t)
  · simp only [hh,↓reduceIte]
    linarith [event_le_one hκ hκ1 hs x w hw policy event [] t,show 0≤(t:ℝ)*e by positivity]
  · simp only [hh,↓reduceIte,zero_add]
    exact comp [] t (by rwa [iter_trace])

/-- Genuine COND-EVAL transfer on a finite rational family independent of
all support inputs, adaptive protocol choices, and final transcript events.
Division by P and by box size gives event error at most (2m+1)/P. -/
theorem true_oracle_simulation {m P : ℕ} (hP : 2≤P) (t : ℕ) :
    ∃ D R : ℕ, 0<D ∧ 4*m+1<R ∧ ∀ (x : Fin m → Bool) (policy : Policy m)
      (event : List (Reply m) → Prop) [DecidablePred event],
      let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
      let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
      (∑ u∈B,trueEvent x (W u) policy event [] t)*(P:ℝ) ≤
        ((B.filter (fun v => event (mockTrace x (W v) policy t))).card:ℝ)*P + (2*m+1)*B.card := by
  classical
  obtain ⟨D,R,hD,hR,hcomp⟩ := conditional_event (m:=m) hP t (4*m*t*P+4*m+1)
  have hr : 0<R := by omega
  have hp : 0<P := by omega
  have hr' : 0<(R:ℝ) := by exact_mod_cast hr
  have hR' : 4*(m:ℝ)*t*P+4*m+1<R := by exact_mod_cast hR
  have hR1 : (1:ℝ)≤R := by exact_mod_cast hr
  let e := 4*(m:ℝ)*(R:ℝ)⁻¹
  have hs : e≤1 := by
    change 4*(m:ℝ)*(R:ℝ)⁻¹ ≤ 1
    rw [←div_eq_mul_inv]
    apply (div_le_one hr').mpr
    linarith [show 0≤4*(m:ℝ)*t*P by positivity]
  have he : (t:ℝ)*e*P ≤1 := by
    calc
      _ = (4*(m:ℝ)*t*P)/R := by unfold e; ring
      _ ≤ 1 := (div_le_one hr').mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  refine ⟨D,R,hD,by omega,?_⟩
  intro x policy event inst
  let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
  let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
  let C := B.filter (fun u => event (canonicalTrace x (W u) policy t))
  let S := B.filter (fun v => event (mockTrace x (W v) policy t))
  have hcanon : C.card*P≤S.card*P+2*m*B.card := hcomp x policy event
  have hmass (u : Fin m → ℤ) (hu : u∈B) := true_canonical (inv_pos.mpr hr') ((inv_le_one₀ hr').mpr hR1) hs x (W u)
    (RationalMass.weights_in_box hD hr hp u hu) policy event t
  have hsum : ∑ u∈B,trueEvent x (W u) policy event [] t ≤ (C.card:ℝ)+B.card*(t*e) := by
    calc
      _ ≤ ∑ u∈B,((if event (canonicalTrace x (W u) policy t) then (1:ℝ) else 0)+t*e) := Finset.sum_le_sum hmass
      _ = _ := by simp [C,Finset.sum_add_distrib,Finset.sum_boole]
  have hcreal : (C.card:ℝ)*P≤(S.card:ℝ)*P+2*m*B.card := by exact_mod_cast hcanon
  have hl := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α:=ℝ) P)
  have herr := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) B.card)
  change (∑ u∈B,trueEvent x (W u) policy event [] t)*(P:ℝ) ≤ (S.card:ℝ)*P + (2*m+1)*B.card
  nlinarith

end
end ConditionalTransfer
