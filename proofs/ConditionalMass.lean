import MassSimulation

namespace ConditionalMass

open PivotReplay MassSimulation

noncomputable section

def markedSum {m : Nat} (x : Fin m → Bool) (w : Vec m) (S : Finset (Fin m)) :=
  ∑ i ∈ S, masked x w i

def anchor {m : Nat} (x : Fin m → Bool) (w : Vec m) := 1-markedSum x w Finset.univ

def mass {m : Nat} (x : Fin m → Bool) (w : Vec m) (includeAnchor : Bool) (S : Finset (Fin m)) :=
  (if includeAnchor then anchor x w else 0)+markedSum x w S

def available {m : Nat} (x : Fin m → Bool) (S : Finset (Fin m)) := S.filter (fun i => x i=true)

def canonicalMass {m : Nat} (x : Fin m → Bool) (w : Vec m) (includeAnchor : Bool) (S : Finset (Fin m)) :=
  if includeAnchor then anchor x w else
    match (available x S).min with
    | none => 0
    | some j => w j

def row {m : Nat} (includeAnchor : Bool) (S : Finset (Fin m)) : Vec m := fun i =>
  (if i∈S then 1 else 0) - (if includeAnchor then 1 else 0)

private theorem subset_dot {m : Nat} (x : Fin m → Bool) (w : Vec m) (S : Finset (Fin m)) :
    ∑ i : Fin m, (if i∈S then (1:ℝ) else 0) * masked x w i = markedSum x w S := by
  simp [markedSum,ite_mul]

/-- Every actual subset probability, including the normalization anchor,
is an affine signed-indicator measurement. A returned point probability
is the special case of a singleton subset. -/
theorem signed_row {m : Nat} (x : Fin m → Bool) (w : Vec m) (a : Bool) (S : Finset (Fin m)) :
    mass x w a S = (if a then 1 else 0) + dot (row a S) (masked x w) := by
  have he := subset_dot x w S
  cases a <;> simp [mass,anchor,row,dot,sub_mul,Finset.sum_sub_distrib,markedSum] at *; linarith

theorem normalized {m : Nat} (x : Fin m → Bool) (w : Vec m) : mass x w true Finset.univ = 1 := by
  simp [mass,anchor]

private theorem marked_bounds {m : Nat} {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : Fin m → Bool)
    (w : Vec m) (hw : w∈GeometricWeights.box (geom κ)) (i : Fin m) :
    0 ≤ masked x w i ∧ masked x w i ≤ 2*κ := by
  have hn : 0 ≤ geom κ i := pow_nonneg hκ _
  have hhi : geom κ i ≤ κ := by
    simpa [geom] using (pow_le_pow_of_le_one hκ hκ1 (Nat.succ_le_succ (Nat.zero_le i.val)) :
      κ^(i.val+1) ≤ κ^1)
  have hlo := hw.1 i
  have hu := hw.2 i
  change geom κ i ≤ w i at hlo
  change w i ≤ 2*geom κ i at hu
  cases h : x i with
  | false => simp [masked,h,hκ]
  | true => simp only [masked,h,↓reduceIte]; exact ⟨hn.trans hlo,by linarith⟩

private theorem abs_bounds {m : Nat} {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (x : Fin m → Bool)
    (w : Vec m) (hw : w∈GeometricWeights.box (geom κ)) (S : Finset (Fin m)) :
    0 ≤ markedSum x w S ∧ markedSum x w S ≤ 2*m*κ := by
  refine ⟨Finset.sum_nonneg (fun i _ => (marked_bounds hκ hκ1 x w hw i).1),?_⟩
  have hh := Finset.sum_le_sum (s:=S) (fun i _ => (marked_bounds hκ hκ1 x w hw i).2)
  have hc : S.card ≤ m := (Finset.card_le_card (Finset.subset_univ S)).trans_eq (by simp)
  have hh' := mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ m by exact_mod_cast hc) hκ
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  unfold markedSum; linarith

private theorem mass_active {m : Nat} (x : Fin m → Bool) (w : Vec m) (S : Finset (Fin m)) :
    markedSum x w S = ∑ i ∈ available x S, w i := by
  simp [markedSum,masked,available,Finset.sum_filter]

/-- Relative mass of all possible noncanonical samples. This is a
pointwise bound uniform in every conditioning subset and hidden support.
For a zero-mass set both sides vanish, and the oracle's failure is exact. -/
theorem wrong_sample_mass {m : Nat} {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hsmall : 4*m*κ ≤ 1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (geom κ))
    (a : Bool) (S : Finset (Fin m)) :
    mass x w a S - canonicalMass x w a S ≤ (4*m*κ)*mass x w a S := by
  obtain ⟨hn,hb⟩ := abs_bounds hκ hκ1 x w hw S
  obtain ⟨_,hu⟩ := abs_bounds hκ hκ1 x w hw Finset.univ
  have hn' : 0 ≤ 4*(m:ℝ)*κ := by positivity
  cases a with
  | true =>
    have hbase : 1/2 ≤ anchor x w + markedSum x w S := by unfold anchor; linarith
    have hh := mul_le_mul_of_nonneg_left hbase hn'
    simp [mass,canonicalMass]; linarith
  | false =>
    let T := available x S
    by_cases hT : T.Nonempty
    · let j := T.min' hT
      have hj : j∈T := T.min'_mem hT
      have he : T.min = some j := by
        have hmin := Finset.coe_min' hT
        exact hmin.symm
      have hside : 0 ≤ geom κ j := pow_nonneg hκ _
      have hwj : geom κ j ≤ w j := hw.1 j
      have hs : markedSum x w S = (∑ i ∈ T.erase j, w i) + w j := by
        rw [mass_active]
        exact (Finset.sum_erase_add _ _ hj).symm
      have hpos : 0 ≤ ∑ i ∈ T.erase j, w i := Finset.sum_nonneg (fun i _ => (pow_nonneg hκ _).trans (hw.1 i))
      have htail : ∑ i ∈ T.erase j, w i ≤ 2*m*κ*geom κ j := by
        have hh := Finset.sum_le_sum (s:=T.erase j) (g:=fun _ => 2*κ*geom κ j) (by
          intro i hi
          have hji : j < i := lt_of_le_of_ne (T.min'_le i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi).symm
          have hgeo := pow_le_pow_of_le_one hκ hκ1 (Nat.succ_le_succ (show j.val+1 ≤ i.val from hji))
          have hgeo' : geom κ i ≤ κ*geom κ j := by simpa only [geom,pow_succ'] using hgeo
          have hwi : w i ≤ 2*geom κ i := hw.2 i
          linarith)
        have hcard : (T.erase j).card ≤ m := (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
        have ha := mul_le_mul_of_nonneg_right (show ((T.erase j).card:ℝ) ≤ m by exact_mod_cast hcard)
          (mul_nonneg (show 0 ≤ 2*κ by positivity) hside)
        simp only [Finset.sum_const,nsmul_eq_mul] at hh
        linarith
      have hmark : geom κ j ≤ markedSum x w S := by linarith
      have hh := mul_le_mul_of_nonneg_left hmark hn'
      have hn₂ : 0 ≤ 2*m*κ*geom κ j := by positivity
      simp only [mass,canonicalMass,Bool.false_eq_true,↓reduceIte,zero_add,show available x S=T from rfl,he]
      linarith
    · have he : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      simp [mass,canonicalMass,mass_active,show available x S=T from rfl,he]

structure Query (m : Nat) where
  includeAnchor : Bool
  pool : Finset (Fin m)

inductive Sample (m : Nat) where
  | failure
  | anchorPoint
  | label (i : Fin m)
deriving DecidableEq

def trueCanonicalName {m : Nat} (x : Fin m → Bool) (q : Query m) : Sample m :=
  if q.includeAnchor then .anchorPoint else
    match (available x q.pool).min with
    | none => .failure
    | some j => .label j

def sampledMass {m : Nat} (x : Fin m → Bool) (w : Vec m) : Sample m → ℝ
  | .failure => 0
  | .anchorPoint => anchor x w
  | .label i => w i

private theorem namedMass {m : Nat} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    sampledMass x w (trueCanonicalName x q) = canonicalMass x w q.includeAnchor q.pool := by
  cases h : q.includeAnchor <;> simp [trueCanonicalName,canonicalMass,h,sampledMass]
  cases (available x q.pool).min <;> rfl

/-- Conditional probability of observing the canonical name. A query with
zero total mass deterministically produces the flagged failure. -/
def probabilityCanonical {m : Nat} (x : Fin m → Bool) (w : Vec m) (q : Query m) :=
  if mass x w q.includeAnchor q.pool = 0 then (if trueCanonicalName x q = .failure then 1 else 0)
  else (sampledMass x w (trueCanonicalName x q)) / mass x w q.includeAnchor q.pool

theorem nonnegative_mass {m : Nat} {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hsmall : 4*m*κ ≤ 1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (geom κ)) (q : Query m) :
    0 ≤ mass x w q.includeAnchor q.pool := by
  obtain ⟨hl,hu⟩ := abs_bounds hκ hκ1 x w hw q.pool
  have ha := (abs_bounds hκ hκ1 x w hw Finset.univ).2
  cases q.includeAnchor <;> simp [mass,anchor] <;> linarith

theorem zero_returns_failure {m : Nat} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hsmall : 4*m*κ ≤ 1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (geom κ)) (q : Query m)
    (zero : mass x w q.includeAnchor q.pool = 0) : trueCanonicalName x q = .failure := by
  cases h : q.includeAnchor with
  | true =>
    have hu := (abs_bounds hκ.le hκ1 x w hw Finset.univ).2
    have hl := (abs_bounds hκ.le hκ1 x w hw q.pool).1
    simp [mass,h,anchor] at zero
    linarith
  | false =>
    simp only [trueCanonicalName,h,Bool.false_eq_true,↓reduceIte]
    cases hj : (available x q.pool).min with
    | top => rfl
    | coe j =>
      have hm : j∈available x q.pool := Finset.mem_of_min hj
      have wp (i : Fin m) : 0 < w i := (show 0 < geom κ i from pow_pos hκ _).trans_le (hw.1 i)
      have hh := Finset.single_le_sum (f:=w) (fun i _ => (wp i).le) hm
      simp only [mass,h,Bool.false_eq_true,↓reduceIte,zero_add,mass_active] at zero
      linarith [wp j]

theorem single_query_agrees {m : Nat} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hsmall : 4*m*κ ≤ 1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (geom κ)) (q : Query m) :
    1-4*m*κ ≤ probabilityCanonical x w q := by
  have hh := wrong_sample_mass hκ.le hκ1 hsmall x w hw q.includeAnchor q.pool
  have hm := nonnegative_mass hκ.le hκ1 hsmall x w hw q
  unfold probabilityCanonical
  split
  · rename_i h
    simp only [zero_returns_failure hκ hκ1 hsmall x w hw q h,↓reduceIte]
    linarith [show 0 ≤ 4*(m:ℝ)*κ by positivity]
  · rename_i h
    rw [namedMass,le_div_iff₀ (lt_of_le_of_ne hm (Ne.symm h))]
    linarith

structure Reply (m : Nat) where
  name : Sample m
  unconditionalMass : ℝ
  conditionalMass : ℝ

def canonicalReply {m : Nat} (x : Fin m → Bool) (w : Vec m) (q : Query m) : Reply m :=
  let name := trueCanonicalName x q
  let p := sampledMass x w name
  ⟨name,p,p / mass x w q.includeAnchor q.pool⟩

/-- Probability of the complete canonical transcript path. Until a name
differs, both reported exact real weights and the next adaptive query agree. -/
def canonicalPathProbability {m : Nat} (x : Fin m → Bool) (w : Vec m)
    (policy : List (Reply m) → Query m) (history : List (Reply m)) : Nat → ℝ
  | 0 => 1
  | t+1 =>
    let q := policy history
    probabilityCanonical x w q *
      canonicalPathProbability x w policy (canonicalReply x w q :: history) t

theorem adaptive_canonicalization {m : Nat} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hsmall : 4*m*κ ≤ 1)
    (x : Fin m → Bool) (w : Vec m) (hw : w∈GeometricWeights.box (geom κ))
    (policy : List (Reply m) → Query m) (history : List (Reply m)) (t : Nat) :
    1-t*(4*m*κ) ≤ canonicalPathProbability x w policy history t := by
  let e := 4*(m:ℝ)*κ
  have hn : 0 ≤ 1-e := by dsimp [e]; linarith
  have hh : (1-e)^t ≤ canonicalPathProbability x w policy history t := by
    induction t generalizing history with
    | zero => simp [canonicalPathProbability]
    | succ t ih =>
      rw [pow_succ',canonicalPathProbability]
      exact mul_le_mul (single_query_agrees hκ hκ1 hsmall x w hw _) (ih _) (pow_nonneg hn _) (hn.trans (single_query_agrees hκ hκ1 hsmall x w hw _))
  have hb := one_add_mul_sub_le_pow (a:=1-e) (by linarith) t
  change 1-t*e ≤ _
  linarith

end
end ConditionalMass
