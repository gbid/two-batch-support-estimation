import ConditionalMass
import RationalMass

namespace ConditionalCompile
open ConditionalMass PivotReplay
noncomputable section

abbrev Policy (m : ℕ) := List (Reply m) → Query m

def asPoint {m : ℕ} : Sample m → Query m
  | .failure => ⟨false,∅⟩
  | .anchorPoint => ⟨true,∅⟩
  | .label i => ⟨false,{i}⟩

def offset {m : ℕ} (q : Query m) : ℝ := if q.includeAnchor then 1 else 0

def raw {m : ℕ} (q : Query m) := row q.includeAnchor q.pool

private theorem point_ok {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    let name := trueCanonicalName x q
    mass x w (asPoint name).includeAnchor (asPoint name).pool = sampledMass x w name := by
  cases h : q.includeAnchor with
  | true => simp [trueCanonicalName,h,asPoint,mass,markedSum,sampledMass]
  | false =>
    simp only [trueCanonicalName,h,Bool.false_eq_true,↓reduceIte]
    cases hj : (available x q.pool).min with
    | top => simp [asPoint,mass,markedSum,sampledMass]
    | coe j =>
      have hm := Finset.mem_of_min hj
      have hx : x j=true := (Finset.mem_filter.mp (show j∈available x q.pool from hm)).2
      simp [asPoint,mass,markedSum,sampledMass,masked,hx]

def makeReply {m : ℕ} (q : Query m) (name : Sample m) (totalRaw pointRaw : ℝ) : Reply m :=
  let massName := offset (asPoint name)+pointRaw
  ⟨name,massName,massName/(offset q+totalRaw)⟩

def decode {m : ℕ} (x : Fin m → Bool) (policy : Policy m) : List ℝ → List (Reply m)
  | [] => []
  | [_] => []
  | point::total::r =>
    let past := decode x policy r
    let q := policy past
    makeReply q (trueCanonicalName x q) total point :: past

def numericPolicy {m : ℕ} (x : Fin m → Bool) (policy : Policy m) (r : List ℝ) : Vec m :=
  if r.length%2=0 then raw (policy (decode x policy r))
  else raw (asPoint (trueCanonicalName x (policy (decode x policy r.tail))))

def canonicalTrace {m : ℕ} (x : Fin m → Bool) (w : Vec m) (policy : Policy m) : ℕ → List (Reply m)
  | 0 => []
  | t+1 => let past := canonicalTrace x w policy t
           canonicalReply x w (policy past) :: past

private theorem exact_len {m : ℕ} (x : Fin m → Bool) (w : Vec m)
    (policy : List ℝ → Vec m) (t : ℕ) : (exact x w policy t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [exact,ih]

private theorem reply_ok {m : ℕ} (x : Fin m → Bool) (w : Vec m) (q : Query m) :
    let name := trueCanonicalName x q
    makeReply q name (dot (raw q) (masked x w)) (dot (raw (asPoint name)) (masked x w)) = canonicalReply x w q := by
  let n := trueCanonicalName x q
  have htotal := signed_row x w q.includeAnchor q.pool
  have hp := signed_row x w (asPoint n).includeAnchor (asPoint n).pool
  change mass x w (asPoint n).includeAnchor (asPoint n).pool = offset (asPoint n)+dot (raw (asPoint n)) (masked x w) at hp
  rw [show mass x w (asPoint n).includeAnchor (asPoint n).pool=sampledMass x w n from point_ok x w q] at hp
  change mass x w q.includeAnchor q.pool = offset q+dot (raw q) (masked x w) at htotal
  change makeReply q n (dot (raw q) (masked x w)) (dot (raw (asPoint n)) (masked x w)) = _
  simp only [makeReply,←hp,←htotal]
  rfl

/-- An arbitrary conditional protocol's complete canonical replies, including
names, point masses and conditional probabilities, are compiled exactly into
pairs of adaptive signed mass queries. -/
theorem compiled_trace {m : ℕ} (x : Fin m → Bool) (w : Vec m) (policy : Policy m) (t : ℕ) :
    decode x policy (exact x w (numericPolicy x policy) (2*t))=canonicalTrace x w policy t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let r := exact x w (numericPolicy x policy) (2*t)
    let q := policy (decode x policy r)
    let a := dot (raw q) (masked x w)
    have he : r.length=2*t := exact_len _ _ _ _
    have ht : numericPolicy x policy r=raw q := by simp [numericPolicy,he,q]
    have hp : numericPolicy x policy (a::r)=raw (asPoint (trueCanonicalName x q)) := by
      simp [numericPolicy,he,q]
    have hh : exact x w (numericPolicy x policy) (2*(t+1)) =
        dot (raw (asPoint (trueCanonicalName x q))) (masked x w)::a::r := by
      rw [show 2*(t+1)=2*t+1+1 by omega,exact]
      have hnext : exact x w (numericPolicy x policy) (2*t+1)=a::r := by
        change dot (numericPolicy x policy r) (masked x w)::r = _; rw [ht]
      rw [hnext,hp]
    rw [hh,decode,reply_ok,canonicalTrace]
    rw [show decode x policy r=canonicalTrace x w policy t from ih]

def rowMenu (m : ℕ) : Finset (Vec m) := by
  classical
  exact Finset.univ.biUnion (fun a : Bool => Finset.univ.image (fun s : Finset (Fin m) => row a s))

private theorem raw_mem {m : ℕ} (q : Query m) : raw q∈rowMenu m := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ q.pool)⟩

private theorem rational_rows (m : ℕ) : ∀ q∈rowMenu m, ∀ i,q i∈RationalMass.Q := by
  intro q h i
  obtain ⟨a,_,hh⟩ := Finset.mem_biUnion.mp h
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hh
  unfold row
  apply RationalMass.Q.sub_mem <;> split <;> simp

def mockTrace {m : ℕ} (x : Fin m → Bool) (v : Vec m) (policy : Policy m) (t : ℕ) :=
  decode x policy (run (some v) x 0 (numericPolicy x policy) (2*t)).replies

/-- Uniform finite-prior event transfer for every adaptive conditional policy,
now including the complete canonical oracle replies as the event inputs. -/
theorem conditional_event {m P : ℕ} (hP : 2≤P) (t minR : ℕ) :
    ∃ D R : ℕ, 0<D ∧ minR<R ∧ ∀ (x : Fin m → Bool) (policy : Policy m)
      (event : List (Reply m) → Prop) [DecidablePred event],
      let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
      let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
      (B.filter (fun u => event (canonicalTrace x (W u) policy t))).card * P ≤
        (B.filter (fun v => event (mockTrace x (W v) policy t))).card * P + 2*m*B.card := by
  classical
  obtain ⟨D,R,hD,hR,h⟩ := RationalMass.universal_grid hP (rowMenu m) (rational_rows _) (2*t) minR
  refine ⟨D,R,hD,hR,?_⟩
  intro x policy event inst
  have hvalid (l : List ℝ) : numericPolicy x policy l ∈rowMenu m := by
    unfold numericPolicy; split <;> apply raw_mem
  have he := h x (numericPolicy x policy) hvalid (fun r => event (decode x policy r))
  simp only [compiled_trace] at he
  convert he using 1
  congr! 3

end
end ConditionalCompile
