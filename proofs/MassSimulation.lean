import GeometricWeights
import PivotReplay

namespace MassSimulation
open Set MeasureTheory PivotReplay

noncomputable section

abbrev Mat (m : Nat) := Matrix (Fin m) (Fin m) ℝ
abbrev Shape (m : Nat) := List (Fin m × Vec m) × Mat m

def shape {m : Nat} (s : State m) : Shape m := (s.pivots.map (fun p => (p.col,p.row)),s.trans)

def rowReduce {m : Nat} (q : Vec m) : List (Fin m × Vec m) → Vec m
  | [] => q
  | (j,r)::l => rowReduce (subRow q r (q j)) l

private theorem row_eq {m : Nat} (q : Vec m) (l : List (Pivot m)) :
    rowReduce q (l.map (fun p => (p.col,p.row))) = (reduce q l).1 := by
  induction l generalizing q with
  | nil => rfl
  | cons p l ih => exact ih _

def advance {m : Nat} (active : Fin m → Bool) (g : Shape m) (q : Vec m) : Shape m :=
  let r := rowReduce q g.1
  match first r active with
  | none => g
  | some j => (g.1++[(j,normalized r j)],replaceRow g.2 j (masked active (normalized r j)))

theorem step_shape {m : Nat} (mock : Option (Vec m)) (active : Fin m → Bool)
    (w q : Vec m) (s : State m) : shape (step mock active w q s) = advance active (shape s) q := by
  simp only [step,advance,shape,row_eq]
  cases hj : first (reduce q s.pivots).1 active <;> simp [addPivot]

def shapes {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m)) : Nat → Finset (Shape m)
  | 0 => {shape (initial m)}
  | n+1 => by
    classical
    exact (shapes active rows n).biUnion (fun g => rows.image (advance active g))

theorem reachable {m : Nat} (mock : Option (Vec m)) (active : Fin m → Bool) (w : Vec m)
    (rows : Finset (Vec m)) (policy : List ℝ → Vec m) (valid : ∀ l, policy l∈rows) (t : Nat) :
    shape (run mock active w policy t) ∈ shapes active rows t := by
  induction t with
  | zero => simp [run,shapes]
  | succ t ih =>
    rw [run,step_shape]
    exact Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_image_of_mem _ (valid _)⟩

private theorem advance_tri {m : Nat} (active : Fin m → Bool) (g : Shape m) (q : Vec m)
    (ht : g.2.IsUpperTriangular) (hd : ∀ i, g.2 i i = 1) :
    (advance active g q).2.IsUpperTriangular ∧ (∀ i, (advance active g q).2 i i = 1) := by
  let r := rowReduce q g.1
  cases hj : first r active with
  | none => simpa [advance,show rowReduce q g.1=r from rfl,hj] using And.intro ht hd
  | some j =>
    have hh := masked_pivot r active 0 hj
    simp only [advance,show rowReduce q g.1=r from rfl,hj]
    constructor
    · intro i k hki
      by_cases hi : i=j
      · subst i; simpa [replaceRow] using hh.2.1 k hki
      · simpa [replaceRow,hi] using (ht hki)
    · intro i
      by_cases hi : i=j
      · subst i; simpa [replaceRow] using hh.1
      · simpa [replaceRow,hi] using hd i

theorem shapes_tri {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m)) (t : Nat) :
    ∀ g∈shapes active rows t, g.2.IsUpperTriangular ∧ (∀ i, g.2 i i = 1) := by
  induction t with
  | zero =>
    intro g hg
    have hh : g=shape (initial m) := by simpa [shapes] using hg
    subst g
    simp [shape,initial]
    intro i j hji
    simp [show i≠j from ne_of_gt hji]
  | succ t ih =>
    intro g hg
    obtain ⟨g₀,hg₀,hm⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hm
    exact advance_tri active g₀ q (ih g₀ hg₀).1 (ih g₀ hg₀).2

/-- Finite-range observations with measurable atoms remain so under any
joint deterministic operation; no regularity of the operation is needed. -/
private theorem measurable_atoms {X α β γ : Type*} [MeasurableSpace X] (U : Finset α) (V : Finset β)
    (f : X → α) (g : X → β) (hf : ∀ x, f x∈U) (hg : ∀ x, g x∈V)
    (fm : ∀ i, MeasurableSet {x | f x=i}) (gm : ∀ j, MeasurableSet {x | g x=j})
    (op : α → β → γ) (c : γ) : MeasurableSet {x | op (f x) (g x)=c} := by
  classical
  have he : {x | op (f x) (g x)=c} =
      ⋃ i : ↥U, ⋃ j : ↥V, if op i.val j.val=c then {x | f x=i.val} ∩ {x | g x=j.val} else ∅ := by
    ext x; constructor
    · intro h
      refine Set.mem_iUnion.mpr ⟨⟨f x,hf x⟩,Set.mem_iUnion.mpr ⟨⟨g x,hg x⟩,?_⟩⟩
      simp [show op (f x) (g x)=c from h]
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
      by_cases h : op i.val j.val=c
      · simp only [h, ↓reduceIte] at hj
        exact (show op (f x) (g x) = c by rw [show f x=i.val from hj.1,show g x=j.val from hj.2,h])
      · simp [h] at hj
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  split
  · exact (fm i.val).inter (gm j.val)
  · exact MeasurableSet.empty

private theorem shapes_measurable {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m))
    (policy : List ℝ → Vec m) (valid : ∀ l,policy l∈rows)
    (choices : ∀ t q, MeasurableSet {w | policy (exact active w policy t)=q}) (t : Nat) :
    ∀ g, MeasurableSet {w | shape (run none active w policy t)=g} := by
  induction t with
  | zero =>
    intro g
    by_cases h : shape (initial m)=g <;> simp [run,h]
  | succ t ih =>
    intro g
    simp only [run,step_shape,exact_replies]
    exact measurable_atoms (shapes active rows t) rows _ _ (fun w => reachable none active w rows policy valid t)
      (fun w => valid _) ih (choices t) (advance active) g

def matrices {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m)) (t : Nat) : Finset (Mat m) := by
  classical
  exact (shapes active rows t).image Prod.snd

private theorem matrix_mem {m : Nat} (mock : Option (Vec m)) (active : Fin m → Bool) (w : Vec m)
    (rows : Finset (Vec m)) (policy : List ℝ → Vec m) (valid : ∀ l,policy l∈rows) (t : Nat) :
    (run mock active w policy t).trans ∈ matrices active rows t :=
  Finset.mem_image_of_mem _ (reachable mock active w rows policy valid t)

/-- Full event comparison for adaptive exact linear measurements and the
first-active-index simulator. The finite family of triangular maps, their
determinants, measurable cells and replay condition are derived here. -/
theorem exact_mass_simulation {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m))
    (policy : List ℝ → Vec m) (valid : ∀ l, policy l∈rows)
    (choices : ∀ t q, MeasurableSet {w | policy (exact active w policy t)=q})
    (t : Nat) (sides : Vec m) (positive : ∀ i, 0 ≤ sides i) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1/2)
    (small : ∀ w∈GeometricWeights.box sides, ∀ i,
      |((run none active w policy t).trans.mulVec w) i-w i| ≤ η*sides i)
    (event : List ℝ → Prop)
    (measurable_event : MeasurableSet {v | event (run (some v) active 0 policy t).replies}) :
    volume.real {w | w∈GeometricWeights.box sides ∧ event (exact active w policy t)} ≤
      volume.real {v | v∈GeometricWeights.box sides ∧ event (run (some v) active 0 policy t).replies} +
      2*m*η*volume.real (GeometricWeights.box sides) := by
  classical
  let I := ↥(matrices active rows t)
  let path : Vec m → I := fun w => ⟨(run none active w policy t).trans,matrix_mem none active w rows policy valid t⟩
  let mock : Vec m → I := fun v => ⟨(run (some v) active 0 policy t).trans,matrix_mem (some v) active 0 rows policy valid t⟩
  have cells (c : I) : MeasurableSet (path ⁻¹' {c}) := by
    have hh := measurable_atoms (shapes active rows t) ({()} : Finset Unit)
      (fun w => shape (run none active w policy t)) (fun _ => ())
      (fun w => reachable none active w rows policy valid t) (fun _ => by simp)
      (shapes_measurable active rows policy valid choices t) (fun _ => by simp)
      (fun g _ => g.2) c.val
    convert hh using 1
    ext w
    exact Subtype.ext_iff
  have good (c : I) : c.val.IsUpperTriangular ∧ (∀ i, c.val i i=1) := by
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp c.property
    rw [←he]; exact shapes_tri active rows t g hg
  have rep (w : Vec m) : mock ((path w).val.toLin' w) = path w := by
    apply Subtype.ext
    exact (mock_exact_transcript active w policy t).2.1
  have h := GeometricWeights.event_bound path mock cells (fun c => c.val) (fun c => (good c).1)
    (fun c => (good c).2) rep sides positive hη hη1 small measurable_event
  have he : {w | w∈GeometricWeights.box sides ∧
      (path w).val.toLin' w ∈ {v | event (run (some v) active 0 policy t).replies}} =
      {w | w∈GeometricWeights.box sides ∧ event (exact active w policy t)} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    rw [show (run (some ((path w).val.toLin' w)) active 0 policy t).replies = _ from
      (mock_exact_transcript active w policy t).1]
  rw [he] at h
  exact h

/-- A single finite coefficient bound works for every support, every
adaptive policy with the specified row alphabet, and every real input. -/
def coefficientBound {m : Nat} (rows : Finset (Vec m)) (t : Nat) : ℝ :=
  1 + ∑ active : Fin m → Bool, ∑ M ∈ matrices active rows t, ∑ i, ∑ j, |M i j|

theorem coefficient_pos {m : Nat} (rows : Finset (Vec m)) (t : Nat) : 0 < coefficientBound rows t := by
  unfold coefficientBound
  positivity

theorem entry_le {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m)) (t : Nat) (M : Mat m)
    (hM : M ∈ matrices active rows t) (i j : Fin m) : |M i j| ≤ coefficientBound rows t := by
  have ha := Finset.single_le_sum (f:=fun a => ∑ M ∈ matrices a rows t, ∑ i, ∑ j, |M i j|)
    (fun _ _ => by positivity) (Finset.mem_univ active)
  have hM' := Finset.single_le_sum (f:=fun N : Mat m => ∑ i, ∑ j, |N i j|) (fun _ _ => by positivity) hM
  have hi := Finset.single_le_sum (f:=fun i => ∑ j, |M i j|) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f:=fun j => |M i j|) (fun _ _ => by positivity) (Finset.mem_univ j)
  unfold coefficientBound
  linarith

def geom {m : Nat} (κ : ℝ) : Vec m := fun i => κ^(i.val+1)

private theorem next_side {m : Nat} {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) {i j : Fin m}
    (hij : i<j) : geom κ j ≤ κ*geom κ i := by
  have h := pow_le_pow_of_le_one hκ hκ1 (Nat.succ_le_succ (show i.val+1 ≤ j.val from hij))
  simpa only [geom,pow_succ'] using h

/-- All above-diagonal contributions are small relative to their pivot's
interval length. The coarser factor m avoids an infinite geometric series. -/
theorem geometric_drift {m : Nat} {κ K : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hK : 0 ≤ K)
    (M : Mat m) (ht : M.IsUpperTriangular) (hd : ∀ i, M i i=1) (bound : ∀ i j, |M i j| ≤ K)
    (w : Vec m) (hw : w∈GeometricWeights.box (geom κ)) (i : Fin m) :
    |(M.mulVec w) i-w i| ≤ (2*m*K*κ)*geom κ i := by
  classical
  have hg (j : Fin m) : 0 ≤ geom κ j := pow_nonneg hκ _
  have hx (j : Fin m) : 0 ≤ w j := (hg j).trans (hw.1 j)
  have hid : (M.mulVec w) i - w i =
      ∑ j ∈ Finset.univ.erase i, M i j*w j := by
    change (∑ j, M i j*w j)-w i=_
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hd i,one_mul,add_sub_cancel_right]
  rw [hid]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j*w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, 2*K*κ*geom κ i := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j < i
      · rw [show M i j = 0 from ht h, zero_mul, abs_zero]; exact mul_nonneg (by positivity) (hg i)
      · have hij : i<j := lt_of_le_of_ne (le_of_not_gt h) (Finset.ne_of_mem_erase hj).symm
        rw [abs_mul,abs_of_nonneg (hx j)]
        have hh : w j ≤ 2*geom κ j := hw.2 j
        have hprod := mul_le_mul (bound i j) hh (hx j) hK
        have hgeo := mul_le_mul_of_nonneg_left (next_side hκ hκ1 hij) (show 0≤2*K by positivity)
        linarith
    _ ≤ (2*m*K*κ)*geom κ i := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.erase i).card ≤ m := (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp)
      have := mul_le_mul_of_nonneg_right (show ((Finset.univ.erase i).card:ℝ) ≤ m by exact_mod_cast hcard)
        (mul_nonneg (show 0≤2*K*κ by positivity) (hg i))
      linarith

/-- Quantitative comparison for actual finite-alphabet adaptive linear
measurements, with the boundary loss derived from the chosen weight scale. -/
theorem geometric_mass_simulation {m : Nat} (active : Fin m → Bool) (rows : Finset (Vec m))
    (policy : List ℝ → Vec m) (valid : ∀ l,policy l∈rows)
    (choices : ∀ t q, MeasurableSet {w | policy (exact active w policy t)=q}) (t : Nat)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (separated : 2*m*coefficientBound rows t*κ ≤ 1/2)
    (event : List ℝ → Prop)
    (measurable_event : MeasurableSet {v | event (run (some v) active 0 policy t).replies}) :
    volume.real {w | w∈GeometricWeights.box (geom κ) ∧ event (exact active w policy t)} ≤
      volume.real {v | v∈GeometricWeights.box (geom κ) ∧ event (run (some v) active 0 policy t).replies} +
      2*m*(2*m*coefficientBound rows t*κ)*volume.real (GeometricWeights.box (geom κ : Vec m)) := by
  have hK := (coefficient_pos rows t).le
  apply exact_mass_simulation active rows policy valid choices t (geom κ) (fun i => pow_nonneg hκ _)
    (by positivity) separated _ event measurable_event
  intro w hw i
  have hinv := invariant active w policy t
  exact geometric_drift hκ hκ1 hK _ hinv.2.2.1 hinv.2.2.2
    (entry_le active rows t _ (matrix_mem none active w rows policy valid t)) w hw i

end
end MassSimulation
