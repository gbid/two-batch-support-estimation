import MassSimulation
import FiniteGrid

namespace RationalMass
open PivotReplay MassSimulation
noncomputable section

abbrev Q : Subfield ℝ := (Rat.castHom ℝ).fieldRange

def rationalShape {m : ℕ} (g : Shape m) : Prop :=
  (∀ p∈g.1, ∀ i, p.2 i∈Q) ∧ (∀ i j,g.2 i j∈Q)

private theorem reduce_rational {m : ℕ} (q : Vec m) (hq : ∀ i, q i ∈ Q)
    (l : List (Fin m × Vec m)) (hl : ∀ p∈l,∀ i,p.2 i ∈ Q) : ∀ i,rowReduce q l i ∈ Q := by
  induction l generalizing q with
  | nil => exact hq
  | cons p l ih =>
    apply ih (subRow q p.2 (q p.1)) (fun i => Q.sub_mem (hq i) (Q.mul_mem (hq p.1) (hl p (by simp) i)))
      (fun a ha => hl a (by simp [ha]))

private theorem advance_rational {m : ℕ} (x : Fin m → Bool) (g : Shape m) (hg : rationalShape g)
    (q : Vec m) (hq : ∀ i,q i∈Q) : rationalShape (advance x g q) := by
  let r := rowReduce q g.1
  have hr : ∀ i, r i ∈ Q := reduce_rational q hq g.1 hg.1
  cases hj : first r x with
  | none => simpa [advance,show rowReduce q g.1=r from rfl,hj] using hg
  | some j =>
    have hn (i : Fin m) : normalized r j i∈Q := Q.div_mem (hr i) (hr j)
    simp only [advance,show rowReduce q g.1=r from rfl,hj,rationalShape,List.mem_append,List.mem_singleton]
    constructor
    · intro p hp
      rcases hp with hp|rfl
      · exact hg.1 _ hp
      · exact hn
    · intro i k
      by_cases h : i=j
      · subst i; cases hx : x k <;> simp [replaceRow,masked,hx,hn]
      · simpa [replaceRow,h] using hg.2 i k

theorem shapes_rational {m : ℕ} (x : Fin m → Bool) (rows : Finset (Vec m))
    (hr : ∀ q∈rows, ∀ i,q i∈Q) (t : ℕ) : ∀ g∈shapes x rows t, rationalShape g := by
  induction t with
  | zero =>
    intro g hg
    have he : g=shape (initial m) := by simpa [shapes] using hg
    subst g
    simp only [rationalShape,shape,initial,List.map_nil,List.not_mem_nil,false_implies,implies_true,true_and]
    intro i j
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  | succ t ih =>
    intro g hg
    obtain ⟨a,ha,hh⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    exact advance_rational x a (ih a ha) q (hr q hq)

def ratRep (z : ℝ) : ℚ := by
  classical
  exact if h : z∈Q then (RingHom.mem_fieldRange.mp h).choose else 0

private theorem cast_ratRep {z : ℝ} (hz : z∈Q) : (ratRep z : ℝ) = z := by
  simp only [ratRep,dite_eq_left hz]
  exact (RingHom.mem_fieldRange.mp hz).choose_spec

/-- The coefficient alphabet works simultaneously for every active input,
every adaptive protocol, and all real response histories up to the cap. -/
def alphabet {m : ℕ} (rows : Finset (Vec m)) (t : ℕ) : Finset ℚ := by
  classical
  exact Finset.univ.biUnion (fun x : Fin m → Bool => (matrices x rows t).biUnion
    (fun M => Finset.univ.biUnion (fun i : Fin m => Finset.univ.image (fun j : Fin m => ratRep (M i j)))))

private theorem actual_matrix {m : ℕ} (x : Fin m → Bool) (rows : Finset (Vec m))
    (hr : ∀ q∈rows, ∀ i,q i∈Q) (policy : List ℝ → Vec m) (valid : ∀ l,policy l∈rows)
    (w : Vec m) (t : ℕ) : let M := (run none x w policy t).trans
      (∀ i j,M i j∈Q) ∧ (∀ i j,ratRep (M i j)∈alphabet rows t) := by
  classical
  let g := shape (run none x w policy t)
  have hg : g∈shapes x rows t := reachable none x w rows policy valid t
  have hm : g.2 ∈ matrices x rows t := Finset.mem_image_of_mem _ hg
  refine ⟨(shapes_rational x rows hr t g hg).2,?_⟩
  intro i j
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨g.2,hm,
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩⟩

def weight {m : ℕ} (D G : ℕ) (u : Fin m → ℤ) : Vec m := fun i => (FiniteGrid.embed D G u i : ℝ)

private theorem weight_inj {m D G : ℕ} (hD : 0<D) (hG : 0<G) :
    Function.Injective (weight (m:=m) D G) := by
  intro u v he
  funext i
  have hh := congrFun he i
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hg : (G : ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  change (↑(FiniteGrid.embed D G u i) : ℝ) = ↑(FiniteGrid.embed D G v i) at hh
  have hq : FiniteGrid.embed D G u i = FiniteGrid.embed D G v i := by exact_mod_cast hh
  simpa [FiniteGrid.embed,hg,hd] using hq

/-- The actual data-dependent unit triangular replay transformation sends
rational lattice configurations to rational lattice configurations. -/
theorem closed {m D G : ℕ} (x : Fin m → Bool) (rows : Finset (Vec m))
    (hr : ∀ q∈rows, ∀ i,q i∈Q) (policy : List ℝ → Vec m) (valid : ∀ l,policy l∈rows)
    (u : Fin m → ℤ) (t : ℕ) (clear : ∀ c∈alphabet rows t, ∃ a : ℤ,c*(D:ℚ)=a) :
    ∃ v : Fin m → ℤ, (run none x (weight D G u) policy t).trans.mulVec (weight D G u) = weight D G v := by
  let w := weight D G u
  let M := (run none x w policy t).trans
  let N : Matrix (Fin m) (Fin m) ℚ := fun i j => ratRep (M i j)
  have hrM := actual_matrix x rows hr policy valid w t
  have ho := invariant x w policy t
  have hc (i j : Fin m) : (N i j : ℝ) = M i j := cast_ratRep (hrM.1 i j)
  obtain ⟨v,hv⟩ := FiniteGrid.lattice_closed (G:=G) _ clear u N
    (fun i j hj => by exact_mod_cast (hc i j).trans (ho.2.2.1 hj))
    (fun i => by exact_mod_cast (hc i i).trans (ho.2.2.2 i)) (fun i j _ => hrM.2 i j)
  refine ⟨v,?_⟩
  funext i
  have hh := congrFun hv i
  change (∑ j,N i j*FiniteGrid.embed D G u j) = FiniteGrid.embed D G v i at hh
  have hreal := congrArg (fun q : ℚ => (q : ℝ)) hh
  push_cast at hreal
  change (∑ j,M i j*(FiniteGrid.embed D G u j : ℝ)) = (FiniteGrid.embed D G v i : ℝ)
  simpa only [hc] using hreal

def spacing (D G : ℕ) {m : ℕ} (i : Fin m) : ℝ := (D : ℝ)^i.val / G

private theorem weight_eq {m : ℕ} (D G : ℕ) (u : Fin m → ℤ) (i : Fin m) :
    weight D G u i = spacing D G i * u i := by
  simp [weight,FiniteGrid.embed,spacing]; ring

private theorem transform_injective {m : ℕ} (x : Fin m → Bool) (policy : List ℝ → Vec m) (t : ℕ) :
    Function.Injective (fun w : Vec m => (run none x w policy t).trans.mulVec w) := by
  intro a b he
  dsimp only at he
  have ha := mock_exact_transcript x a policy t
  have hb := mock_exact_transcript x b policy t
  have path : (run none x a policy t).trans = (run none x b policy t).trans := by
    rw [←ha.2.1,he,hb.2.1]
  let M := (run none x b policy t).trans
  have hd : M.det=1 := GeometricWeights.unit_det M hb.2.2.1 hb.2.2.2
  have hd' : LinearMap.det M.toLin' ≠ 0 := by rw [LinearMap.det_toLin',hd]; norm_num
  apply (M.toLin'.equivOfDetNeZero hd').injective
  change M.mulVec a = M.mulVec b
  rw [path] at he
  exact he

/-- Exact finite-grid transcript comparison, with no measurability assumptions
on the adaptive decisions or event. The scales may be chosen by the caller. -/
theorem finite_mass_simulation {m D G P : ℕ} (hD : 0<D) (hG : 0<G) (hP : 2≤P)
    (rows : Finset (Vec m)) (hr : ∀ q∈rows, ∀ i,q i∈Q)
    (x : Fin m → Bool) (policy : List ℝ → Vec m) (valid : ∀ l, policy l∈rows) (t : ℕ)
    (clear : ∀ c∈alphabet rows t, ∃ a : ℤ,c*(D:ℚ)=a) (k : Fin m → ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (separated : (2*m*coefficientBound rows t*κ)*P ≤ 1)
    (sides : ∀ i,(P*k i : ℝ)*spacing D G i=geom κ i)
    (event : List ℝ → Prop) [DecidablePred event] :
    ((FiniteGrid.box P P k).filter (fun u => event (exact x (weight D G u) policy t))).card * P ≤
      ((FiniteGrid.box P P k).filter (fun v => event (run (some (weight D G v)) x 0 policy t).replies)).card * P +
      2*m*(FiniteGrid.box P P k).card := by
  classical
  choose T hT using (fun u => closed x rows hr policy valid u t clear (G:=G))
  have inj : Function.Injective T := by
    intro a b he
    apply weight_inj hD hG
    apply transform_injective x policy t
    dsimp only
    rw [hT,hT,he]
  have move (u : Fin m → ℤ) (hu : u∈FiniteGrid.box P P k) (i : Fin m) : |T u i-u i| ≤ (k i : ℤ) := by
    have hs (j : Fin m) : 0<spacing D G j := by unfold spacing; positivity
    have hbox : weight D G u ∈GeometricWeights.box (geom κ) := by
      have hh (j : Fin m) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu j)
      constructor <;> intro j <;> dsimp only <;> rw [←sides,weight_eq]
      · have hb : (P*k j : ℝ) ≤ u j := by exact_mod_cast (hh j).1
        simpa [mul_comm] using (mul_le_mul_of_nonneg_right hb (hs j).le)
      · have hb : (u j : ℝ) ≤ ((P+P)*k j : ℝ) := by exact_mod_cast (hh j).2.le
        nlinarith [mul_le_mul_of_nonneg_right hb (hs j).le]
    let M := (run none x (weight D G u) policy t).trans
    have hm : M∈matrices x rows t := Finset.mem_image_of_mem _ (reachable none x (weight D G u) rows policy valid t)
    have hinv := invariant x (weight D G u) policy t
    have hd := geometric_drift hκ hκ1 (coefficient_pos rows t).le M hinv.2.2.1 hinv.2.2.2
      (entry_le x rows t M hm) (weight D G u) hbox i
    rw [show M.mulVec (weight D G u) = _ from hT u,weight_eq,weight_eq,←mul_sub,abs_mul,abs_of_pos (hs i),←sides] at hd
    have hk : 0≤(k i : ℝ)*spacing D G i := mul_nonneg (Nat.cast_nonneg _) (hs i).le
    have hsep := mul_le_mul_of_nonneg_right separated hk
    have hd' : spacing D G i * |(T u i : ℝ)-u i| ≤ spacing D G i * k i := by nlinarith
    have h' := (le_of_mul_le_mul_left hd' (hs i))
    exact_mod_cast h'
  have hb := FiniteGrid.box_event hP k T inj move (fun z => event (run (some (weight D G z)) x 0 policy t).replies)
  have hrep (z : Fin m → ℤ) : (run (some (weight D G (T z))) x 0 policy t).replies =
      exact x (weight D G z) policy t := by rw [←hT]; exact (mock_exact_transcript _ _ _ _).1
  simpa only [hrep] using hb

def lengths {m : ℕ} (D R : ℕ) (i : Fin m) : ℕ := (D*R)^(m-i.val)

def gridDen (m D R P : ℕ) := P*R*(D*R)^m

private theorem grid_side {m D R P : ℕ} (hD : 0<D) (hR : 0<R) (hP : 0<P) (i : Fin m) :
    ((P:ℝ)*lengths D R i)*spacing D (gridDen m D R P) i=geom (R:ℝ)⁻¹ i := by
  have hsum : m-i.val+i.val=m := Nat.sub_add_cancel i.isLt.le
  have h₁ : (D:ℝ)^(m-i.val)*(D:ℝ)^i.val=(D:ℝ)^m := by rw [←pow_add,hsum]
  have h₂ : (R:ℝ)^(m-i.val)*(R:ℝ)^i.val=(R:ℝ)^m := by rw [←pow_add,hsum]
  unfold lengths spacing gridDen geom
  push_cast
  rw [inv_pow,pow_succ]
  simp only [mul_pow]
  field_simp [show (D:ℝ) ≠ 0 by positivity,show (P:ℝ) ≠ 0 by positivity,show (R:ℝ) ≠ 0 by positivity]
  linear_combination ((R:ℝ)^i.val*(R:ℝ)^(m-i.val))*h₁ + (D:ℝ)^m*h₂

theorem weights_in_box {m D R P : ℕ} (hD : 0<D) (hR : 0<R) (hP : 0<P)
    (u : Fin m → ℤ) (hu : u∈FiniteGrid.box P P (lengths D R)) :
    weight D (gridDen m D R P) u∈GeometricWeights.box (geom (R:ℝ)⁻¹) := by
  let k := lengths (m:=m) D R
  let G := gridDen m D R P
  have hG : 0<G := by unfold G gridDen; positivity
  have hs (j : Fin m) : 0 < spacing D G j := by unfold spacing; positivity
  have hh (j : Fin m) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu j)
  have sides := grid_side (m:=m) hD hR hP
  constructor <;> intro j <;> dsimp only <;> rw [←sides,weight_eq]
  · have hb : (P*k j : ℝ) ≤ u j := by exact_mod_cast (hh j).1
    simpa [k,G,mul_comm] using (mul_le_mul_of_nonneg_right hb (hs j).le)
  · have hb : (u j : ℝ) ≤ ((P+P)*k j : ℝ) := by exact_mod_cast (hh j).2.le
    change spacing D G j * u j ≤ 2*(P*k j*spacing D G j)
    nlinarith [mul_le_mul_of_nonneg_right hb (hs j).le]

/-- For any desired accuracy P, there is one finite rational prior, chosen
before the active input, the policy and the event, that simulates all
adaptive mass-query transcripts with additive error at most 2m/P. -/
theorem universal_grid {m P : ℕ} (hP : 2≤P) (rows : Finset (Vec m))
    (hr : ∀ q∈rows, ∀ i,q i∈Q) (t : ℕ) (minR : ℕ := 0) :
    ∃ D R : ℕ, 0<D ∧ minR<R ∧ ∀ (x : Fin m → Bool) (policy : List ℝ → Vec m),
      (∀ l,policy l∈rows) → ∀ (event : List ℝ → Prop) [DecidablePred event],
      let B := FiniteGrid.box P P (lengths (m:=m) D R)
      let W := weight (m:=m) D (gridDen m D R P)
      (B.filter (fun u => event (exact x (W u) policy t))).card * P ≤
        (B.filter (fun v => event (run (some (W v)) x 0 policy t).replies)).card * P + 2*m*B.card := by
  obtain ⟨D,hD,hclear⟩ := FiniteGrid.common_denominator (alphabet rows t)
  obtain ⟨R,hR⟩ := exists_nat_gt (max ((minR:ℝ)+1) (2*(m:ℝ)*coefficientBound rows t*P))
  have hmin : (minR:ℝ)+1<R := (le_max_left _ _).trans_lt hR
  have hR₁ : (1:ℝ)<R := by linarith [Nat.cast_nonneg (α:=ℝ) minR]
  have hR' : 0<R := by exact_mod_cast (show (0:ℝ)<R by linarith)
  have hP' : 0<P := by omega
  refine ⟨D,R,hD,?_,?_⟩
  · exact_mod_cast (show (minR:ℝ)<R by linarith)
  intro x policy valid event inst
  have hκ : 0 < (R:ℝ)⁻¹ := by positivity
  have hκ1 : (R:ℝ)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr hR₁.le
  have hsep : 2*(m:ℝ)*coefficientBound rows t*(R:ℝ)⁻¹*P ≤ 1 := by
    have hb := (le_max_right _ _).trans_lt hR
    calc
      _ = (2*(m:ℝ)*coefficientBound rows t*P)/R := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hb.le
  apply finite_mass_simulation hD (by unfold gridDen; positivity) hP rows hr x policy valid t hclear _ hκ.le hκ1 hsep
  exact grid_side hD hR' hP'

end
end RationalMass
