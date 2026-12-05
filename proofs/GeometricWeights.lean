import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

namespace GeometricWeights

open Set MeasureTheory Matrix
open scoped ENNReal Function

noncomputable section

abbrev Vec (m : Nat) := Fin m → ℝ
abbrev Mat (m : Nat) := Matrix (Fin m) (Fin m) ℝ

theorem unit_det {m : Nat} (M : Mat m) (ht : M.IsUpperTriangular) (hd : ∀ i, M i i = 1) :
    M.det = 1 := by rw [Matrix.det_of_isUpperTriangular ht]; simp [hd]

private theorem matrix_volume {m : Nat} (M : Mat m) (hd : M.det = 1) (s : Set (Vec m)) :
    volume (M.toLin' '' s) = volume s := by
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',hd]
  simp

private theorem lin_det {m : Nat} (M : Mat m) (hd : M.det = 1) : LinearMap.det M.toLin' ≠ 0 := by
  rw [LinearMap.det_toLin',hd]; norm_num

private theorem matrix_image_measurable {m : Nat} (M : Mat m) (hd : M.det = 1)
    {s : Set (Vec m)} (hs : MeasurableSet s) : MeasurableSet (M.toLin' '' s) := by
  let e := (M.toLin'.equivOfDetNeZero (lin_det M hd)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  exact e.measurableEmbedding.measurableSet_image' hs

/-- Each adaptive row-sequence cell has a unit upper triangular coordinate
transformation. Mock replay of the exact transcript identifies the cell from
its transformed coordinates. Those facts suffice for preservation of volume
on every measurable set, even when the cells depend on arbitrary real data. -/
theorem adaptive_volume {m : Nat} {I : Type*} [Fintype I] (path mock : Vec m → I)
    (cell_measurable : ∀ i, MeasurableSet (path ⁻¹' {i}))
    (matrix : I → Mat m) (tri : ∀ i, (matrix i).IsUpperTriangular)
    (diag : ∀ i j, matrix i j j = 1)
    (replay : ∀ x, mock ((matrix (path x)).toLin' x) = path x)
    {S : Set (Vec m)} (hS : MeasurableSet S) :
    volume ((fun x => (matrix (path x)).toLin' x) '' S) = volume S := by
  classical
  let F : Vec m → Vec m := fun x => (matrix (path x)).toLin' x
  let cells : I → Set (Vec m) := fun i => S ∩ path ⁻¹' {i}
  have det i := unit_det (matrix i) (tri i) (diag i)
  have hc i : MeasurableSet (cells i) := hS.inter (cell_measurable i)
  have hu : ⋃ i, cells i = S := by
    ext x; simp [cells]
  have hdis : Pairwise (Disjoint on cells) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)
  have hinj : Function.Injective F := by
    intro x y he
    have hh : path x = path y := (replay x).symm.trans ((congrArg mock he).trans (replay y))
    change (matrix (path x)).toLin' x = (matrix (path y)).toLin' y at he
    rw [hh] at he
    exact ((matrix (path y)).toLin'.equivOfDetNeZero (lin_det _ (det _))).injective he
  have heq i : F '' cells i = (matrix i).toLin' '' cells i := by
    apply Set.EqOn.image_eq
    intro x hx
    dsimp [F]
    rw [show path x = i from hx.2]
  have hm i : MeasurableSet (F '' cells i) := by
    rw [heq i]; exact matrix_image_measurable _ (det i) (hc i)
  have hd : Pairwise (Disjoint on (fun i => F '' cells i)) := by
    intro i j hij
    exact (Set.disjoint_image_iff hinj).2 (hdis hij)
  change volume (F '' S) = volume S
  calc
    volume (F '' S) = volume (⋃ i, F '' cells i) := by rw [←Set.image_iUnion,hu]
    _ = ∑' i, volume (F '' cells i) := measure_iUnion hd hm
    _ = ∑' i, volume (cells i) := by
      apply tsum_congr; intro i; rw [heq i, matrix_volume _ (det i)]
    _ = volume S := by rw [←measure_iUnion hdis hc,hu]

def box {m : Nat} (h : Vec m) := Icc h (fun i => 2*h i)

def inner {m : Nat} (h : Vec m) (η : ℝ) :=
  Icc (fun i => (1+η)*h i) (fun i => (2-η)*h i)

/-- The relative volume of the boundary through which a small coordinatewise
perturbation can leave a product box is at most 2mη. -/
theorem boundary {m : Nat} (h : Vec m) (hpos : ∀ i, 0 ≤ h i) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1/2)
    (F : Vec m → Vec m) (small : ∀ x∈box h, ∀ i, |F x i - x i| ≤ η*h i) :
    volume.real {x | x∈box h ∧ F x ∉ box h} ≤ (2*m*η) * volume.real (box h) := by
  let B := box h
  let C := inner h η
  have hc : C ⊆ B := by
    intro x hx
    constructor
    · intro i
      have hh := hx.1 i; change (1+η)*h i ≤ x i at hh
      nlinarith [mul_nonneg hη (hpos i)]
    · intro i
      have hh := hx.2 i; change x i ≤ (2-η)*h i at hh
      nlinarith [mul_nonneg hη (hpos i)]
  have subset : {x | x∈box h ∧ F x ∉ box h} ⊆ B \ C := by
    intro x hx
    refine ⟨hx.1,fun hy => hx.2 ?_⟩
    constructor
    · intro i
      have hh := hy.1 i; change (1+η)*h i ≤ x i at hh
      have hh' := (abs_le.mp (small x hx.1 i)).1
      linarith
    · intro i
      have hh := hy.2 i; change x i ≤ (2-η)*h i at hh
      have hh' := (abs_le.mp (small x hx.1 i)).2
      linarith
  have finite : volume B ≠ ⊤ := by
    change volume (Icc _ _) ≠ ⊤
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have volB : volume.real B = ∏ i, h i := by
    rw [measureReal_def]
    change (volume (Icc h (fun i => 2*h i))).toReal = _
    rw [Real.volume_Icc_pi_toReal (by intro i; linarith [hpos i])]
    apply Finset.prod_congr rfl; intro i _; ring
  have volC : volume.real C = (1-2*η)^m * ∏ i, h i := by
    rw [measureReal_def]
    change (volume (Icc (fun i => (1+η)*h i) (fun i => (2-η)*h i))).toReal = _
    rw [Real.volume_Icc_pi_toReal (by intro i; apply mul_le_mul_of_nonneg_right _ (hpos i); linarith)]
    simp_rw [show ∀ i, (2-η)*h i - (1+η)*h i = (1-2*η)*h i by intro i;ring,
      Finset.prod_mul_distrib]
    simp
  have hh := measureReal_mono (μ:=volume) subset (measure_ne_top_of_subset sdiff_subset finite)
  rw [measureReal_sdiff hc (show MeasurableSet C from measurableSet_Icc) finite,volC,volB] at hh
  have hb := one_add_mul_sub_le_pow (a:=1-2*η) (by linarith) m
  have hm := mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg (fun i (_ : i∈Finset.univ) => hpos i))
  change _ ≤ (2*m*η) * volume.real B
  rw [volB]
  linarith

/-- Uniform-box event comparison for a replayable family of adaptive
unit-triangular transformations. Dividing by the box volume yields the
upper bound on event probability differences used to simulate exact sums. -/
theorem event_bound {m : Nat} {I : Type*} [Fintype I] (path mock : Vec m → I)
    (cells : ∀ i, MeasurableSet (path ⁻¹' {i})) (matrix : I → Mat m)
    (tri : ∀ i, (matrix i).IsUpperTriangular) (diag : ∀ i j, matrix i j j = 1)
    (replay : ∀ x, mock ((matrix (path x)).toLin' x) = path x)
    (h : Vec m) (hpos : ∀ i, 0 ≤ h i) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1/2)
    (small : ∀ x∈box h, ∀ i, |((matrix (path x)).toLin' x) i-x i| ≤ η*h i)
    {E : Set (Vec m)} (hE : MeasurableSet E) :
    volume.real {x | x∈box h ∧ (matrix (path x)).toLin' x∈E} ≤
      volume.real (box h ∩ E) + 2*m*η*volume.real (box h) := by
  classical
  let F : Vec m → Vec m := fun x => (matrix (path x)).toLin' x
  let B := box h
  have Bm : MeasurableSet B := measurableSet_Icc
  have Bfin : volume B ≠ ⊤ := by
    change volume (Icc _ _) ≠ ⊤; rw [Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have Fm : Measurable F := by
    intro s hs
    have hh : F ⁻¹' s = ⋃ i, (path ⁻¹' {i}) ∩ ((matrix i).toLin' ⁻¹' s) := by
      ext x
      simp [F]
    rw [hh]
    exact MeasurableSet.iUnion (fun i => (cells i).inter ((matrix i).toLin'.continuous_of_finiteDimensional.measurable hs))
  let G := B ∩ F ⁻¹' E
  let H := G ∩ F ⁻¹' B
  have Hm : MeasurableSet H := (Bm.inter (Fm hE)).inter (Fm Bm)
  have HV : volume.real (F '' H) = volume.real H := congrArg ENNReal.toReal
    (adaptive_volume path mock cells matrix tri diag replay Hm)
  have Hin : F '' H ⊆ B ∩ E := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨hx.2,hx.1.2⟩
  have hbad : G \ (F ⁻¹' B) ⊆ {x | x∈B ∧ F x∉B} := by
    intro x hx; exact ⟨hx.1.1,hx.2⟩
  have HI := measureReal_mono (μ:=volume) Hin (measure_ne_top_of_subset inter_subset_left Bfin)
  have HB := measureReal_mono (μ:=volume) hbad (measure_ne_top_of_subset (fun x hx => hx.1) Bfin)
  have split := measureReal_inter_add_sdiff (μ:=volume) (s:=G) (Fm Bm)
    (measure_ne_top_of_subset inter_subset_left Bfin)
  have hboundary := boundary h hpos hη hη1 F small
  change _ ≤ 2*m*η*volume.real B at hboundary
  change volume.real H + _ = _ at split
  rw [HV] at HI
  change volume.real G ≤ _
  linarith

end
end GeometricWeights
