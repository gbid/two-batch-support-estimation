import SqrtEvalGrid
import SqrtPrecision

/-! Finite hard families for the precision term of exact numerical EVAL,
with expected submitted widths rather than a deterministic query budget. -/
namespace SqrtEvalPrecision
open SqrtEvalPolicy SqrtEvalGrid SqrtEvalCompiler ConditionalMass
open TestingLower (Bits Estimator estimatorExpect shiftedCount errorIndicator)
open scoped Classical
noncomputable section

/-- The order of quantifiers fixes all genuine input distributions before
a randomized policy or its finite seed law is specified. -/
def family {m b : ℕ} {η : ℝ} (g : Grid m b η) : Finset (ExactInput.Distribution m) :=
  Finset.univ.biUnion (fun x : Mask m => g.B.image (g.inputs x))

theorem mem_family {m b : ℕ} {η : ℝ} (g : Grid m b η) (x : Mask m) {v : Point m} (hv : v∈g.B) :
    g.inputs x v ∈ family g := Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_image_of_mem _ hv⟩

private theorem weighted {A I : Type} [Fintype A] (π : A→ℝ) (pos : ∀ a,0≤π a) (norm : ∑ a,π a=1)
    (B : Finset I) (f g : A→I→ℝ) {d e : ℝ}
    (rows : ∀ a,(∑ i∈B,f a i) ≤ (∑ i∈B,g a i)+B.card*e)
    (cols : ∀ i∈B,(∑ a,π a*g a i) ≤ d) :
    (∑ a,π a* ∑ i∈B,f a i) ≤ B.card*(d+e) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (rows a) (pos a))
  have he : (∑ a,π a* ∑ i∈B,g a i) = ∑ i∈B,∑ a,π a*g a i := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,norm,one_mul,he] at h
  have hh := Finset.sum_le_sum cols
  simp only [Finset.sum_const,nsmul_eq_mul] at hh
  linarith

/-- Transfer risk and expected cost on the same virtual grid for each mask. -/
theorem mock_bounds {m b : ℕ} {η ε δ Q : ℝ} (g : Grid m b η) {A : Type} [Fintype A]
    (π : A→ℝ) (pos : ∀ a,0≤π a) (norm : ∑ a,π a=1) (p : A→Policy m ℝ)
    (h1 : ∀ a,(p a).first.length≤b) (h2 : ∀ a h,((p a).second h).length≤b)
    (risk : ∀ D ∈ family g,(∑ a,π a*ExactInput.risk D ε (p a)) ≤ δ)
    (cost : ∀ D ∈ family g,(∑ a,π a*ExactInput.expectedCost D (p a)) ≤ Q) (x : Mask m) :
    let d : ℝ := 1+(available x Finset.univ).card
    (∑ a,π a*∑ v∈g.B,errorIndicator ε d (result b (p a) x (g.W v)).1) ≤ g.B.card*(δ+η) ∧
    (∑ a,π a*∑ v∈g.B,((result b (p a) x (g.W v)).2:ℝ)) ≤ g.B.card*(Q+(2*b)*η) := by
  let d : ℝ := 1+(available x Finset.univ).card
  let E := fun (z : ℝ×ℕ) => ε*d < |z.1-d|
  have err (z : ℝ×ℕ) : flag (E z)=errorIndicator ε d z.1 := by
    by_cases hz : |z.1-d| ≤ ε*d <;> simp [E,flag,errorIndicator,hz,←not_le]
  constructor
  · apply weighted π pos norm g.B _ (fun a v => payoff (p a) x (g.W v) (fun z => flag (E z)))
    · intro a; simpa only [err] using g.test x (p a) (h1 a) (h2 a) E
    · intro v hv
      have hh := risk (g.inputs x v) (mem_family g x hv)
      simpa only [ExactInput.risk,ExactInput.payoff,g.active x v hv,g.weight x v hv,g.cardinality x v hv,Nat.cast_add,
        Nat.cast_one,d,E,flag] using hh
  · apply weighted π pos norm g.B _ (fun a v => payoff (p a) x (g.W v) (fun z => (z.2:ℝ)))
    · intro a; simpa only [mul_assoc] using g.cost x (p a) (h1 a) (h2 a)
    · intro v hv; simpa only [ExactInput.expectedCost,ExactInput.payoff,g.active x v hv,g.weight x v hv] using
        cost (g.inputs x v) (mem_family g x hv)

/-- Some finite set of normalized inputs witnesses the saturated precision
bound, including arbitrary finite seed mixtures and both random widths. -/
theorem finite_hard {m : ℕ} (hm : 0 < m) {ε δ : ℝ} (hε : 0<ε) (he : ε≤1/32) (hδ : 0<δ) (hd : δ≤1/16) :
    ∃ F : Finset (ExactInput.Distribution m), ∀ {A : Type} [Fintype A]
      (π : A→ℝ) (_ : ∀ a,0≤π a) (_ : ∑ a,π a=1) (pol : A→Policy m ℝ) (Q : ℝ),
      (∀ D ∈ F,(∑ a,π a*ExactInput.risk D ε (pol a)) ≤ δ) →
      (∀ D ∈ F,(∑ a,π a*ExactInput.expectedCost D (pol a)) ≤ Q) →
      min (m:ℝ) (Real.log (1/δ)/ε^2) ≤ 60000*Q := by
  classical
  let b := m+1
  let T := min (m:ℝ) (Real.log (1/(2*δ))/ε^2)
  have ht : 0<T := lt_min (by exact_mod_cast hm) (div_pos (Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))) (by positivity))
  let η := min δ (T/(100000*((2*b:ℝ)+1)))
  have hη : 0<η := lt_min hδ (by positivity)
  obtain ⟨g⟩ := exists_grid m b hη
  refine ⟨family g,?_⟩
  intro A _ π pos norm pol Q risk cost
  let p := fun a => ExactInput.capped (pol a)
  have h1 (a : A) : (p a).first.length≤b := (ExactInput.capped_widths _).1
  have h2 (a : A) h : ((p a).second h).length≤b := (ExactInput.capped_widths _).2 _
  have rk (D : ExactInput.Distribution m) (hD : D∈family g) : (∑ a,π a*ExactInput.risk D ε (p a)) ≤ δ :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (ExactInput.capped_risk D hε.le (pol a)) (pos a))).trans (risk D hD)
  have ck (D : ExactInput.Distribution m) (hD : D∈family g) : (∑ a,π a*ExactInput.expectedCost D (p a)) ≤ Q :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (ExactInput.capped_cost D (pol a)) (pos a))).trans (cost D hD)
  let J : Finset (A×Point m) := Finset.univ ×ˢ g.B
  let weight (av : A×Point m) := π av.1
  let E (av : A×Point m) := compiler (g.W av.2) b (p av.1)
  obtain ⟨all,hall⟩ := NumericPrecision.realize weight (fun av => pos av.1) E J
  have hp : 0<(g.B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr g.nonempty
  have total : ∑ av∈J,weight av=(g.B.card:ℝ) := by
    simp only [J,weight,Finset.sum_product,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,norm,mul_one]
  have law (x : Bits) (f : ℝ→ℕ→ℝ) :
      g.B.card*estimatorExpect all x f 0 = ∑ a,π a*∑ v∈g.B,
        f (result b (p a) (FirstActivePrecision.restrict x) (g.W v)).1 (3*(result b (p a) (FirstActivePrecision.restrict x) (g.W v)).2) := by
    simpa only [total,J,weight,E,Finset.sum_product,compiler_correct _ _ _ _ (h1 _) (h2 _),Nat.zero_add,result,
      Finset.mul_sum] using hall x f 0
  have acc (x : Bits) : estimatorExpect all x (fun z _ => errorIndicator ε (shiftedCount m 1 x) z) 0 ≤ 2*δ := by
    apply (mul_le_mul_iff_right₀ hp).mp; rw [law]
    have hh := (mock_bounds g π pos norm p h1 h2 rk ck (FirstActivePrecision.restrict x)).1
    have hη' : η≤δ := min_le_left _ _
    apply (by simpa only [shiftedCount,FirstActivePrecision.count_eq] using hh : _ ≤ g.B.card*(δ+η)).trans
    apply mul_le_mul_of_nonneg_left _ hp.le; linarith
  obtain ⟨x,hx⟩ := SqrtPrecision.saturated_shift all (by norm_num : (0:ℝ)≤1) (by exact_mod_cast hm : 1≤(m:ℝ))
    hε he (by positivity : 0<2*δ) (by linarith) acc
  have hc : estimatorExpect all x (fun _ k => (k:ℝ)) 0 ≤ 3*(Q+(2*b)*η) := by
    apply (mul_le_mul_iff_right₀ hp).mp; rw [law]
    have hh := (mock_bounds g π pos norm p h1 h2 rk ck (FirstActivePrecision.restrict x)).2
    simp only [Nat.cast_mul,Nat.cast_ofNat,←Finset.mul_sum] at *
    have move (a : A) : π a*(3*∑ v∈g.B,((result b (p a) (FirstActivePrecision.restrict x) (g.W v)).2:ℝ)) =
        3*(π a*∑ v∈g.B,((result b (p a) (FirstActivePrecision.restrict x) (g.W v)).2:ℝ)) := by ring
    simp only [move,←Finset.mul_sum]; nlinarith only [hh]
  have ηsmall := (le_div_iff₀ (by positivity : 0<100000*((2*b:ℝ)+1))).mp (min_le_right δ (T/(100000*((2*b:ℝ)+1))))
  change T ≤ 5000*estimatorExpect all x (fun _ k => (k:ℝ)) 0 at hx
  have TT : T≤20000*Q := by change η*(100000*((2*b:ℝ)+1)) ≤ T at ηsmall; nlinarith
  have log2 : 2*Real.log 2 ≤ Real.log (1/δ) := by
    have hh : (2:ℝ)^2 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by norm_num; linarith)
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) hh
  have ld : Real.log (1/(2*δ))=Real.log (1/δ)-Real.log 2 := by
    simp only [one_div,Real.log_inv,Real.log_mul (by norm_num : (2:ℝ)≠0) hδ.ne']; ring
  have cmp : min (m:ℝ) (Real.log (1/δ)/ε^2) ≤ 2*T := by
    dsimp only [T]; rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    apply le_min
    · exact (min_le_left _ _).trans (by have := Nat.cast_nonneg (α:=ℝ) m; linarith)
    · apply (min_le_right _ _).trans
      rw [←mul_div_assoc,ld]; apply div_le_div_of_nonneg_right _ (sq_nonneg _); linarith
  linarith

end
end SqrtEvalPrecision
