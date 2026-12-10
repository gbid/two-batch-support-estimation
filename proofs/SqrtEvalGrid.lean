import ExactInput
import SqrtEvalCompiler
import NumericPrecision

/-! A fixed finite family of genuine geometric distributions simultaneously
transfers every two-batch policy's output events and expected submitted width.
The grid is chosen independently of the policy and the law of its randomness. -/
namespace SqrtEvalGrid
open SqrtEvalPolicy ConditionalCompile ConditionalTransfer ConditionalMass PivotReplay
open scoped Classical
noncomputable section

abbrev Mask (m : ℕ) := Fin m → Bool
abbrev Point (m : ℕ) := Fin m → ℤ

def flag (E : Prop) : ℝ := if E then 1 else 0

def result {m : ℕ} (b : ℕ) (p : SqrtEvalPolicy.Policy m ℝ) (x : Mask m) (w : Vec m) :=
  observe b p (mockTrace x w (encode b p) (2*b))

private theorem lin_batch {m : ℕ} (x : Mask m) (w : Vec m) (qs : List (Query m))
    (f g : List (Reply m) → ℝ) (u v : ℝ) :
    batch x w qs (fun rs => u*f rs+v*g rs) = u*batch x w qs f+v*batch x w qs g := by
  induction qs generalizing f g with
  | nil => rfl
  | cons q qs ih =>
    simp only [batch]; rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [ih (fun rs => f (reported x w q a::rs)) (fun rs => g (reported x w q a::rs))]; ring

theorem payoff_linear {m : ℕ} (p : SqrtEvalPolicy.Policy m ℝ) (x : Mask m) (w : Vec m)
    (f g : ℝ×ℕ→ℝ) (u v : ℝ) :
    payoff p x w (fun z => u*f z+v*g z)=u*payoff p x w f+v*payoff p x w g := by
  unfold payoff
  simp_rw [lin_batch]

theorem payoff_const {m : ℕ} (p : SqrtEvalPolicy.Policy m ℝ) (x : Mask m) (w : Vec m) (c : ℝ) :
    payoff p x w (fun _ => c)=c := by simp [payoff,batch_const]

theorem payoff_compl {m : ℕ} (p : SqrtEvalPolicy.Policy m ℝ) (x : Mask m) (w : Vec m) (E : ℝ×ℕ→Prop) :
    payoff p x w (fun z => flag (¬E z)) = 1-payoff p x w (fun z => flag (E z)) := by
  have h (z : ℝ×ℕ) : flag (¬E z) = 1*1+(-1)*flag (E z) := by by_cases hz : E z <;> simp [flag,hz]
  simp_rw [h,payoff_linear,payoff_const]; ring

theorem payoff_sum {m : ℕ} {I : Type} (p : SqrtEvalPolicy.Policy m ℝ) (x : Mask m) (w : Vec m)
    (s : Finset I) (f : I→ℝ×ℕ→ℝ) : payoff p x w (fun z => ∑ i∈s,f i z)=∑ i∈s,payoff p x w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [payoff_const]
  | @insert a s ha ih =>
    have he := payoff_linear p x w (f a) (fun z => ∑ i∈s,f i z) 1 1
    simpa [ha,ih] using he

private theorem geo_anchor {m R : ℕ} (hr : 4*m+1<R) (x : Mask m) (w : Vec m)
    (hw : w∈GeometricWeights.box (MassSimulation.geom (R:ℝ)⁻¹)) : 0 < anchor x w := by
  have hR : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hκ := inv_pos.mpr hR
  have hκ1 : (R:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hR).mpr (by exact_mod_cast (show 1≤R by omega))
  have hs : 4*(m:ℝ)*(R:ℝ)⁻¹≤1 := by
    rw [←div_eq_mul_inv]; exact (div_le_one hR).mpr (by exact_mod_cast (show 4*m≤R by omega))
  have hn := nonnegative_mass hκ.le hκ1 hs x w hw ⟨true,∅⟩
  have h0 := zero_returns_failure hκ hκ1 hs x w hw ⟨true,∅⟩
  simp [mass,markedSum,trueCanonicalName] at hn h0
  exact lt_of_le_of_ne hn (Ne.symm h0)

/-- `inputs` supplies genuine normalized weights, including a positive
anchor. `test` compares a virtual run and the honestly sampled distribution. -/
structure Grid (m b : ℕ) (η : ℝ) where
  B : Finset (Point m)
  nonempty : B.Nonempty
  W : Point m → Vec m
  inputs : Mask m → Point m → ExactInput.Distribution m
  active : ∀ x v, v∈B → (inputs x v).active=x
  weight : ∀ x v, v∈B → (inputs x v).weight=W v
  cardinality : ∀ x v, v∈B → ExactInput.size (inputs x v)=1+(available x Finset.univ).card
  test : ∀ x (p : SqrtEvalPolicy.Policy m ℝ), p.first.length≤b → (∀ h,(p.second h).length≤b) → ∀ E : ℝ×ℕ→Prop,
    (∑ v∈B,flag (E (result b p x (W v)))) ≤ (∑ v∈B,payoff p x (W v) (fun z => flag (E z)))+B.card*η

/-- Finite hard weights can be fixed before seeing any randomized policy. -/
theorem exists_grid (m b : ℕ) {η : ℝ} (hη : 0<η) : Nonempty (Grid m b η) := by
  classical
  obtain ⟨P,hP'⟩ := exists_nat_gt (max 2 ((2*(m:ℝ)+1)/η))
  have hP : 2≤P := by exact_mod_cast ((le_max_left _ _).trans hP'.le : (2:ℝ)≤P)
  have hp : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have herr : 2*(m:ℝ)+1 ≤ η*P := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hP'.le); linarith
  obtain ⟨D,R,hD,hR,comp⟩ := true_oracle_simulation (m:=m) hP (2*b)
  let B := FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)
  let W := RationalMass.weight (m:=m) D (RationalMass.gridDen m D R P)
  have hp' : 0<P := by omega
  have hr : 0<R := by omega
  have hn : 0<B.card := by
    change 0<(FiniteGrid.box P P (RationalMass.lengths (m:=m) D R)).card; rw [FiniteGrid.card_box]
    exact Nat.mul_pos (Nat.pow_pos hp') (Finset.prod_pos (fun i _ => by unfold RationalMass.lengths; positivity))
  have valid (v : Point m) (hv : v∈B) := RationalMass.weights_in_box hD (show 0<R by omega) hp' v hv
  let input (x : Mask m) (v : Point m) : ExactInput.Distribution m := if hv : v∈B then
    ⟨x,W v,fun i _ => (pow_pos (inv_pos.mpr (by exact_mod_cast (show 0<R by omega) : 0<(R:ℝ))) _).trans_le ((valid v hv).1 i),
      by have h := geo_anchor hR x (W v) (valid v hv); unfold anchor at h; linarith⟩
    else ExactInput.make 0 (by simp) (by simp)
  refine ⟨⟨B,Finset.card_pos.mp hn,W,input,?_,?_,?_,?_⟩⟩
  · intro x v hv; simp [input,hv]
  · intro x v hv; simp [input,hv]
  · intro x v hv; simp [input,hv,ExactInput.size,geo_anchor hR x (W v) (valid v hv),Nat.add_comm]
  · intro x p h1 h2 E
    let outcome := fun v => result b p x (W v)
    let bad := fun v => flag (E (outcome v))
    let good := fun v => ¬E (outcome v)
    have low (v : Point m) : trueEvent x (W v) (encode b p) (fun hist => ¬E (observe b p hist)) [] (2*b) =
        1-payoff p x (W v) (fun z => flag (E z)) := by
      convert (true_encoded b p h1 h2 x (W v) (fun z => ¬E z)).trans (payoff_compl ..) using 1; congr!
    have high : ((B.filter good).card:ℝ) = B.card-∑ v∈B,bad v := by
      have he (v : Point m) : (if good v then (1:ℝ) else 0) = 1-bad v := by by_cases hh : E (outcome v) <;> simp [good,bad,flag,hh]
      calc
        _ = ∑ v∈B,if good v then (1:ℝ) else 0 := (Finset.sum_boole good B).symm
        _ = _ := by simp_rw [he]; simp [Finset.sum_sub_distrib]
    have h := comp x (encode b p) (fun hist => ¬E (observe b p hist))
    change (∑ v∈B, trueEvent x (W v) (encode b p) (fun hist => ¬E (observe b p hist)) [] (2*b))*(P:ℝ) ≤
      (B.filter good).card*P+(2*m+1)*B.card at h
    simp_rw [low] at h; rw [high,Finset.sum_sub_distrib] at h; simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    change (∑ v∈B,bad v) ≤ _
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [h,mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg B.card : (0:ℝ)≤B.card)]

/-- Sum the tail comparisons for the integer-valued width. -/
theorem Grid.cost {m b : ℕ} {η : ℝ} (g : Grid m b η) (x : Mask m) (p : SqrtEvalPolicy.Policy m ℝ)
    (h1 : p.first.length≤b) (h2 : ∀ h,(p.second h).length≤b) :
    (∑ v∈g.B,((result b p x (g.W v)).2:ℝ)) ≤
      (∑ v∈g.B,payoff p x (g.W v) (fun z => (z.2:ℝ)))+g.B.card*(2*b)*η := by
  let tail (i : ℕ) (z : ℝ×ℕ) := flag (i<z.2)
  have count (z : ℝ×ℕ) (h : z.2≤2*b) : (∑ i∈Finset.range (2*b),tail i z)=(z.2:ℝ) := by
    have hr : (Finset.range (2*b)).filter (fun i => i<z.2) = Finset.range z.2 := by ext i; simp; omega
    calc
      (∑ i∈Finset.range (2*b),tail i z) = ∑ i∈Finset.range (2*b), if i<z.2 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro i _; by_cases hh : i<z.2 <;> simp [tail,flag,hh]
      _ = (((Finset.range (2*b)).filter (fun i => i<z.2)).card:ℝ) := Finset.sum_boole (fun i => i<z.2) _
      _ = _ := by rw [hr,Finset.card_range]
  have mock (v : Point m) : (∑ i∈Finset.range (2*b),tail i (result b p x (g.W v))) = (result b p x (g.W v)).2 := by
    apply count
    change p.first.length+(p.second _).length ≤ 2*b
    have hh := h2 (firstHistory p (mockTrace x (g.W v) (encode b p) (2*b))); omega
  have honest (v : Point m) : (∑ i∈Finset.range (2*b),payoff p x (g.W v) (tail i)) = payoff p x (g.W v) (fun z => (z.2:ℝ)) := by
    rw [←payoff_sum]; apply batch_congr; intro h _; apply batch_congr; intro k _
    apply count; have hh := h2 h; dsimp; omega
  have hh := Finset.sum_le_sum (s:=Finset.range (2*b)) (fun i _ => g.test x p h1 h2 (fun z => i<z.2))
  change (∑ i∈Finset.range (2*b),∑ v∈g.B,tail i (result b p x (g.W v))) ≤
    ∑ i∈Finset.range (2*b),((∑ v∈g.B,payoff p x (g.W v) (tail i))+g.B.card*η) at hh
  rw [Finset.sum_comm,Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.range (2*b)) (t:=g.B)] at hh
  simp only [mock,honest,Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith

end
end SqrtEvalGrid
