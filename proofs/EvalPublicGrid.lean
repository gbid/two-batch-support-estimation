import EvalPolicyReplay
import ExactHardInputs
import SqrtEvalGrid

/-! Uniform comparison of a public exact policy and its clock simulation on
the same finite rational grid, for error events and expected submitted width. -/

namespace EvalPublicGrid

open ConditionalCompile ConditionalTransfer EvalSlotOracle EvalPolicyReplay
open SqrtEvalGrid (flag)
open ExactHardInputs (distribution)
open Finset
noncomputable section
open scoped Classical

variable {n G b : ℕ}

def result (label : Label G n) (p : SqrtEvalPolicy.Policy n ℝ) (b : ℕ)
    (x : Bits G) (v : PivotReplay.Vec G) :=
  SqrtEvalPolicy.observe b p (hist label (firstOnly label x) v (SqrtEvalPolicy.encode b p) (2*b))

structure Grid (G b : ℕ) (η : ℝ) where
  D : ℕ
  R : ℕ
  P : ℕ
  hD : 0 < D
  hR : 4*G+1 < R
  hP : 0 < P
  test : ∀ {n : ℕ} (label : Label G n) (x : Bits G) (p : SqrtEvalPolicy.Policy n ℝ),
    p.first.length ≤ b → (∀ h,(p.second h).length ≤ b) → ∀ E : ℝ×ℕ → Prop,
      let B := FiniteGrid.box P P (RationalMass.lengths (m:=G) D R)
      let W := RationalMass.weight (m:=G) D (RationalMass.gridDen G D R P)
      (∑ u∈B,flag (E (result label p b x (W u)))) ≤
        (∑ u∈B,SqrtEvalPolicy.payoff p (present label x) (weights label x (W u)) (fun z => flag (E z))) +
        B.card*η

theorem exists_grid (G b : ℕ) {η : ℝ} (hη : 0<η) : Nonempty (Grid G b η) := by
  classical
  obtain ⟨P,hP'⟩ := exists_nat_gt (max 2 ((2*(G:ℝ)+1)/η))
  have hP : 2≤P := by exact_mod_cast ((le_max_left _ _).trans hP'.le : (2:ℝ)≤P)
  have hp : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have herr : 2*(G:ℝ)+1 ≤ η*P := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hP'.le); linarith
  obtain ⟨D,R,hD,hR,comp⟩ := public_oracle_simulation (m:=G) hP (2*b)
  refine ⟨⟨D,R,P,hD,hR,by omega,?_⟩⟩
  intro n label x p h1 h2 E
  let B := FiniteGrid.box P P (RationalMass.lengths (m:=G) D R)
  let W := RationalMass.weight (m:=G) D (RationalMass.gridDen G D R P)
  let out := fun u => result label p b x (W u)
  let bad := fun u => flag (E (out u))
  let good := fun u => ¬E (out u)
  have gtru (u) : trueEvent (present label x) (weights label x (W u)) (SqrtEvalPolicy.encode b p)
      (fun h => ¬E (SqrtEvalPolicy.observe b p h)) [] (2*b) =
      1-SqrtEvalPolicy.payoff p (present label x) (weights label x (W u)) (fun z => flag (E z)) :=
    by
      let F := fun h => ¬E (SqrtEvalPolicy.observe b p h)
      have decEq (d₁ d₂ : DecidablePred F) :
          @trueEvent n (present label x) (weights label x (W u)) (SqrtEvalPolicy.encode b p)
            F d₁ [] (2*b) =
          @trueEvent n (present label x) (weights label x (W u)) (SqrtEvalPolicy.encode b p)
            F d₂ [] (2*b) := by rw [Subsingleton.elim d₁ d₂]
      exact (decEq _ (fun h => Classical.propDecidable (F h))).trans
        ((SqrtEvalPolicy.true_encoded b p h1 h2 (present label x) (weights label x (W u))
          (fun z => ¬E z)).trans (SqrtEvalGrid.payoff_compl ..))

  have count : ((B.filter good).card:ℝ) = B.card-∑ u∈B,bad u := by
    have e (u) : (if good u then (1:ℝ) else 0) = 1-bad u := by
      by_cases h : E (out u) <;> simp [good,bad,flag,h]
    calc
      _ = ∑ u∈B,if good u then (1:ℝ) else 0 := (Finset.sum_boole good B).symm
      _ = _ := by simp_rw [e]; simp [Finset.sum_sub_distrib]
  have bound := comp label x (SqrtEvalPolicy.encode b p) (fun h => ¬E (SqrtEvalPolicy.observe b p h))
  have eq (u) : out u = SqrtEvalPolicy.observe b p
      ((mockTrace (firstOnly label x) (W u) (liftPolicy label (SqrtEvalPolicy.encode b p)) (2*b)).map
        (mapReply label)) := by simp [out,result,hist_mock]
  change (∑ u∈B, trueEvent (present label x) (weights label x (W u))
    (SqrtEvalPolicy.encode b p) (fun h => ¬E (SqrtEvalPolicy.observe b p h)) [] (2*b))*P ≤ _ at bound
  simp_rw [gtru] at bound
  have heq : (B.filter (fun v => ¬E (SqrtEvalPolicy.observe b p
      ((mockTrace (firstOnly label x) (W v) (liftPolicy label (SqrtEvalPolicy.encode b p)) (2*b)).map
        (mapReply label))))) = B.filter good := by
    apply Finset.filter_congr
    intro v _
    change (¬ E _) ↔ ¬E (out v)
    rw [eq v]
  rw [heq] at bound
  change _ ≤ (B.filter good).card*P+(2*(G:ℝ)+1)*B.card at bound
  rw [count,Finset.sum_sub_distrib] at bound
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at bound
  change (∑ u∈B,bad u) ≤ _
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [bound,mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg B.card : (0:ℝ)≤B.card)]

namespace Grid
variable {η : ℝ} (g : Grid G b η)

abbrev Points := ExactHardInputs.Grid G g.D g.R g.P
abbrev Inputs := ExactHardInputs.Family G g.D g.R g.P

def W (u : g.Points) := RationalMass.weight (m:=G) g.D (RationalMass.gridDen G g.D g.R g.P) u.val

def input (label : Label G n) : g.Inputs → ExactInput.Distribution n := distribution g.hD g.hR g.hP label

theorem nonempty : Nonempty g.Points := by
  apply Finset.nonempty_coe_sort.mpr
  apply Finset.card_pos.mp
  rw [FiniteGrid.card_box]
  exact Nat.mul_pos (Nat.pow_pos g.hP) (Finset.prod_pos (fun i _ => by
    unfold RationalMass.lengths; positivity [g.hD, (show 0<g.R by have := g.hR; omega)]))

theorem event (label : Label G n) (x : Bits G) (p : SqrtEvalPolicy.Policy n ℝ)
    (h1 : p.first.length≤b) (h2 : ∀ h,(p.second h).length≤b) (E : ℝ×ℕ→Prop) :
    (∑ u : g.Points, flag (E (result label p b x (g.W u)))) ≤
      (∑ u : g.Points, ExactInput.payoff (g.input label (x,u)) p (fun z => flag (E z))) +
        Fintype.card g.Points*η := by
  let B := FiniteGrid.box g.P g.P (RationalMass.lengths (m:=G) g.D g.R)
  let w := RationalMass.weight (m:=G) g.D (RationalMass.gridDen G g.D g.R g.P)
  let f u := flag (E (result label p b x (w u)))
  let z u := SqrtEvalPolicy.payoff p (present label x) (weights label x (w u)) (fun v => flag (E v))
  change (∑ u : B, f u.val) ≤ (∑ u : B,z u.val) + Fintype.card B*η
  rw [Finset.sum_coe_sort B f,Finset.sum_coe_sort B z,Fintype.card_coe]
  exact g.test label x p h1 h2 E

theorem cost (label : Label G n) (x : Bits G) (p : SqrtEvalPolicy.Policy n ℝ)
    (h1 : p.first.length≤b) (h2 : ∀ h,(p.second h).length≤b) :
    (∑ u : g.Points, ((result label p b x (g.W u)).2:ℝ)) ≤
      (∑ u : g.Points, ExactInput.expectedCost (g.input label (x,u)) p) +
        Fintype.card g.Points*(2*b)*η := by
  classical
  let tail (i : ℕ) (z : ℝ×ℕ) := flag (i<z.2)
  have cnt (z : ℝ×ℕ) (hz : z.2≤2*b) : (∑ i∈range (2*b),tail i z)=(z.2:ℝ) := by
    have hr : (range (2*b)).filter (· < z.2) = range z.2 := by ext i; simp; omega
    calc
      _ = ∑ i∈range (2*b),if i < z.2 then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro i _; by_cases hi : i < z.2 <;> simp [tail,flag,hi]
      _ = _ := by rw [Finset.sum_boole,hr,Finset.card_range]
  have obs (u : g.Points) : (∑ i∈range (2*b),tail i (result label p b x (g.W u))) =
      ((result label p b x (g.W u)).2:ℝ) := by
    apply cnt
    change p.first.length+(p.second _).length ≤ 2*b
    exact (Nat.add_le_add h1 (h2 _)).trans (by omega)
  have truth (u : g.Points) : (∑ i∈range (2*b),ExactInput.payoff (g.input label (x,u)) p (tail i)) =
      ExactInput.expectedCost (g.input label (x,u)) p := by
    unfold ExactInput.payoff ExactInput.expectedCost
    rw [←SqrtEvalGrid.payoff_sum]
    apply SqrtEvalPolicy.batch_congr; intro h _
    apply SqrtEvalPolicy.batch_congr; intro rs _
    apply cnt
    exact (Nat.add_le_add h1 (h2 _)).trans (by omega)
  have e := Finset.sum_le_sum (s:=range (2*b)) (fun i _ => g.event label x p h1 h2 (fun z => i<z.2))
  change (∑ i∈range (2*b),∑ u : g.Points,tail i (result label p b x (g.W u))) ≤
    ∑ i∈range (2*b),((∑ u : g.Points,ExactInput.payoff (g.input label (x,u)) p (tail i))+
      Fintype.card g.Points*η) at e
  rw [Finset.sum_comm,Finset.sum_add_distrib,Finset.sum_comm (s:=range (2*b)) (t:=univ)] at e
  simp only [obs,truth,Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_mul,Nat.cast_ofNat] at e
  linarith

end Grid
end
end EvalPublicGrid
