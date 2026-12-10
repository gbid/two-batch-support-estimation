import EvalClockBridge
import EvalPublicGrid
import EvalClockRectangle

/-! The confidence-sensitive rectangular lower bound for genuine numerical
two-batch policies. Private strategy randomness and the geometric grid point
are independent coordinates of the finite clock-program law. -/

namespace EvalFiniteCube

open Finset EvalPublicGrid EvalClockBridge
open ORClockPrior
open scoped Classical
noncomputable section

private def spread {T U : Type*} [Fintype U] (π : T → ℝ) (s : T × U) : ℝ :=
  π s.1 / Fintype.card U

private theorem spread_sum {T U : Type*} [Fintype T] [Fintype U] [Nonempty U]
    (π : T → ℝ) (norm : ∑ t,π t = 1) : ∑ s : T × U,spread π s = 1 := by
  have pos : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  simp [spread,Fintype.sum_prod_type,nsmul_eq_mul,←mul_div_assoc,pos.ne',norm]

private theorem mixed_upper {T U : Type*} [Fintype T] [Fintype U] [Nonempty U]
    (π : T → ℝ) (hp : ∀ t,0 ≤ π t) (norm : ∑ t,π t=1)
    (f a : T → U → ℝ) (η Q : ℝ)
    (approx : ∀ t, ∑ u, f t u ≤ ∑ u,a t u + Fintype.card U*η)
    (good : ∀ u, ∑ t,π t*a t u ≤ Q) :
    ∑ s : T × U, spread π s * f s.1 s.2 ≤ Q+η := by
  let c : ℝ := Fintype.card U
  have hc : 0<c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  have den (t : T) (u : U) : spread π (t,u)*f t u = (π t*f t u)/c := by
    unfold spread c; ring
  simp only [Fintype.sum_prod_type,den,←Finset.sum_div]
  apply (div_le_iff₀ hc).mpr
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => mul_le_mul_of_nonneg_left (approx t) (hp t))
  simp only [mul_add,mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,norm,one_mul] at H
  have hgood := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => good u)
  rw [Finset.sum_comm] at hgood
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hgood
  dsimp [c]
  nlinarith only [H,hgood]

private def estimateOnly {n m : ℕ} (p : EvalClock.Program n m (ℝ × ℕ)) : EvalClock.Program n m ℝ :=
  ⟨p.first,p.second,fun a b => (p.decode a b).1⟩

/-- This quantity is charged to the submitted two-batch expected width.
The additive three pays for the normalization row and the empty padding query. -/
def allowance (b : ℕ) (Q η : ℝ) := 2*(Q+2*b*η)+3

theorem rectangle {n M w b : ℕ} {d ε L Q δ η : ℝ}
    (g : Grid ((M+w)*n) b η) (hw : 1 ≤ w) (hm : w ≤ M)
    (hd : 0 < d) (he : 0 < ε) (he1 : ε ≤ 1/32) (hL : 16 ≤ L)
    (hQ : 0 ≤ Q) (hη : 0 ≤ η) (risk_tol : δ+η ≤ Real.exp (-L))
    (small : ∀ k < M+w, ORClockPrior.dyadic d k ≤ 1/16) (large : 32*L ≤ n*d*ε^2)
    (shift : 4 ≤ n*d) {T : Type*} [Fintype T] (π : T → ℝ) (p : T → SqrtEvalPolicy.Policy n ℝ)
    (hp : ∀ t, 0 ≤ π t) (norm : ∑ t,π t = 1)
    (bounded : ∀ t, (p t).first.length≤b ∧ ∀ h,((p t).second h).length≤b)
    (acc : ∀ i : g.Inputs, ∑ t,π t*ExactInput.risk
      (g.input (fun j => j.modNat) i) ε (p t) ≤ δ)
    (budget : ∀ i : g.Inputs, ∑ t,π t*ExactInput.expectedCost
      (g.input (fun j => j.modNat) i) (p t) ≤ Q) :
    M*w*L ≤ 256*(w:ℝ)^3*allowance b Q η + 32768*ε^2*M*allowance b Q η := by
  classical
  let : Nonempty g.Points := g.nonempty
  let label (j : Fin ((M+w)*n)) := j.modNat
  let S := T × g.Points
  let law : S → ℝ := spread π
  let rich (s : S) (m : ℕ) := program label (p s.1) (g.W s.2) b m
  let F (s : S) : EvalClock.Family n ℝ := fun m => estimateOnly (rich s m)
  have lawok (s : S) : 0 ≤ law s := div_nonneg (hp _) (Nat.cast_nonneg _)
  have lawn : ∑ s,law s = 1 := spread_sum π norm
  have proj (m : ℕ) (hm' : m ≤ M+w) (x : Fin n → Fin m → Bool) (s : S) :
      EvalClock.run (rich s m) x = result label (p s.1) b (clockBits ((M+w)*n) m x) (g.W s.2) :=
    run_actual _ _ _ _ _ (Nat.mul_le_mul_right _ hm') (bounded _).1 _
  have ok (m : ℕ) (hm' : m ≤ M+w) (x : Fin n → Fin m → Bool) :
      ∑ s, law s*TestingLower.errorIndicator ε (1+ORClockPrior.count n x) (EvalClock.run (F s m) x)
        ≤ Real.exp (-L) := by
    let bits := clockBits ((M+w)*n) m x
    let c := 1+ORClockPrior.count n x
    let pred (z : ℝ × ℕ) := ε*c < |z.1-c|
    have hc (u : g.Points) : (ExactInput.size (g.input label (bits,u)):ℝ) = c := by
      dsimp only [bits]
      rw [clockBits_eq_embed]
      exact ExactHardInputs.embed_size g.hD g.hR g.hP hm' x u
    have mix := mixed_upper π hp norm
      (fun t (u:g.Points) => SqrtEvalGrid.flag (pred (result label (p t) b bits (g.W u))))
      (fun t u => ExactInput.risk (g.input label (bits,u)) ε (p t)) η δ
      (fun t => by
        have h := g.event label bits (p t) (bounded t).1 (bounded t).2 pred
        simp only [ExactInput.risk,hc,SqrtEvalGrid.flag,pred] at h ⊢
        exact h)
      (fun u => acc (bits,u))
    apply le_trans _ (mix.trans risk_tol)
    apply Finset.sum_le_sum
    intro s _
    have eq : EvalClock.run (F s m) x = (EvalClock.run (rich s m) x).1 := rfl
    rw [eq,proj m hm' x s]
    change law s*TestingLower.errorIndicator ε c _ ≤ law s*SqrtEvalGrid.flag (pred _)
    simp only [TestingLower.errorIndicator,SqrtEvalGrid.flag,pred]
    split_ifs <;> first | rfl | linarith
  have expense (m : ℕ) (hm' : m ≤ M+w) (x : Fin n → Fin m → Bool) :
      ∑ s,law s*((EvalClock.run (rich s m) x).2:ℝ) ≤ Q+(2*b)*η := by
    let bits := clockBits ((M+w)*n) m x
    simp_rw [proj m hm' x]
    exact mixed_upper π hp norm _ (fun t u => ExactInput.expectedCost (g.input label (bits,u)) (p t))
      ((2*b)*η) Q
      (fun t => by simpa [mul_assoc] using g.cost label bits (p t) (bounded t).1 (bounded t).2)
      (fun u => budget (bits,u))
  let firstCap (s : S) : ℝ := 2*(p s.1).first.length+3
  let laterCap (m : ℕ) (s : S) (x : Fin n → Fin m → Bool) : ℝ := 2*(EvalClock.run (rich s m) x).2+3
  have affine (q : S → ℝ) : ∑ s,law s*(2*q s+3) = 2*(∑ s,law s*q s)+3 := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,lawn,one_mul,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro s _; ring
  refine EvalClock.rectangle_budget law F M w hw hm hd he he1 hL (Q:=allowance b Q η) (shift:=1)
    (by unfold allowance; positivity) lawok lawn small large (by simpa using shift) ok
    (fun s m h => first_prefix label (p s.1) (g.W s.2) b h) firstCap ?_ ?_ laterCap ?_ ?_
  · intro s x
    dsimp only [firstCap]
    exact_mod_cast first_cost label (p s.1) (g.W s.2) b (M+w) le_rfl x
  · have H := expense (M+w) le_rfl (fun _ _ => false)
    have hpt (s : S) : ((p s.1).first.length:ℝ) ≤
        (EvalClock.run (rich s (M+w)) (fun _ _ => false)).2 := by
      rw [proj _ le_rfl _ s]
      exact_mod_cast (Nat.le_add_right _ _)
    have low := Finset.sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_left (hpt s) (lawok s))
    change (∑ s,law s*(2*((p s.1).first.length:ℝ)+3)) ≤ _
    rw [affine]
    unfold allowance
    linarith
  · intro a ha s x y
    have hscope := Nat.mul_le_mul_right n (show a+1 ≤ M+w by omega)
    have hits := second_cost label (p s.1) (g.W s.2) b (a+1) hscope
      (EvalClock.history (rich s (a+1)) x) ((EvalClock.Clock n (a+1)).patch (EvalClock.history (rich s (a+1)) x) y)
    rw [width_is_cost _ _ _ _ _ hscope (bounded _).1] at hits
    dsimp only [laterCap]
    exact_mod_cast hits
  · intro a ha x
    change (∑ s,law s*(2*((EvalClock.run (rich s (a+1)) x).2:ℝ)+3)) ≤ _
    rw [affine]
    have := expense (a+1) (by omega) x
    unfold allowance
    linarith

end
end EvalFiniteCube
