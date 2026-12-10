import SqrtEvalTests
import SqrtEvalMaster
import Mathlib.Data.Nat.Log

/-! Full precision and dimension lower bound for expected two-batch numerical
EVAL, witnessed by a fixed finite set of genuine public distributions. -/
namespace SqrtEvalRate
open SqrtEvalPolicy SqrtEvalGrid SqrtEvalPrecision SqrtEvalTests
open scoped Classical
noncomputable section

private theorem mixed_dyadic {m b c J u : ℕ} {S : Type} [Fintype S] {ε δ Q η : ℝ} (g : Grid m b η)
    (π : S→ℝ) (pos : ∀ s,0≤π s) (norm : ∑ s,π s=1) (p : S→Policy m ℝ)
    (h1 : ∀ s,(p s).first.length≤b) (h2 : ∀ s h,((p s).second h).length≤b)
    (hε : 0<ε) (he : ε≤1/32) (hδ : 0<δ) (hd : δ≤1/16) (hc : 0<c) (hu : 2≤u)
    (fits : u*2^J ≤ m) (large : Real.exp (-(u:ℝ)*(ε/4)^2) ≤ δ) (hη : η≤δ)
    (allowance : Q+(2*b)*η ≤ c/16)
    (risk : ∀ D ∈ family g,(∑ a,π a*ExactInput.risk D ε (p a)) ≤ δ)
    (cost : ∀ D ∈ family g,(∑ a,π a*ExactInput.expectedCost D (p a)) ≤ Q) :
    J*Real.log (1/(3*δ)) ≤ 4096*ε^2*(32*((c:ℝ)+1)^2) := by
  let tape := S × {v // v ∈ g.B}
  let mass : tape→ℝ := fun av => π av.1/g.B.card
  let run (s : tape) (x : Mask m) := result b (p s.1) x (g.W s.2.val)
  have hp : 0<(g.B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr g.nonempty
  have expansion (f : S → Point m → ℝ) :
      (∑ s : tape,mass s*f s.1 s.2.val) = (∑ a,π a*∑ v∈g.B,f a v)/g.B.card := by
    simp only [tape,mass,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_div];
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_coe_sort g.B (fun v => π a / g.B.card * f a v)]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  have pm (s : tape) : 0 ≤ mass s := div_nonneg (pos _) hp.le
  have ps : ∑ s,mass s = 1 := by
    have hh := expansion (fun _ _ => 1)
    simpa [←Finset.sum_mul,norm,hp.ne'] using hh
  let tr (s : tape) := (SqrtEvalMaster.master (p s.1) (g.W s.2.val) b c (h1 _)).choose
  have spec (s : tape) := (SqrtEvalMaster.master (p s.1) (g.W s.2.val) b c (h1 _)).choose_spec
  have rk (x : Mask m) : (∑ s,mass s*TestingLower.errorIndicator ε (size x) (run s x).1) ≤ 2*δ := by
    rw [show (∑ s,mass s*TestingLower.errorIndicator ε (size x) (run s x).1) = _ from
      expansion (fun a v => TestingLower.errorIndicator ε (size x) (result b (p a) x (g.W v)).1)]
    apply (div_le_iff₀ hp).mpr
    have hh := (mock_bounds g π pos norm p h1 h2 risk cost x).1
    change (∑ a,π a* ∑ v∈g.B,TestingLower.errorIndicator ε (size x) (result b (p a) x (g.W v)).1) ≤ _ at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left hη hp.le]
  have ck (x : Mask m) : (∑ s,mass s*((run s x).2:ℝ)) ≤ c/16 := by
    rw [show (∑ s,mass s*((run s x).2:ℝ))=_ from expansion (fun a v => ((result b (p a) x (g.W v)).2:ℝ))]
    apply (div_le_iff₀ hp).mpr
    have hh := (mock_bounds g π pos norm p h1 h2 risk cost x).2
    nlinarith only [hh,mul_le_mul_of_nonneg_left allowance hp.le]
  have hh := dyadic_info mass pm ps run tr hε he hδ hd hc hu fits large rk ck (fun s => (spec s).1)
    (fun s rates f => (spec s).2 rates f)
  exact_mod_cast hh

/-- The probability and cost guarantees are required only on `F`. This
permits taking finite profiles of unrestricted private seed distributions. -/
theorem finite_hard {m : ℕ} (hm : 0 < m) {ε δ : ℝ} (hε : 0<ε) (he : ε≤1/32) (hδ : 0<δ) (hd : δ≤1/16) :
    ∃ F : Finset (ExactInput.Distribution m), ∀ {S : Type} [Fintype S]
      (π : S→ℝ) (_ : ∀ a,0≤π a) (_ : ∑ a,π a=1) (pol : S→Policy m ℝ) (Q : ℝ) (_ : 0≤Q),
      (∀ D ∈ F,(∑ a,π a*ExactInput.risk D ε (pol a)) ≤ δ) →
      (∀ D ∈ F,(∑ a,π a*ExactInput.expectedCost D (pol a)) ≤ Q) →
      let A := Real.log (1/δ)/ε^2
      let n : ℝ := m+1
      let M := 1+max 0 (Real.log (n/A))
      min n (max A (Real.sqrt (A*M))) ≤ 600000000*Q := by
  classical
  let b := m+1
  let η := min δ (1/((2*b:ℝ)+1))
  have epos : 0<η := lt_min hδ (by positivity)
  obtain ⟨g⟩ := exists_grid m b epos
  obtain ⟨F,precF⟩ := SqrtEvalPrecision.finite_hard hm hε he hδ hd
  refine ⟨F ∪ family g,?_⟩
  intro S _ π pos norm pol Q hQ risk cost
  let L := Real.log (1/δ)
  let A := L/ε^2
  let n : ℝ := m+1
  let M := 1+max 0 (Real.log (n/A))
  change min n (max A (Real.sqrt (A*M))) ≤ _
  have prec : min (m:ℝ) A ≤ 60000*Q := precF π pos norm pol Q
    (fun D h => risk D (Finset.mem_union_left _ h)) (fun D h => cost D (Finset.mem_union_left _ h))
  have he2 : 0 < ε^2 := by positivity
  have hL : 1-δ ≤ L := by
    have hl := Real.log_le_sub_one_of_pos hδ
    simp only [L,one_div,Real.log_inv]; linarith
  have hA : 1 ≤ A := by
    rw [show A=L/ε^2 by rfl,le_div_iff₀ he2]
    have he' := mul_le_mul he he hε.le (by norm_num : (0:ℝ)≤1/32); nlinarith
  have hAp : 0<A := by linarith
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  by_cases small : (m:ℝ) ≤ A
  · rw [min_eq_left small] at prec
    exact (min_le_left _ _).trans (by dsimp only [n]; linarith)
  rw [min_eq_right (le_of_not_ge small)] at prec
  let u := ⌈16*A⌉₊
  have ulo : 16*A ≤ (u:ℝ) := Nat.le_ceil _
  have uhi : (u:ℝ) ≤ 17*A := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*A)).le.trans (by linarith)
  have up : 2 ≤ u := by exact_mod_cast (show (2:ℝ) ≤ u by linarith)
  by_cases has : m<u
  · have hm' : (m:ℝ) ≤ u := by exact_mod_cast has.le
    exact (min_le_left _ _).trans (by dsimp only [n]; linarith)
  let J := Nat.log 2 (m/u)
  have mv : u ≤ m := by omega
  have divp : 0 < m/u := Nat.div_pos mv (by omega)
  have fit : u*2^J ≤ m := (Nat.mul_le_mul_left u (Nat.pow_log_le_self 2 divp.ne')).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self m u)
  have miss : m < u*2^(J+1) := by
    have hh := (Nat.div_lt_iff_lt_mul (by omega : 0<u)).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (m/u))
    simpa [J,Nat.mul_comm] using hh
  have hAc : A*ε^2=L := div_mul_cancel₀ _ he2.ne'
  have hlarge : Real.exp (-(u:ℝ)*(ε/4)^2) ≤ δ := by
    rw [←Real.exp_log hδ]; apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ulo he2.le
    have ld : Real.log δ = -L := by simp [L]
    rw [ld]; nlinarith
  let c := ⌈16*(Q+1)⌉₊
  have clo : 16*(Q+1) ≤ (c:ℝ) := Nat.le_ceil _
  have caphi : (c:ℝ) ≤ 16*Q+17 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*(Q+1))).le.trans (by linarith)
  have cp : 0<c := by exact_mod_cast (show (0:ℝ)<c by linarith)
  let p := fun a => ExactInput.capped (pol a)
  have h1 (a : S) : (p a).first.length≤b := (ExactInput.capped_widths _).1
  have h2 (a : S) h : ((p a).second h).length≤b := (ExactInput.capped_widths _).2 _
  have rk (D : ExactInput.Distribution m) (hD : D∈family g) : (∑ a,π a*ExactInput.risk D ε (p a)) ≤ δ :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (ExactInput.capped_risk D hε.le (pol a)) (pos a))).trans (risk D (Finset.mem_union_right _ hD))
  have ck (D : ExactInput.Distribution m) (hD : D∈family g) : (∑ a,π a*ExactInput.expectedCost D (p a)) ≤ Q :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (ExactInput.capped_cost D (pol a)) (pos a))).trans (cost D (Finset.mem_union_right _ hD))
  have he' : η*((2*b:ℝ)+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right δ (1/((2*b:ℝ)+1)))
  have allowance : Q+(2*b)*η ≤ c/16 := by nlinarith
  have bound := mixed_dyadic g π pos norm p h1 h2 hε he hδ hd cp up fit hlarge (min_le_left _ _) allowance rk ck
  have hl3 : Real.log 3 ≤ L/2 := by
    have hh : (3:ℝ)^2 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by norm_num; linarith)
    have hh' := Real.log_le_log (by norm_num) hh
    rw [Real.log_pow] at hh'; change _ ≤ L at hh'; norm_num at hh'; linarith
  have ld : Real.log (1/(3*δ)) = L-Real.log 3 := by
    simp only [L,one_div,Real.log_inv,Real.log_mul (by norm_num : (3:ℝ)≠0) hδ.ne']; ring
  rw [ld] at bound
  let V := 16*Q+18
  have hV : 0≤V := by dsimp [V]; linarith
  have hbv : (c:ℝ)+1 ≤ V := by dsimp [V]; linarith
  have hcap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbv 2) (show 0≤131072*ε^2 by positivity)
  have JA : (J:ℝ)*A ≤ 262144*V^2 := by
    change (J:ℝ)*(L/ε^2) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ he2]
    nlinarith [mul_le_mul_of_nonneg_left hl3 (show 0≤(J:ℝ) by positivity)]
  have hn : 0<n := by dsimp only [n]; positivity
  have hr : n/A ≤ 34*(2:ℝ)^(J+1) := by
    apply (div_le_iff₀ hAp).mpr
    have hh : (m:ℝ) ≤ u*(2:ℝ)^(J+1) := by exact_mod_cast miss.le
    have hh' := mul_le_mul_of_nonneg_right uhi (show 0 ≤ (2:ℝ)^(J+1) by positivity)
    dsimp only [n]; linarith
  have hM : M ≤ 36+J := by
    have hh := Real.log_le_log (div_pos hn hAp) hr
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    have hh' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (show 0 ≤ ((J+1:ℕ):ℝ) by positivity)
    have h34 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<34)
    have mx : max 0 (Real.log (n/A)) ≤ 35+J := by apply max_le <;> push_cast at * <;> linarith
    dsimp only [M]; linarith
  have hAM : A*M ≤ 36*A+262144*V^2 := by nlinarith [mul_le_mul_of_nonneg_left hM hAp.le]
  have sq : Real.sqrt (A*M) ≤ 6*A+512*V := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg hAp.le hV,mul_nonneg hAp.le (sub_nonneg.mpr hA),sq_nonneg V]
  apply (min_le_right _ _).trans
  apply max_le (by linarith) _
  dsimp only [V] at sq
  linarith

end
end SqrtEvalRate
