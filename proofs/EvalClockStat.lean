import EvalPlan
import ORClockExperiment
import ORClockWindow

namespace EvalClock
open ORDiscovery EvalPlan Finset
variable {ι : Type*} {s : Slots ι}

theorem artificial_self (p : Plan s) (b : s.Params) (x : s.Bits) :
    artificial p b b x = s.prob b x := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨d,x⟩ := x
    simp [artificial,Slots.prob,ih]
  | read z o iz io =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨d,x⟩ := x
    cases d <;> simp [artificial,Slots.prob,iz,io]

theorem artificial_total (p : Plan s) (b q : s.Params) : s.total (artificial p b q) = 1 := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    simp [Slots.total,artificial,Slots.total_mul,ih,Slots.coin]
  | read z o iz io =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    simp [Slots.total,artificial,Slots.total_mul,iz,io,Slots.coin]

theorem artificial_pos (p : Plan s) (b q : s.Params) (hb : s.interior b)
    (hq : s.interior q) (x : s.Bits) : 0 < artificial p b q x := by
  induction p with
  | done => exact zero_lt_one
  | skip t ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,x⟩ := x
    obtain ⟨h0,h1,ht⟩ := hq
    apply mul_pos _ (ih _ _ hb.2.2 ht _)
    cases d <;> simp [Slots.coin,h0,h1]
  | read z o iz io =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,x⟩ := x
    obtain ⟨h0,h1,ht⟩ := hb
    cases d
    · exact mul_pos (sub_pos.mpr h1) (iz _ _ ht hq.2.2 _)
    · exact mul_pos h0 (io _ _ ht hq.2.2 _)

theorem dominate (p : Plan s) (b q : s.Params) (x : s.Bits) (ho : s.ordered b q)
    (hb : s.interior b) (hq : s.interior q) :
    artificial p b q x ≤ s.penalty b q (trace p x) * s.prob q x := by
  induction p with
  | done => simp [artificial,Slots.penalty,Slots.prob]
  | skip t ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,x⟩ := x
    have I := ih _ _ x ho.2.2.2 hb.2.2 hq.2.2
    have coin : 0 ≤ Slots.coin q d := by cases d <;> simp [Slots.coin,hq.1.le,hq.2.1.le]
    simpa [artificial,Slots.penalty,Slots.prob,trace,mul_left_comm] using
      mul_le_mul_of_nonneg_left I coin
  | read z o iz io =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,x⟩ := x
    obtain ⟨q0,le,b1,ht⟩ := ho
    cases d
    · have I := iz _ _ x ht hb.2.2 hq.2.2
      have pos := (artificial_pos _ _ _ hb.2.2 hq.2.2 x).le.trans I
      calc
        _ ≤ (1-b) * (_ * _) := mul_le_mul_of_nonneg_left I (sub_nonneg.mpr b1)
        _ ≤ (1-q) * (_ * _) := mul_le_mul_of_nonneg_right (by linarith) pos
        _ = _ := by simp [Slots.penalty,Slots.prob,trace,Slots.coin,mul_left_comm]
    · have I := io _ _ x ht hb.2.2 hq.2.2
      calc
        _ ≤ b * (_ * _) := mul_le_mul_of_nonneg_left I hb.1.le
        _ = _ := by simp [Slots.penalty,Slots.prob,trace,Slots.coin]; field_simp [q0.ne']

theorem exchange (p : Plan s) (b q : s.Params) (hb : s.interior b) (x y : s.Bits)
    (f : s.History → s.Bits → ℝ) :
    s.prob b x * (s.residual q (trace p x) y * f (trace p x) y) =
      artificial p b q y * (s.residual b (trace p y) x * f (trace p y) y) := by
  classical
  have O := factor p b q x y
  have A := factor p b b y x
  rw [artificial_self] at A
  by_cases eq : trace p y = trace p x
  · simp only [eq,↓reduceIte] at O A ⊢
    rw [←O,←A]
    ring
  · simp only [eq,Ne.symm eq,↓reduceIte] at O A
    have l := (mul_eq_zero.mp O).resolve_left (s.hist_pos b _ hb).ne'
    have r := (mul_eq_zero.mp A).resolve_left (s.hist_pos b _ hb).ne'
    simp [l,r]

theorem common_expect (p : Plan s) (b q : s.Params) (hb : s.interior b)
    (f : s.History → s.Bits → ℝ) :
    s.total (fun x => s.prob b x * s.total (fun y => s.residual q (trace p x) y * f (trace p x) y)) =
      s.total (fun y => artificial p b q y * f (trace p y) y) := by
  simp_rw [Slots.total_sum,Finset.mul_sum,exchange p b q hb _ _ f]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum,← Finset.sum_mul,← Slots.total_sum,Slots.residual_total,one_mul]

theorem restricted_risk (p : Plan s) (b q : s.Params) (hb : s.interior b)
    (hq : s.interior q) (ord : s.ordered b q) (err : s.Bits → ℝ) (nn : ∀ y, 0 ≤ err y)
    (B : ℝ) (hB : 0 ≤ B) :
    s.total (fun x => s.prob b x * s.total (fun y => s.residual q (trace p x) y *
      (if s.penalty b q (trace p x) ≤ B then err y else 0))) ≤
      B * s.total (fun y => s.prob q y * err y) := by
  classical
  rw [common_expect p b q hb (fun h y => if s.penalty b q h ≤ B then err y else 0)]
  simp_rw [Slots.total_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_right ((dominate p b q y ord hb hq).trans
      (mul_le_mul_of_nonneg_right h (s.prob_pos q hq y).le)) (nn y)).trans_eq (mul_assoc _ _ _)
  · simp [mul_nonneg hB (mul_nonneg (s.prob_pos q hq y).le (nn y))]

noncomputable def KL (p : Plan s) (b q : s.Params) :=
  s.total (fun x => artificial p b q x * Real.log (artificial p b q x / s.prob q x))

private theorem branch (p : Plan s) (b q : s.Params) (hb : s.interior b) (hq : s.interior q)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    s.total (fun x => (u*artificial p b q x)*Real.log ((u*artificial p b q x)/(v*s.prob q x))) =
      u*Real.log (u/v) + u*KL p b q := by
  have point (x) : (u*artificial p b q x)*Real.log ((u*artificial p b q x)/(v*s.prob q x)) =
      u*Real.log (u/v)*artificial p b q x + u*(artificial p b q x*Real.log (artificial p b q x/s.prob q x)) := by
    rw [mul_div_mul_comm,Real.log_mul (div_pos hu hv).ne'
      (div_pos (artificial_pos p b q hb hq x) (s.prob_pos q hq x)).ne']
    ring
  simp_rw [point]
  rw [Slots.total_add,Slots.total_mul,Slots.total_mul,artificial_total,mul_one]
  rfl

theorem KL_eq_charge (p : Plan s) (b q : s.Params) (hb : s.interior b) (hq : s.interior q) :
    KL p b q = charge p b (s.costs b q) := by
  induction p with
  | done => simp [KL,Slots.total,artificial,Slots.prob,charge]
  | skip t ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    have lo := sub_pos.mpr hq.2.1
    have hi := hq.1
    simp only [KL,Slots.total,artificial,Slots.prob,Slots.costs,charge,Slots.coin,
      Bool.false_eq_true,↓reduceIte]
    rw [branch t bs qs hb.2.2 hq.2.2 lo lo,branch t bs qs hb.2.2 hq.2.2 hi hi,
      ih _ _ hb.2.2 hq.2.2]
    simp [lo.ne',hi.ne']
    ring
  | read z o iz io =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    simp only [KL,Slots.total,artificial,Slots.prob,Slots.costs,charge,Slots.coin,
      Bool.false_eq_true,↓reduceIte]
    rw [branch z bs qs hb.2.2 hq.2.2 (sub_pos.mpr hb.2.1) (sub_pos.mpr hq.2.1),
      branch o bs qs hb.2.2 hq.2.2 hb.1 hq.1,iz _ _ hb.2.2 hq.2.2,io _ _ hb.2.2 hq.2.2]
    unfold Slots.bernKL
    ring

private theorem artificial_observation (p : Plan s) (b q : s.Params) (f : s.History → ℝ) :
    s.total (fun x => artificial p b q x * f (trace p x)) =
      s.total (fun x => s.prob b x * f (trace p x)) := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    simp only [Slots.total,artificial,Slots.prob,trace,mul_assoc,Slots.total_mul,
      Slots.coin,Bool.false_eq_true,↓reduceIte]
    rw [ih _ _ (fun h => f (none,h))]
    ring
  | read z o iz io =>
    obtain ⟨b,bs⟩ := b
    obtain ⟨q,qs⟩ := q
    simp only [Slots.total,artificial,Slots.prob,trace,mul_assoc,Slots.total_mul,
      Slots.coin,Bool.false_eq_true,↓reduceIte]
    rw [iz _ _ (fun h => f (some false,h)), io _ _ (fun h => f (some true,h))]

theorem testing [DecidableEq ι] (p : Plan s) (b q : s.Params) (d : s.History → Bool)
    (hb : s.interior b) (hq : s.interior q) {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (pass : 1-c ≤ s.total (fun x => if d (trace p x) then s.prob b x else 0))
    (fail : s.total (fun x => if d (trace p x) then s.prob q x else 0) ≤ c) :
    (1-c)*Real.log (1/c) - Real.log 2 ≤ KL p b q := by
  classical
  let A := univ.filter (fun x => d (trace p x) = true)
  have hn := artificial_total p b q
  have hl := Slots.prob_total s q
  have eq := artificial_observation p b q (fun h => if d h then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at eq
  rw [←eq] at pass
  rw [Slots.total_sum] at hn hl pass fail
  unfold KL
  rw [Slots.total_sum]
  apply TwoRoundOverlap.finalTest _ _ A hc hu (artificial_pos p b q hb hq) (s.prob_pos q hq) hn hl
  · simpa only [A,Finset.sum_filter] using pass
  · simpa only [A,Finset.sum_filter] using fail

theorem KL_nonneg [DecidableEq ι] (p : Plan s) (b q : s.Params)
    (hb : s.interior b) (hq : s.interior q) : 0 ≤ KL p b q := by
  have hn := artificial_total p b q
  have hl := s.prob_total q
  rw [Slots.total_sum] at hn hl
  have E := TwoRoundOverlap.finiteVariational (artificial p b q) (s.prob q) (fun _ => 0)
    (artificial_pos _ _ _ hb hq) (s.prob_pos _ hq) hn (Z:=1) zero_lt_one (by simpa using hl.le)
  unfold KL; rw [Slots.total_sum]; simpa using E

end EvalClock
