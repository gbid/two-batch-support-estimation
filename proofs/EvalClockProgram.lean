import EvalClockCharge

namespace EvalClock
open ORDiscovery EvalPlan ORClockPolicy Finset

abbrev Clock (n m : ℕ) := design ([] : List (Pool n)) (grid n m)
def stages (n m : ℕ) := times ([] : List (Pool n)) (grid n m)
def fillMatrix {n m : ℕ} (x : Fin n → Fin m → Bool) : (Clock n m).Bits :=
  matrixSlots ([] : List (Pool n)) m x

structure Program (n m : ℕ) (Z : Type*) where
  first : Plan (Clock n m)
  second : (Clock n m).History → Plan (Clock n m)
  decode : (Clock n m).History → (Clock n m).History → Z

variable {n m : ℕ} {Z : Type*}

def raw (p : Program n m Z) (x : (Clock n m).Bits) : Z :=
  let h := trace p.first x
  p.decode h (trace (p.second h) x)

def run (p : Program n m Z) (x : Fin n → Fin m → Bool) := raw p (fillMatrix x)

def history (p : Program n m Z) (x : Fin n → Fin m → Bool) := trace p.first (fillMatrix x)

noncomputable def z (p : Program n m Z) (b q : ℕ → ℝ) (x : Fin n → Fin m → Bool) :=
  Real.log ((Clock n m).penalty ((Clock n m).rates (stages n m) b)
    ((Clock n m).rates (stages n m) q) (history p x))

noncomputable def risk (p : Program n m Z) (q : ℕ → ℝ) (test : Z → Bool) (x : Fin n → Fin m → Bool) :=
  (Clock n m).total (fun y => (Clock n m).residual ((Clock n m).rates (stages n m) q)
    (history p x) y * event test (raw p y))

noncomputable def kl (p : Program n m Z) (q q' : ℕ → ℝ) (x : Fin n → Fin m → Bool) :=
  let h := history p x
  KL (free h (p.second h)) ((Clock n m).rates (stages n m) q) ((Clock n m).rates (stages n m) q')

theorem grid_within : ORClockPolicy.Within (Clock n m) (stages n m) m := by
  have H (N : ℕ) (u : Fin N → Tick n) (hu : ∀ i, (u i).1 < m) :
      Within _ (times [] (scheduled N u)) m := by
    induction N with
    | zero => trivial
    | succ N ih => exact ⟨hu 0,ih _ (fun i => hu i.succ)⟩
  exact H _ _ (fun i => i.divNat.isLt)

private theorem ordered_in (s : Slots ι) (ks : s.Stages) (m : ℕ) (b q : ℕ → ℝ)
    (hw : Within s ks m) (hp : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k ≤ 1) :
    s.ordered (s.rates ks b) (s.rates ks q) := by
  induction s with
  | nil => trivial
  | step a t ih => obtain ⟨k,ks⟩ := ks; exact ⟨(hp k hw.1).1,(hp k hw.1).2.1,(hp k hw.1).2.2,ih ks hw.2⟩

theorem grid_interior (q : ℕ → ℝ) (hq : ∀ k < m, 0 < q k ∧ q k < 1) :
    (Clock n m).interior ((Clock n m).rates (stages n m) q) := interior_within _ _ _ _ grid_within hq

private theorem penalty_positive {s : Slots ι} (u v : s.Params) (h : s.History)
    (hu : s.interior u) (hv : s.interior v) : 0 < s.penalty u v h := by
  induction s with
  | nil => exact zero_lt_one
  | step a t ih =>
    obtain ⟨u,us⟩ := u
    obtain ⟨v,vs⟩ := v
    obtain ⟨d,h⟩ := h
    exact mul_pos (by split_ifs <;> first | exact div_pos hu.1 hv.1 | exact zero_lt_one)
      (ih _ _ _ hu.2.2 hv.2.2)

theorem transfer (p : Program n m Z) (b q : ℕ → ℝ) (test : Z → Bool)
    (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k < 1) (B : ℝ) :
    ∑ x, ORClockPrior.density n (fun k : Fin m => b k) x *
      (if z p b q x ≤ B then risk p q test x else 0) ≤
      Real.exp B * ∑ y, ORClockPrior.density n (fun k : Fin m => q k) y * event test (run p y) := by
  let s := Clock n m
  let ks := stages n m
  have hi := grid_interior (n:=n) b (fun k hk =>
    ⟨(bounds k hk).1.trans_le (bounds k hk).2.1,(bounds k hk).2.2⟩)
  have lo := grid_interior (n:=n) q (fun k hk =>
    ⟨(bounds k hk).1,(bounds k hk).2.1.trans_lt (bounds k hk).2.2⟩)
  have ord := ordered_in s ks m b q grid_within (fun k hk =>
    ⟨(bounds k hk).1,(bounds k hk).2.1,(bounds k hk).2.2.le⟩)
  let e y := event test (raw p y)
  have nn (y) : 0 ≤ e y := by unfold e event; split <;> norm_num
  have tr := restricted_risk p.first (s.rates ks b) (s.rates ks q)
    hi lo ord e nn (Real.exp B) (Real.exp_pos B).le
  change _ ≤ Real.exp B*(Clock n m).total (fun y => (Clock n m).prob ((Clock n m).rates (stages n m) q) y * e y) at tr
  change (design [] (grid n m)).total (fun x => (Clock n m).prob ((Clock n m).rates (times [] (grid n m)) b) x * _) ≤
    Real.exp B*(design [] (grid n m)).total (fun y => (Clock n m).prob ((Clock n m).rates (times [] (grid n m)) q) y*e y) at tr
  rw [grid_prior,grid_prior] at tr
  convert tr using 1
  all_goals try rfl
  apply sum_congr rfl
  intro x _
  congr 1
  have zz : z p b q x ≤ B ↔
      s.penalty (s.rates ks b) (s.rates ks q) (history p x) ≤ Real.exp B :=
    Real.log_le_iff_le_exp (penalty_positive _ _ _ hi lo)
  change (if z p b q x ≤ B then _ else 0) = s.total (fun y =>
    s.residual (s.rates ks q) (history p x) y *
    (if s.penalty (s.rates ks b) (s.rates ks q) (history p x) ≤ Real.exp B then e y else 0))
  by_cases good : z p b q x ≤ B
  · simp only [good,zz.mp good,↓reduceIte]
    rfl
  · have nogood := (not_congr zz).mp good
    change (if z p b q x ≤ B then _ else 0) = s.total (fun y =>
      s.residual (s.rates ks q) (history p x) y *
      (if s.penalty (s.rates ks b) (s.rates ks q) (history p x) ≤ Real.exp B then e y else 0))
    simp [good,nogood,Slots.total_zero]

theorem z_nonneg (p : Program n m Z) (b q : ℕ → ℝ) (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k ≤ 1)
    (x : Fin n → Fin m → Bool) : 0 ≤ z p b q x := by
  apply Real.log_nonneg
  have H (s : Slots (Fin 0)) (u v : s.Params) (h : s.History) (ord : s.ordered u v) : 1 ≤ s.penalty u v h := by
    induction s with
    | nil => rfl
    | step a t ih =>
      obtain ⟨u,us⟩ := u
      obtain ⟨v,vs⟩ := v
      obtain ⟨d,h⟩ := h
      apply one_le_mul_of_one_le_of_one_le _ (ih _ _ _ ord.2.2.2)
      split_ifs
      · exact (one_le_div ord.1).mpr ord.2.1
      · rfl
  exact H _ _ _ _ (ordered_in _ _ _ _ _ grid_within bounds)

theorem risk_nonneg (p : Program n m Z) (q : ℕ → ℝ) (test : Z → Bool) (x : Fin n → Fin m → Bool)
    (bounds : ∀ k < m, 0 < q k ∧ q k < 1) : 0 ≤ risk p q test x := by
  unfold risk
  rw [Slots.total_sum]
  apply sum_nonneg
  intro y _
  apply mul_nonneg _ (by unfold event; split <;> norm_num)
  have nn (s : Slots (Fin 0)) (u : s.Params) (h : s.History) (hp : s.interior u)
      (x : s.Bits) : 0 ≤ s.residual u h x := by
    induction s with
    | nil => exact zero_le_one
    | step a t ih =>
      obtain ⟨u,us⟩ := u
      obtain ⟨d,h⟩ := h
      obtain ⟨a,x⟩ := x
      obtain ⟨hl,hu,ht⟩ := hp
      apply mul_nonneg _ (ih _ _ ht _)
      cases d with
      | none => cases a <;> simp [Slots.coin,hl.le,hu.le]
      | some b => simp only; split <;> norm_num
  exact nn _ _ _ (grid_interior _ bounds) _

private def decision (p : Program n m Z) (h : (Clock n m).History) (test : Z → Bool) :=
  fun H => test (p.decode h (complete h (p.second h) H))

private theorem risk_eq (p : Program n m Z) (x : Fin n → Fin m → Bool) (q : ℕ → ℝ) (test : Z → Bool) :
    let h := history p x
    risk p q test x = (Clock n m).total (fun y => if decision p h test (trace (free h (p.second h)) y)
      then (Clock n m).prob ((Clock n m).rates (stages n m) q) y else 0) := by
  dsimp only
  unfold risk
  rw [Slots.patch_expect]
  apply congrArg ((Clock n m).total)
  funext y
  unfold raw history decision event
  rw [patch_trace]
  dsimp only
  simp [free_replay,mul_ite]

private theorem risk_complement (p : Program n m Z) (q : ℕ → ℝ) (test : Z → Bool)
    (x : Fin n → Fin m → Bool) :
    risk p q (fun z => !(test z)) x + risk p q test x = 1 := by
  unfold risk
  rw [← Slots.total_add]
  have point (y : (Clock n m).Bits) :
      (Clock n m).residual ((Clock n m).rates (stages n m) q) (history p x) y *
        event (fun z => !(test z)) (raw p y) +
      (Clock n m).residual ((Clock n m).rates (stages n m) q) (history p x) y * event test (raw p y) =
      (Clock n m).residual ((Clock n m).rates (stages n m) q) (history p x) y := by
    cases he : test (raw p y) <;> simp [event,he]
  simp_rw [point]
  exact Slots.residual_total _ _ _

theorem test_cost (p : Program n m Z) (q q' : ℕ → ℝ) (test : Z → Bool) (x : Fin n → Fin m → Bool)
    {c : ℝ} (hc : 0 < c) (hu : c ≤ 1) (hq : ∀ k < m, 0 < q k ∧ q k < 1)
    (hq' : ∀ k < m, 0 < q' k ∧ q' k < 1)
    (pass : risk p q (fun z => !(test z)) x ≤ c) (fail : risk p q' test x ≤ c) :
    (1-c)*Real.log (1/c)-Real.log 2 ≤ kl p q q' x := by
  have good : 1-c ≤ risk p q test x := by linarith [risk_complement p q test x]
  rw [risk_eq] at good fail
  exact testing _ _ _ _ (grid_interior _ hq) (grid_interior _ hq') hc hu good fail

theorem kl_nonneg (p : Program n m Z) (q q' : ℕ → ℝ) (x : Fin n → Fin m → Bool)
    (hq : ∀ k < m, 0 < q k ∧ q k < 1) (hq' : ∀ k < m, 0 < q' k ∧ q' k < 1) :
    0 ≤ kl p q q' x := KL_nonneg _ _ _ (grid_interior _ hq) (grid_interior _ hq')

end EvalClock
