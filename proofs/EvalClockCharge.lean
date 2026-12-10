import EvalClockStat

namespace EvalClock
open ORDiscovery EvalPlan ORClockPolicy Finset
variable {ι : Type*} {s : Slots ι}

theorem average_score [DecidableEq ι] (p : Plan s) (ks : s.Stages) (b f : ℕ → ℝ) :
    average s (s.rates ks b) (fun x => s.score ks (trace p x) f) =
      charge p (s.rates ks b) (s.rates ks (fun k => b k*f k)) := by
  induction p with
  | done => simp [average,Slots.total,Slots.prob,Slots.score,charge]
  | skip t ih =>
    obtain ⟨k,ks⟩ := ks
    rw [Slots.rates,average_step]
    simp [Slots.score,trace,Slots.rates,charge,ih]
    ring
  | read z o iz io =>
    obtain ⟨k,ks⟩ := ks
    rw [Slots.rates,average_step]
    simp [Slots.score,trace,Slots.rates,charge,average_add_const,iz,io]
    ring

private theorem score_one (s : Slots ι) (ks : s.Stages) (h : s.History) :
    s.score ks h (fun _ => 1) = s.wins h := by
  induction s with
  | nil => simp [Slots.score,Slots.wins]
  | step a t ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨d,h⟩ := h
    by_cases hd : d = some true <;> simp [Slots.score,Slots.wins,hd,ih]

theorem charge_hits [DecidableEq ι] (p : Plan s) (ks : s.Stages) (b : ℕ → ℝ) :
    charge p (s.rates ks b) (s.rates ks b) =
      average s (s.rates ks b) (fun x => (hits p x : ℝ)) := by
  simpa only [mul_one,score_one,hits] using (average_score p ks b (fun _ => 1)).symm

theorem charge_zero_from (p : Plan s) (ks : s.Stages) (b f : ℕ → ℝ) (start : ℕ)
    (hc : s.chronological start ks) (hz : ∀ k ≥ start, f k = 0) :
    charge p (s.rates ks b) (s.rates ks f) = 0 := by
  induction p generalizing start with
  | done => rfl
  | skip t ih =>
    obtain ⟨k,ks⟩ := ks
    exact ih ks k hc.2 (fun i hi => hz i (hc.1.trans hi))
  | read z o iz io =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨hk,ht⟩ := hc
    have H := fun i (h : k ≤ i) => hz i (hk.trans h)
    simp [Slots.rates,charge,hz k hk,iz ks k ht H,io ks k ht H]

theorem prefix_charge (p : Plan s) (ks : s.Stages) (b q f : ℕ → ℝ) (start j : ℕ)
    (hc : s.chronological start ks) (same : ∀ k ≤ j, b k = q k) (hz : ∀ k > j, f k = 0) :
    charge p (s.rates ks b) (s.rates ks f) = charge p (s.rates ks q) (s.rates ks f) := by
  induction p generalizing start with
  | done => rfl
  | skip t ih => obtain ⟨k,ks⟩ := ks; exact ih ks k hc.2
  | read z o iz io =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨hk,ht⟩ := hc
    by_cases sm : k ≤ j
    · simp [Slots.rates,charge,same k sm,iz ks k ht,io ks k ht]
    · have H := fun i (h : k ≤ i) => hz i (lt_of_lt_of_le (lt_of_not_ge sm) h)
      simp [Slots.rates,charge,hz k (lt_of_not_ge sm),charge_zero_from _ ks _ f k ht H]

private theorem sum_charge_le (p : Plan s) (ks : s.Stages) (J : Finset ℕ)
    (b : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (C : ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ 1)
    (hs : ∀ k, ∑ j ∈ J, f j k ≤ C*b k) :
    ∑ j ∈ J, charge p (s.rates ks b) (s.rates ks (f j)) ≤
      C * charge p (s.rates ks b) (s.rates ks b) := by
  induction p with
  | done => simp [charge]
  | skip t ih => obtain ⟨k,ks⟩ := ks; exact ih ks
  | read z o iz io =>
    obtain ⟨k,ks⟩ := ks
    simp only [Slots.rates,charge,sum_add_distrib,←mul_sum,mul_add]
    nlinarith only [hs k,mul_le_mul_of_nonneg_left (iz ks) (sub_nonneg.mpr (hb k).2),
      mul_le_mul_of_nonneg_left (io ks) (hb k).1]

private theorem interior_rates (s : Slots ι) (ks : s.Stages) (b : ℕ → ℝ)
    (hb : ∀ k, 0 < b k ∧ b k < 1) : s.interior (s.rates ks b) := by
  induction s with
  | nil => trivial
  | step a t ih => obtain ⟨k,ks⟩ := ks; exact ⟨(hb k).1,(hb k).2,ih ks⟩

private theorem bernKL_self {b : ℝ} (hb : 0 < b ∧ b < 1) : Slots.bernKL b b = 0 := by
  simp [Slots.bernKL,hb.1.ne',(sub_pos.mpr hb.2).ne']

theorem sum_KL [DecidableEq ι] (p : Plan s) (ks : s.Stages) (J : Finset ℕ)
    (b : ℕ → ℝ) (u : ℕ → ℕ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2)
    (hc : s.chronological 0 ks) (hb : ∀ k, 0 < b k ∧ b k ≤ 1/2)
    (hu : ∀ j k, 0 < u j k ∧ u j k < 1) (same : ∀ j k, k ≤ j → u j k = b k) :
    ∑ j ∈ J, KL p (s.rates ks (u j)) (s.rates ks (Slots.tilted (u j) j θ)) ≤
      4*θ^2 * average s (s.rates ks b) (fun x => (hits p x : ℝ)) := by
  let f (j k : ℕ) := if k = j then Slots.bernKL (b k) ((1-θ)*b k) else 0
  have point (j : ℕ) : KL p (s.rates ks (u j)) (s.rates ks (Slots.tilted (u j) j θ)) =
      charge p (s.rates ks b) (s.rates ks (f j)) := by
    have alt (k : ℕ) : 0 < Slots.tilted (u j) j θ k ∧ Slots.tilted (u j) j θ k < 1 := by
      by_cases eq : k = j
      · simp only [Slots.tilted,eq,↓reduceIte]
        have v := hu j j
        exact ⟨mul_pos (by linarith) v.1,by nlinarith [mul_nonneg hθ v.1.le]⟩
      · simp [Slots.tilted,eq,hu]
    have cost : (fun k => Slots.bernKL (u j k) (Slots.tilted (u j) j θ k)) = f j := by
      funext k
      by_cases eq : k = j
      · subst k; simp [Slots.tilted,f,same j j le_rfl]
      · simp [Slots.tilted,f,eq,bernKL_self (hu _ _)]
    rw [KL_eq_charge _ _ _ (interior_rates _ _ _ (hu j)) (interior_rates _ _ _ alt),
      Slots.costs_rates,cost]
    exact prefix_charge p ks (u j) b (f j) 0 j hc (same j) (fun k hk => by simp [f,ne_of_gt hk])
  have bound (k : ℕ) : ∑ j ∈ J, f j k ≤ 4*θ^2*b k := by
    have v := Slots.bernKL_relative (hb k).1 (hb k).2 hθ hm
    by_cases hi : k ∈ J
    · simpa [f,Finset.sum_ite_eq,hi,mul_comm,mul_left_comm,mul_assoc] using v
    · simp [f,Finset.sum_ite_eq,hi]
      exact mul_nonneg (by positivity) (hb k).1.le
  simp_rw [point]
  rw [←charge_hits]
  exact sum_charge_le p ks J b f _ (fun k => ⟨(hb k).1.le,by linarith [(hb k).2]⟩) bound

/-- Prefix relations compare decisions at every possible prior sequence of
probed bits, including branches that terminate at different cutoffs. -/
inductive Prefix {ι : Type*} : {s t : Slots ι} → Plan s → Plan t → Prop
  | done {t} (p : Plan t) : Prefix .done p
  | skip {t u : Slots ι} {m M : Finset ι} {a : Plan t} {b : Plan u}
      (next : Prefix a b) : Prefix (.skip (members:=m) a) (.skip (members:=M) b)
  | read {t u : Slots ι} {m M : Finset ι} {a a' : Plan t} {b b' : Plan u}
      (zero : Prefix a b) (one : Prefix a' b') :
      Prefix (.read (members:=m) a a') (.read (members:=M) b b')

def stageList : (s : Slots ι) → s.Stages → List ℕ
  | .nil, _ => []
  | .step _ s, (k,ks) => k :: stageList s ks

private theorem nonnegative (p : Plan s) (ks : s.Stages) (b f : ℕ → ℝ)
    (bounds : ∀ k ∈ stageList s ks, 0 ≤ b k ∧ b k ≤ 1 ∧ 0 ≤ f k) :
    0 ≤ charge p (s.rates ks b) (s.rates ks f) := by
  induction p with
  | done => rfl
  | skip t ih =>
    obtain ⟨k,ks⟩ := ks
    exact ih ks (fun i hi => bounds i (List.mem_cons_of_mem _ hi))
  | read z o iz io =>
    obtain ⟨k,ks⟩ := ks
    have B := bounds k (List.mem_cons_self ..)
    have H := fun i (hi : i ∈ stageList _ ks) => bounds i (List.mem_cons_of_mem k hi)
    exact add_nonneg (add_nonneg B.2.2 (mul_nonneg (sub_nonneg.mpr B.2.1) (iz ks H)))
      (mul_nonneg B.1 (io ks H))

theorem prefix_le {t : Slots ι} {p : Plan s} {P : Plan t} (rel : Prefix p P)
    (ks : s.Stages) (ls : t.Stages) (b f : ℕ → ℝ)
    (eq : stageList s ks <+: stageList t ls)
    (bounds : ∀ k ∈ stageList t ls, 0 ≤ b k ∧ b k ≤ 1 ∧ 0 ≤ f k) :
    charge p (s.rates ks b) (s.rates ks f) ≤ charge P (t.rates ls b) (t.rates ls f) := by
  induction rel with
  | done P => exact nonnegative P ls b f bounds
  | skip h ih =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨l,ls⟩ := ls
    obtain ⟨tail,he⟩ := eq
    have ht := (List.cons.inj he).2
    exact ih ks ls ⟨tail,ht⟩ (fun i hi => bounds i (List.mem_cons_of_mem _ hi))
  | read h0 h1 i0 i1 =>
    obtain ⟨k,ks⟩ := ks
    obtain ⟨l,ls⟩ := ls
    obtain ⟨tail,he⟩ := eq
    obtain ⟨e,et⟩ := List.cons.inj he
    subst l
    have tl := fun i (hi : i ∈ stageList _ ls) => bounds i (List.mem_cons_of_mem _ hi)
    have hp := bounds k (List.mem_cons_self ..)
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (i0 ks ls ⟨tail,et⟩ tl) (sub_nonneg.mpr hp.2.1)) _)
      (mul_le_mul_of_nonneg_left (i1 ks ls ⟨tail,et⟩ tl) hp.1)

end EvalClock
