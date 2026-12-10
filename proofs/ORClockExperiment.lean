import ORClockInformation
import ORClockScales

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots ORClockPrior TwoBatchPolicy Finset
variable {n : ℕ} {Z : Type*}

def Within : (s : Slots ι) → s.Stages → ℕ → Prop
  | .nil, _, _ => True
  | .step _ s, (k,ks), m => k < m ∧ Within s ks m

private theorem grid_within (qs : List (Pool n)) (m : ℕ) :
    Within _ (times qs (grid n m)) m := by
  have H (N : ℕ) (u : Fin N → Tick n) (hu : ∀ i, (u i).1 < m) :
      Within _ (times qs (scheduled N u)) m := by
    induction N with
    | zero => trivial
    | succ N ih => exact ⟨hu 0,ih _ (fun i => hu i.succ)⟩
  exact H _ _ (fun i => i.divNat.isLt)

private theorem free_within (s : Slots ι) (h : s.History) (cols : s.Columns κ)
    (ks : s.Stages) (m : ℕ) (hw : Within s ks m) :
    Within _ (freeStages s h cols ks) m := by
  induction s with
  | nil => trivial
  | step a t ih =>
    obtain ⟨d,h⟩ := h
    obtain ⟨c,cols⟩ := cols
    obtain ⟨k,ks⟩ := ks
    exact ⟨hw.1,ih h cols ks hw.2⟩

theorem interior_within (s : Slots ι) (ks : s.Stages) (m : ℕ) (p : ℕ → ℝ)
    (hw : Within s ks m) (hp : ∀ k < m, 0 < p k ∧ p k < 1) :
    interior s (rates s ks p) := by
  induction s with
  | nil => trivial
  | step a t ih =>
    obtain ⟨k,ks⟩ := ks
    exact ⟨(hp k hw.1).1,(hp k hw.1).2,ih ks hw.2⟩

private theorem ordered_within (s : Slots ι) (ks : s.Stages) (m : ℕ) (b q : ℕ → ℝ)
    (hw : Within s ks m) (hp : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k ≤ 1) :
    ordered s (rates s ks b) (rates s ks q) := by
  induction s with
  | nil => trivial
  | step a t ih =>
    obtain ⟨k,ks⟩ := ks
    exact ⟨(hp k hw.1).1,(hp k hw.1).2.1,(hp k hw.1).2.2,ih ks hw.2⟩

private theorem rates_within (s : Slots ι) (ks : s.Stages) (m : ℕ) (p q : ℕ → ℝ)
    (hw : Within s ks m) (he : ∀ k < m, p k = q k) :
    rates s ks p = rates s ks q := by
  induction s with
  | nil => rfl
  | step a t ih =>
    obtain ⟨k,ks⟩ := ks
    simp only [rates,he k hw.1,ih ks hw.2]

noncomputable def z (p : Policy (Pool n) Bool Z) (m : ℕ) (b q : ℕ → ℝ)
    (x : Fin n → Fin m → Bool) :=
  let ks := times p.first (grid n m)
  Real.log (penalty _ (rates _ ks b) (rates _ ks q) (trace _ univ (matrixSlots p.first m x)))

noncomputable def risk (p : Policy (Pool n) Bool Z) (m : ℕ) (q : ℕ → ℝ) (test : Z → Bool)
    (x : Fin n → Fin m → Bool) :=
  conditionalRisk p (grid n m) (trace _ univ (matrixSlots p.first m x)) q test

noncomputable def kl (p : Policy (Pool n) Bool Z) (m : ℕ) (q q' : ℕ → ℝ)
    (x : Fin n → Fin m → Bool) :=
  information p (grid n m) (trace _ univ (matrixSlots p.first m x)) q q'

/-- The good-history restricted testing risk on actual matrix priors.
Both sides use ordinary policy output on the same support for all seeds. -/
theorem transfer (p : Policy (Pool n) Bool Z) (m : ℕ) (b q : ℕ → ℝ) (test : Z → Bool)
    (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k < 1) (B : ℝ) :
    ∑ x, density n (fun k : Fin m => b k) x *
      (if z p m b q x ≤ B then risk p m q test x else 0) ≤
      Real.exp B * ∑ y, density n (fun k : Fin m => q k) y *
        event test (observed p (grid n m) (matrixSlots p.first m y)) := by
  classical
  let l := grid n m
  let s := design p.first l
  let ks := times p.first l
  have hi := interior_within s ks m b (grid_within _ _) (fun k hk =>
    ⟨(bounds k hk).1.trans_le (bounds k hk).2.1,(bounds k hk).2.2⟩)
  have qi := interior_within s ks m q (grid_within _ _) (fun k hk =>
    ⟨(bounds k hk).1,(bounds k hk).2.1.trans_lt (bounds k hk).2.2⟩)
  have ord := ordered_within s ks m b q (grid_within _ _) (fun k hk =>
    ⟨(bounds k hk).1,(bounds k hk).2.1,(bounds k hk).2.2.le⟩)
  let e y := event test (observed p l y)
  have nn (y) : 0 ≤ e y := by unfold e event; split <;> norm_num
  have tr := restricted_risk s univ (rates s ks b) (rates s ks q)
    hi qi ord e nn (Real.exp B) (Real.exp_pos B).le
  rw [grid_prior,grid_prior] at tr
  convert tr using 1
  apply sum_congr rfl
  intro x _
  congr 1
  have pp {ι : Type} (s' : Slots ι) (u v : s'.Params) (h : s'.History) (hu : interior s' u)
      (hv : interior s' v) : 0 < penalty s' u v h := by
    induction s' with
    | nil => exact zero_lt_one
    | step a t ih =>
      obtain ⟨u,us⟩ := u
      obtain ⟨v,vs⟩ := v
      obtain ⟨d,h⟩ := h
      exact mul_pos (by split_ifs <;> first | exact div_pos hu.1 hv.1 | exact zero_lt_one)
        (ih _ _ _ hu.2.2 hv.2.2)
  have zz : z p m b q x ≤ B ↔
      penalty s (rates s ks b) (rates s ks q) (trace s univ (matrixSlots p.first m x)) ≤ Real.exp B :=
    Real.log_le_iff_le_exp (pp _ _ _ _ hi qi)
  by_cases good : z p m b q x ≤ B
  · simp only [good,zz.mp good,↓reduceIte]
    rfl
  · simp only [good,not_congr zz |>.mp good,↓reduceIte,mul_zero,total_zero]

theorem test_cost (p : Policy (Pool n) Bool Z) (m : ℕ) (q q' : ℕ → ℝ) (test : Z → Bool)
    (x : Fin n → Fin m → Bool) {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (hq : ∀ k < m, 0 < q k ∧ q k < 1) (hq' : ∀ k < m, 0 < q' k ∧ q' k < 1)
    (pass : risk p m q (fun z => !(test z)) x ≤ c) (fail : risk p m q' test x ≤ c) :
    (1-c)*Real.log (1/c)-Real.log 2 ≤ kl p m q q' x := by
  apply information_of_risk p (grid n m) (matrixSlots p.first m x) q q' test hc hu
  · exact interior_within _ _ _ _ (free_within _ _ _ _ m (grid_within _ _)) hq
  · exact interior_within _ _ _ _ (free_within _ _ _ _ m (grid_within _ _)) hq'
  · exact pass
  · exact fail

private theorem base_clip (b : ℕ → ℝ) (m : ℕ) (hb : ∀ k < m, 0 < b k ∧ b k ≤ 1/2) :
    ∀ k, 0 < (if k < m then b k else 1/4) ∧ (if k < m then b k else 1/4) ≤ 1/2 := by
  intro k
  split_ifs with hk
  · exact hb k hk
  · norm_num

/-- All tests of a single anchor a submit the same second design, and their
summed KL on every full anchor outcome is bounded by the actual width. -/
theorem sum_cost (p : Policy (Pool n) Bool Z) (a : ℕ) (b : ℕ → ℝ) (J : Finset ℕ)
    (x : Fin n → Fin (a+1) → Bool) {θ : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2)
    (hb : ∀ k < a+1, 0 < b k ∧ b k ≤ 1/2) :
    ∑ j ∈ J, kl p (a+1) (honestBase b j (a-j)) (honestAlt b j (a-j) θ) x ≤
      4*θ^2*(p.second (answers (reply (support p.first (grid n (a+1))
        (matrixSlots p.first (a+1) x))) p.first)).length := by
  let l := grid n (a+1)
  let h := trace _ univ (matrixSlots p.first (a+1) x)
  let bc k := if k < a+1 then b k else 1/4
  have hbc := base_clip b (a+1) hb
  have honest (j k : ℕ) : 0 < honestBase bc j (a-j) k ∧ honestBase bc j (a-j) k < 1 := by
    have B := hbc k
    unfold honestBase
    change 0 < bc k ∧ bc k ≤ 1/2 at B
    split
    · exact ⟨div_pos B.1 (by positivity), (div_le_self B.1.le (one_le_pow₀ (by norm_num))).trans_lt (by linarith)⟩
    · exact ⟨B.1,by linarith⟩
  have same (j k : ℕ) (hk : k ≤ j) : honestBase bc j (a-j) k = bc k := by
    simp [honestBase,not_lt.mpr hk]
  have z := sum_information p l h J bc (fun j => honestBase bc j (a-j)) hθ hm
    (grid_chronological _ _) hbc honest same
  have hw := free_within _ h (secondCols p l h) _ (a+1) (grid_within p.first (a+1))
  have changeRates (q q' : ℕ → ℝ) (he : ∀ k < a+1, q k = q' k) :
      rates (secondScan p l h) (secondStages p l h) q = rates _ (secondStages p l h) q' :=
    rates_within _ _ (a+1) _ _ hw he
  have eq (j : ℕ) : kl p (a+1) (honestBase b j (a-j)) (honestAlt b j (a-j) θ) x =
      information p l h (honestBase bc j (a-j)) (tilted (honestBase bc j (a-j)) j θ) := by
    unfold kl information
    change scanKL _ _ (rates _ (secondStages p l h) _) (rates _ (secondStages p l h) _) = _
    congr 1
    · apply changeRates
      intro k hk; simp only [honestBase,bc,hk,↓reduceIte]
    · apply changeRates
      intro k hk; simp only [honestAlt,tilted,honestBase,bc,hk,↓reduceIte]
  simp_rw [eq]
  simpa only [h,l,firstWord_trace] using z

theorem z_nonneg (p : Policy (Pool n) Bool Z) (m : ℕ) (b q : ℕ → ℝ)
    (bounds : ∀ k < m, 0 < q k ∧ q k ≤ b k ∧ b k ≤ 1) (x : Fin n → Fin m → Bool) :
    0 ≤ z p m b q x := by
  apply Real.log_nonneg
  have H (s : Slots (Fin p.first.length)) (u v : s.Params) (h : s.History)
      (ord : ordered s u v) : 1 ≤ penalty s u v h := by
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
  exact H _ _ _ _ (ordered_within _ _ _ _ _ (grid_within _ _) bounds)

theorem risk_nonneg (p : Policy (Pool n) Bool Z) (m : ℕ) (q : ℕ → ℝ)
    (test : Z → Bool) (x : Fin n → Fin m → Bool) (bounds : ∀ k < m, 0 < q k ∧ q k < 1) :
    0 ≤ risk p m q test x := by
  unfold risk conditionalRisk
  rw [total_sum]
  apply sum_nonneg
  intro y _
  apply mul_nonneg _ (by unfold event; split <;> norm_num)
  have nn (s : Slots (Fin p.first.length)) (u : s.Params) (h : s.History)
      (hp : interior s u) (x : s.Bits) : 0 ≤ residual s u h x := by
    induction s with
    | nil => exact zero_le_one
    | step a t ih =>
      obtain ⟨u,us⟩ := u
      obtain ⟨d,h⟩ := h
      obtain ⟨a,x⟩ := x
      obtain ⟨hl,hu,ht⟩ := hp
      apply mul_nonneg _ (ih _ _ ht _)
      cases d with
      | none => cases a <;> simp [coin,hl.le,hu.le]
      | some b => simp only; split <;> norm_num
  apply nn
  exact interior_within _ _ _ _ (grid_within _ _) bounds

theorem kl_nonneg (p : Policy (Pool n) Bool Z) (m : ℕ) (q q' : ℕ → ℝ)
    (x : Fin n → Fin m → Bool) (hq : ∀ k < m, 0 < q k ∧ q k < 1)
    (hq' : ∀ k < m, 0 < q' k ∧ q' k < 1) : 0 ≤ kl p m q q' x := by
  classical
  let l := grid n m
  let h := trace _ univ (matrixSlots p.first m x)
  let s := secondScan p l h
  let ks := secondStages p l h
  let u := rates s ks q
  let v := rates s ks q'
  have hw := free_within _ h (secondCols p l h) _ m (grid_within p.first m)
  have hi := interior_within s ks m q hw hq
  have lo := interior_within s ks m q' hw hq'
  have U := artificial_total s univ u v
  have V := prob_total s v
  rw [total_sum] at U V
  have E := TwoRoundOverlap.finiteVariational (artificial s univ u v) (prob s v) (fun _ => 0)
    (artificial_pos _ _ _ _ hi lo) (prob_pos _ _ lo) U (Z:=1) zero_lt_one (by simpa using V.le)
  change 0 ≤ total s (fun y => artificial s univ u v y * Real.log (artificial s univ u v y / prob s v y))
  rw [total_sum]
  simpa using E

end ORClockPolicy
