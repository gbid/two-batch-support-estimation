import EvalClockProgram
import ORClockPair

namespace EvalClock
open ORDiscovery EvalPlan ORClockPolicy Finset
variable {n : ℕ} {Z : Type*}

private theorem stage_bounds (N : ℕ) (u : Fin N → Tick n) (m : ℕ) (hu : ∀ i, (u i).1 < m) :
    ∀ k ∈ stageList _ (times [] (scheduled N u)), k < m := by
  induction N with
  | zero => simp [scheduled,times,stageList]
  | succ N ih =>
    intro k hk
    rcases List.mem_cons.mp hk with eq|tail
    · exact eq ▸ hu 0
    · exact ih (fun i => u i.succ) (fun i => hu i.succ) k tail

private theorem grid_prefix (m M : ℕ) (hm : m ≤ M) :
    stageList (Clock n m) (stages n m) <+: stageList (Clock n M) (stages n M) := by
  have P (N K : ℕ) (hn : N ≤ K) (u : Fin N → Tick n) (v : Fin K → Tick n)
      (agree : ∀ i, u i = v (i.castLE hn)) :
      stageList _ (times [] (scheduled N u)) <+: stageList _ (times [] (scheduled K v)) := by
    induction N generalizing K with
    | zero => exact List.nil_prefix
    | succ N ih =>
      cases K with
      | zero => omega
      | succ K =>
        have hk : N ≤ K := by omega
        have h0 : u 0 = v 0 := agree 0
        have ha (i : Fin N) : u i.succ = v (i.castLE hk).succ := agree i.succ
        have tail := ih K hk (fun i => u i.succ) (fun i => v i.succ) ha
        change (u 0).1 :: _ <+: (v 0).1 :: _
        rw [h0]
        exact List.cons_prefix_cons.mpr ⟨rfl,tail⟩
  exact P _ _ (Nat.mul_le_mul_right _ hm) (gridTick n m) (gridTick n M) (fun _ => rfl)

private theorem average_bound {ι} {s : Slots ι} [DecidableEq ι] (ps : s.Params)
    (hp : s.interior ps) (f : s.Bits → ℝ) (C : ℝ) (h : ∀ x, f x ≤ C) :
    average s ps f ≤ C := by
  unfold average
  rw [Slots.total_sum]
  calc
    _ ≤ ∑ x, s.prob ps x * C := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (s.prob_pos ps hp x).le)
    _ = _ := by rw [←sum_mul,←Slots.total_sum,Slots.prob_total,one_mul]

private theorem mean_penalty {m : ℕ} (p : Program n m Z) (b q : ℕ → ℝ)
    (hb : ∀ k, 0 < b k) (hq : ∀ k, 0 < q k) :
    ∑ x, ORClockPrior.density n (fun k : Fin m => b k) x * z p b q x =
      charge p.first ((Clock n m).rates (stages n m) b)
        ((Clock n m).rates (stages n m) (fun k => b k * Real.log (b k / q k))) := by
  rw [←average_score]
  unfold average
  rw [show (Clock n m).total (fun x => (Clock n m).prob ((Clock n m).rates (stages n m) b) x * _) = _
    from grid_prior ([] : List (Pool n)) m b _]
  simp [z,history,fillMatrix,Slots.log_penalty _ _ _ b q hb hq]

private theorem alt_le (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (j h : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (k : ℕ) :
    0 < Slots.honestAlt b j h θ k ∧ Slots.honestAlt b j h θ k ≤ b k := by
  have B := hb k
  have base : 0 < Slots.honestBase b j h k ∧ Slots.honestBase b j h k ≤ b k := by
    unfold Slots.honestBase
    split
    · exact ⟨by positivity,div_le_self B.le (one_le_pow₀ (by norm_num))⟩
    · exact ⟨B,le_rfl⟩
  unfold Slots.honestAlt Slots.tilted
  split
  · exact ⟨mul_pos (by linarith) base.1,(mul_le_of_le_one_left base.1.le (by linarith)).trans base.2⟩
  · exact base

/-- All first likelihood costs, evaluated on their own anchor priors, bounded
by the positive-read budget of the longest common first scan. -/
theorem first_sum (p : (m : ℕ) → Program n m Z) (M w : ℕ) (J : Finset ℕ)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hu : ∀ k < M, b k < 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (within : ∀ j ∈ J, ∀ h < w, j+h+1 ≤ M)
    (pr : ∀ m ≤ M, Prefix (p m).first (p M).first)
    (F : ℝ) (bound : ∀ x, (hits (p M).first x : ℝ) ≤ F) :
    ∑ h ∈ range w, ∑ j ∈ J, ∑ x,
      ORClockPrior.density n (fun k : Fin (j+h+1) => b k) x * z (p (j+h+1)) b (Slots.honestAlt b j h θ) x ≤
      (w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2*F := by
  let L := (w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2
  have extend (j h : ℕ) (size : j+h+1 ≤ M) :
      ∑ x, ORClockPrior.density n (fun k : Fin (j+h+1) => b k) x * z (p (j+h+1)) b (Slots.honestAlt b j h θ) x ≤
        ∑ x, ORClockPrior.density n (fun k : Fin M => b k) x * z (p M) b (Slots.honestAlt b j h θ) x := by
    have q := alt_le b hb j h hθ hm
    rw [mean_penalty _ _ _ hb (fun k => (q k).1),mean_penalty _ _ _ hb (fun k => (q k).1)]
    apply prefix_le (pr _ size) _ _ _ _ (grid_prefix _ _ size)
    intro k hk
    have small := stage_bounds (M*n) (gridTick n M) M (fun i => i.divNat.isLt) k hk
    exact ⟨(hb k).le,(hu k small).le,mul_nonneg (hb k).le
      (Real.log_nonneg ((one_le_div (q k).1).mpr (q k).2))⟩
  have per (H : (Clock n M).History) :
      ∑ h ∈ range w, ∑ j ∈ J,
        Real.log ((Clock n M).penalty ((Clock n M).rates (stages n M) b)
          ((Clock n M).rates (stages n M) (Slots.honestAlt b j h θ)) H) ≤
          L * (Clock n M).wins H := by
    calc
      _ ≤ ∑ h ∈ range w, (((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2*(Clock n M).wins H) := by
        apply sum_le_sum
        intro h hi
        have hw : (h:ℝ) ≤ w := by exact_mod_cast (mem_range.mp hi).le
        refine (Slots.sum_offset _ _ H J b hb h hm).trans ?_
        gcongr
      _ = _ := by dsimp [L]; simp; ring
  have Lnn : 0 ≤ L := by dsimp [L]; positivity
  let D (x : Fin n → Fin M → Bool) := ORClockPrior.density n (fun k : Fin M => b k) x
  have Dpos (x) : 0 ≤ D x := ORClockPrior.density_nonneg _ (fun k : Fin M => b k)
    (fun k => ⟨(hb _).le,(hu k k.isLt).le⟩) x
  calc
    _ ≤ ∑ h ∈ range w, ∑ j ∈ J, ∑ x, D x * z (p M) b (Slots.honestAlt b j h θ) x :=
      sum_le_sum (fun h hh => sum_le_sum (fun j hj => extend j h (within j hj h (mem_range.mp hh))))
    _ = ∑ x, D x * ∑ h ∈ range w, ∑ j ∈ J, z (p M) b (Slots.honestAlt b j h θ) x := by
      simp_rw [mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [sum_comm]
    _ ≤ ∑ x, D x*(L*F) := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left ((per (history (p M) x)).trans
        (mul_le_mul_of_nonneg_left (bound (fillMatrix x)) Lnn)) (Dpos x)
    _ = _ := by rw [←sum_mul,show ∑ x,D x = 1 from ORClockPolicy.normalization M b,one_mul]

private theorem rates_in {s : Slots ι} (ks : s.Stages) (m : ℕ) (p q : ℕ → ℝ)
    (hw : Within s ks m) (he : ∀ k < m, p k = q k) :
    s.rates ks p = s.rates ks q := by
  induction s with
  | nil => rfl
  | step a t ih => obtain ⟨k,ks⟩ := ks; simp only [Slots.rates,he k hw.1,ih ks hw.2]

theorem second_sum (a : ℕ) (p : Program n (a+1) Z) (b : ℕ → ℝ) (J : Finset ℕ)
    (x : Fin n → Fin (a+1) → Bool) {θ : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2)
    (hb : ∀ k < a+1, 0 < b k ∧ b k ≤ 1/2) (B : ℝ)
    (bound : ∀ y, (hits (p.second (history p x)) ((Clock n (a+1)).patch (history p x) y) : ℝ) ≤ B) :
    ∑ j ∈ J, kl p (Slots.honestBase b j (a-j)) (Slots.honestAlt b j (a-j) θ) x ≤ 4*θ^2*B := by
  let s := Clock n (a+1)
  let ks := stages n (a+1)
  let h := history p x
  let P := free h (p.second h)
  let bc k := if k < a+1 then b k else 1/4
  have hbc (k : ℕ) : 0 < bc k ∧ bc k ≤ 1/2 := by
    by_cases sm : k < a+1
    · simpa only [bc,sm,↓reduceIte] using hb k sm
    · simp only [bc,sm,↓reduceIte]; norm_num
  have honest (j k : ℕ) : 0 < Slots.honestBase bc j (a-j) k ∧ Slots.honestBase bc j (a-j) k < 1 := by
    have C := hbc k
    unfold Slots.honestBase
    split
    · exact ⟨div_pos C.1 (by positivity),(div_le_self C.1.le (one_le_pow₀ (by norm_num))).trans_lt (by linarith)⟩
    · exact ⟨C.1,by linarith⟩
  have same (j k : ℕ) (hk : k ≤ j) : Slots.honestBase bc j (a-j) k = bc k := by simp [Slots.honestBase,not_lt.mpr hk]
  have V := sum_KL P ks J bc (fun j => Slots.honestBase bc j (a-j)) hθ hm
    (grid_chronological _ _) hbc honest same
  have changeRates (q q' : ℕ → ℝ) (he : ∀ k < a+1, q k = q' k) :
      s.rates ks q = s.rates ks q' := rates_in _ (a+1) _ _ grid_within he
  have eq (j : ℕ) : kl p (Slots.honestBase b j (a-j)) (Slots.honestAlt b j (a-j) θ) x =
      KL P (s.rates ks (Slots.honestBase bc j (a-j))) (s.rates ks (Slots.tilted (Slots.honestBase bc j (a-j)) j θ)) := by
    change KL P (s.rates ks (Slots.honestBase b j (a-j))) (s.rates ks (Slots.honestAlt b j (a-j) θ)) = _
    congr 1
    · apply changeRates
      intro k hk; simp only [Slots.honestBase,bc,hk,↓reduceIte]
    · apply changeRates
      intro k hk; simp only [Slots.honestAlt,Slots.tilted,Slots.honestBase,bc,hk,↓reduceIte]
  simp_rw [eq]
  apply V.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact average_bound _ (grid_interior _ (fun k _ => ⟨(hbc k).1,(hbc k).2.trans_lt (by norm_num)⟩)) _ B
    (fun y => (by exact_mod_cast free_hits_le (p.second h) h y : (hits P y : ℝ) ≤ _).trans (bound y))

end EvalClock
