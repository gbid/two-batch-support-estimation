import ORClockInformation

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots Finset
variable {n : ℕ}

noncomputable def average (s : Slots ι) (p : s.Params) (f : s.Bits → ℝ) :=
  total s (fun x => prob s p x * f x)

theorem average_step (m : Finset ι) (s : Slots ι) (p : ℝ) (ps : s.Params)
    (f : (Slots.step m s).Bits → ℝ) :
    average (.step m s) (p,ps) f =
      (1-p)*average s ps (fun x => f (false,x)) + p*average s ps (fun x => f (true,x)) := by
  simp only [average,total,prob,coin,Bool.false_eq_true,↓reduceIte,mul_assoc,total_mul]

theorem average_add_const [DecidableEq ι] (s : Slots ι) (p : s.Params) (c : ℝ) (f : s.Bits → ℝ) :
    average s p (fun x => c + f x) = c + average s p f := by
  unfold average
  simp_rw [mul_add,fun x => mul_comm (prob s p x) c]
  rw [total_add,total_mul,prob_total,mul_one]

theorem average_score [DecidableEq ι] (s : Slots ι) (ks : s.Stages) (r : Finset ι)
    (b f : ℕ → ℝ) :
    average s (rates s ks b) (fun x => score s ks (trace s r x) f) =
      charge s r (rates s ks b) (rates s ks (fun k => b k * f k)) := by
  induction s generalizing r with
  | nil => simp [average,total,prob,score,charge]
  | step m t ih =>
    obtain ⟨k,ks⟩ := ks
    rw [rates,average_step]
    cases h : active r m <;>
      simp only [trace,score,charge,rates,h,next,Bool.false_eq_true,↓reduceIte,
        Option.some.injEq,reduceCtorEq,zero_add,average_add_const,ih]
    all_goals ring

private theorem charge_nonneg_grid (qs : List (Pool n)) (N : ℕ) (u : Fin N → Tick n)
    (b f : ℕ → ℝ) (r : Finset (Fin qs.length))
    (bounds : ∀ i, 0 ≤ b (u i).1 ∧ b (u i).1 ≤ 1 ∧ 0 ≤ f (u i).1) :
    0 ≤ charge _ r (rates _ (times qs (scheduled N u)) b)
      (rates _ (times qs (scheduled N u)) f) := by
  induction N generalizing r with
  | zero => rfl
  | succ N ih =>
    change 0 ≤ (if active r (column qs (u 0).2) then f (u 0).1 else 0) +
      (1-b (u 0).1)*_ + b (u 0).1*_
    have head : 0 ≤ (if active r (column qs (u 0).2) then f (u 0).1 else 0) := by
      split <;> first | exact (bounds 0).2.2 | rfl
    exact add_nonneg (add_nonneg head (mul_nonneg (sub_nonneg.mpr (bounds 0).2.1)
      (ih _ r (fun i => bounds i.succ)))) (mul_nonneg (bounds 0).1 (ih _ _ (fun i => bounds i.succ)))

/-- Appending later stages can only increase any nonnegative charge on one
common first scan, including when a pool contains labels from many stages. -/
theorem prefix_charge_le (qs : List (Pool n)) (N M : ℕ) (hn : N ≤ M)
    (u : Fin N → Tick n) (v : Fin M → Tick n) (b f : ℕ → ℝ) (r : Finset (Fin qs.length))
    (agree : ∀ i, u i = v (i.castLE hn))
    (bounds : ∀ i, 0 ≤ b (v i).1 ∧ b (v i).1 ≤ 1 ∧ 0 ≤ f (v i).1) :
    charge _ r (rates _ (times qs (scheduled N u)) b) (rates _ (times qs (scheduled N u)) f) ≤
      charge _ r (rates _ (times qs (scheduled M v)) b) (rates _ (times qs (scheduled M v)) f) := by
  induction N generalizing M r with
  | zero => exact charge_nonneg_grid qs M v b f r bounds
  | succ N ih =>
    cases M with
    | zero => omega
    | succ M =>
      have h' : N ≤ M := by omega
      have h0 : u 0 = v 0 := agree 0
      have ha (i : Fin N) : u i.succ = v (i.castLE h').succ := agree i.succ
      have hb (i : Fin M) := bounds i.succ
      have L := ih M h' (fun i => u i.succ) (fun i => v i.succ) r ha hb
      have R := ih M h' (fun i => u i.succ) (fun i => v i.succ) (r \ column qs (v 0).2) ha hb
      simp only [scheduled,times,design,rates,charge,h0]
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left L (sub_nonneg.mpr (bounds 0).2.1)) _)
        (mul_le_mul_of_nonneg_left R (bounds 0).1)

noncomputable def prefixPenalty (qs : List (Pool n)) (m : ℕ) (b q : ℕ → ℝ) :=
  let s := design qs (grid n m)
  let ks := times qs (grid n m)
  average s (rates s ks b) (fun x => Real.log (penalty s (rates s ks b) (rates s ks q) (trace s univ x)))

theorem prefixPenalty_mono (qs : List (Pool n)) (m M : ℕ) (hm : m ≤ M)
    (b q : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hq : ∀ k, 0 < q k ∧ q k ≤ b k)
    (hu : ∀ k < M, b k ≤ 1) : prefixPenalty qs m b q ≤ prefixPenalty qs M b q := by
  unfold prefixPenalty
  simp_rw [log_penalty _ _ _ b q hb (fun k => (hq k).1)]
  rw [average_score,average_score]
  apply prefix_charge_le qs (m*n) (M*n) (Nat.mul_le_mul_right _ hm) _ _ b _ _
  · intro j
    apply Prod.ext
    · rfl
    · rfl
  · intro i
    have hk : (gridTick n M i).1 < M := i.divNat.isLt
    have qpos := hq (gridTick n M i).1
    exact ⟨(hb _).le,hu _ hk,mul_nonneg (hb _).le
      (Real.log_nonneg ((one_le_div qpos.1).mpr qpos.2))⟩

private theorem alt_le (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (j h : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (k : ℕ) :
    0 < honestAlt b j h θ k ∧ honestAlt b j h θ k ≤ b k := by
  have bpos := hb k
  have base : 0 < honestBase b j h k ∧ honestBase b j h k ≤ b k := by
    unfold honestBase
    split
    · exact ⟨by positivity,div_le_self bpos.le (one_le_pow₀ (by norm_num))⟩
    · exact ⟨bpos,le_rfl⟩
  unfold honestAlt tilted
  split
  · exact ⟨mul_pos (by linarith) base.1,
      (mul_le_of_le_one_left base.1.le (by linarith)).trans base.2⟩
  · exact base

/-- Summed first-anchor cost with each test evaluated under its ACTUAL anchor
j+h. The comparison with a longer common clock is proved by prefix monotonicity. -/
theorem sum_prefixPenalty (qs : List (Pool n)) (M w : ℕ) (J : Finset ℕ)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) (hu : ∀ k < M, b k ≤ 1) {θ : ℝ}
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (within : ∀ j ∈ J, ∀ h < w, j+h+1 ≤ M) :
    ∑ h ∈ range w, ∑ j ∈ J, prefixPenalty qs (j+h+1) b (honestAlt b j h θ) ≤
      (w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2 * qs.length := by
  calc
    _ ≤ ∑ h ∈ range w, ∑ j ∈ J, prefixPenalty qs M b (honestAlt b j h θ) := by
      exact sum_le_sum (fun h hh => sum_le_sum (fun j hj => prefixPenalty_mono qs _ M
        (within j hj h (mem_range.mp hh)) b _ hb (alt_le b hb j h hθ hm) hu))
    _ ≤ _ := by
      unfold prefixPenalty average
      simp_rw [total_sum]
      calc
        _ = ∑ x, prob _ (rates _ (times qs (grid n M)) b) x * ∑ h ∈ range w, ∑ j ∈ J,
            Real.log (penalty _ (rates _ (times qs (grid n M)) b)
              (rates _ (times qs (grid n M)) (honestAlt b j h θ)) (trace _ univ x)) := by
          simp_rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          apply sum_congr rfl
          intro h _
          rw [Finset.sum_comm]
        _ ≤ ∑ x, prob _ (rates _ (times qs (grid n M)) b) x *
            ((w:ℝ)*((w:ℝ)+1)*((w:ℝ)+3)*Real.log 2*qs.length) := by
          apply sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left
          · simpa only [Finset.card_univ,Fintype.card_fin] using
              first_window _ (times qs (grid n M)) univ x J b hb w hm
          · have pos (s : Slots (Fin qs.length)) (p : s.Params) (hp : valid s p) (x : s.Bits) : 0 ≤ prob s p x := by
              induction s with
              | nil => exact zero_le_one
              | step m t ih =>
                obtain ⟨v,p⟩ := p
                obtain ⟨b,x⟩ := x
                obtain ⟨hl,hu,ht⟩ := hp
                exact mul_nonneg (by cases b <;> simp [coin,hl,hu]) (ih _ ht _)
            apply pos
            have hv (N : ℕ) (u : Fin N → Tick n) (bounds : ∀ i, 0 ≤ b (u i).1 ∧ b (u i).1 ≤ 1) :
                valid _ (rates _ (times qs (scheduled N u)) b) := by
              induction N with
              | zero => trivial
              | succ N ih => exact ⟨(bounds 0).1,(bounds 0).2,ih _ (fun i => bounds i.succ)⟩
            exact hv _ _ (fun i => ⟨(hb _).le,hu _ i.divNat.isLt⟩)
        _ = _ := by rw [← Finset.sum_mul,← total_sum,prob_total,one_mul]

end ORClockPolicy
