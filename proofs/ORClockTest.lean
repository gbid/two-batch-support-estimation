import ORConditionalReplay
import TwoRoundOverlap

namespace ORDiscovery.Slots
open Finset
variable {ι : Type*} [DecidableEq ι]

noncomputable instance bitsFintype (s : Slots ι) : Fintype s.Bits := by
  induction s with
  | nil => exact inferInstanceAs (Fintype PUnit)
  | step _ t ih => exact inferInstanceAs (Fintype (Bool × t.Bits))

omit [DecidableEq ι] in
theorem total_sum (s : Slots ι) (f : s.Bits → ℝ) : total s f = ∑ x, f x := by
  induction s with
  | nil => simp [total]
  | step m t ih =>
    change total t (fun x => f (false,x)) + total t (fun x => f (true,x)) =
      ∑ x : Bool × t.Bits, f x
    rw [Fintype.sum_prod_type,Fintype.sum_bool,ih,ih]
    ring

theorem artificial_self (s : Slots ι) (r : Finset ι) (p : s.Params) (x : s.Bits) :
    artificial s r p p x = prob s p x := by
  induction s generalizing r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨b,x⟩ := x
    simp [artificial,prob,ih]

theorem prob_total (s : Slots ι) (p : s.Params) : total s (prob s p) = 1 := by
  simpa only [funext (artificial_self s ∅ p)] using artificial_total s ∅ p p

/-- Revealing arbitrary completion bits at the reference rates is harmless
to all decisions made using the ordinary OR vector. -/
theorem artificial_decision (s : Slots ι) (r : Finset ι) (p q : s.Params)
    (f : Finset ι → ℝ) :
    total s (fun x => artificial s r p q x * f (unanswered s r x)) =
      total s (fun x => prob s p x * f (unanswered s r x)) := by
  induction s generalizing r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨q,qs⟩ := q
    cases h : active r m with
    | true => simp only [total,artificial,prob,unanswered,h,↓reduceIte,mul_assoc,total_mul,ih]
    | false =>
      simp only [total,artificial,prob,unanswered,h,Bool.false_eq_true,↓reduceIte,
        inactive_next r m h,mul_assoc,total_mul,ih,coin]
      ring

/-- An accurate conditional decision forces the usual binary-testing lower
bound on the very KL that is charged by the second stage. -/
theorem testing_scanKL (s : Slots ι) (r : Finset ι) (p q : s.Params) (decision : Finset ι → Bool)
    (hp : interior s p) (hq : interior s q) {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (pass : 1-c ≤ total s (fun x => if decision (unanswered s r x) then prob s p x else 0))
    (fail : total s (fun x => if decision (unanswered s r x) then prob s q x else 0) ≤ c) :
    (1-c)*Real.log (1/c) - Real.log 2 ≤ scanKL s r p q := by
  classical
  let A := univ.filter (fun x => decision (unanswered s r x) = true)
  have hp1 := artificial_total s r p q
  have hq1 := prob_total s q
  have eq := artificial_decision s r p q (fun set => if decision set then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at eq
  rw [← eq] at pass
  rw [total_sum] at hp1 hq1 pass fail
  unfold scanKL
  rw [total_sum]
  apply TwoRoundOverlap.finalTest _ _ A hc hu (artificial_pos s r p q hp hq)
    (prob_pos s q hq) hp1 hq1
  · simpa only [A,Finset.sum_filter] using pass
  · simpa only [A,Finset.sum_filter] using fail

omit [DecidableEq ι] in
theorem hist_pos (s : Slots ι) (p : s.Params) (h : s.History) (hp : interior s p) :
    0 < histProb s p h := by
  induction s with
  | nil => exact zero_lt_one
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨d,h⟩ := h
    obtain ⟨p0,p1,ht⟩ := hp
    apply mul_pos _ (ih ps h ht)
    cases d with
    | none => exact zero_lt_one
    | some b => cases b <;> simp [coin, *]

/-- Detailed balance between sampling an anchor input followed by the
conditional marked set, and sampling that marked set followed by an anchor
completion. The histories must agree whenever either density is positive. -/
theorem exchange (s : Slots ι) (r : Finset ι) (p q : s.Params) (hp : interior s p)
    (x y : s.Bits) (f : s.History → s.Bits → ℝ) :
    prob s p x * (residual s q (trace s r x) y * f (trace s r x) y) =
      artificial s r p q y * (residual s p (trace s r y) x * f (trace s r y) y) := by
  classical
  have low := disintegrate s r p q x y
  have anchor := disintegrate s r p p y x
  rw [artificial_self] at anchor
  by_cases eq : trace s r y = trace s r x
  · simp only [eq,↓reduceIte] at low anchor ⊢
    rw [←low,←anchor]
    ring
  · simp only [eq,Ne.symm eq,↓reduceIte] at low anchor
    have l := (mul_eq_zero.mp low).resolve_left (hist_pos s p _ hp).ne'
    have a := (mul_eq_zero.mp anchor).resolve_left (hist_pos s p _ hp).ne'
    simp [l,a]

/-- Tower formula with the actual anchor probability on independent clocks.
It holds for an arbitrary real-valued decision and arbitrary retained event
encoded in f, without a conditional probability hypothesis. -/
theorem common_expect (s : Slots ι) (r : Finset ι) (p q : s.Params) (hp : interior s p)
    (f : s.History → s.Bits → ℝ) :
    total s (fun x => prob s p x * total s (fun y =>
      residual s q (trace s r x) y * f (trace s r x) y)) =
      total s (fun y => artificial s r p q y * f (trace s r y) y) := by
  simp_rw [total_sum,Finset.mul_sum,exchange s r p q hp _ _ f]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum,← Finset.sum_mul,← total_sum,residual_total,one_mul]

/-- Pointwise first-stage domination immediately gives the restricted average
conditional risk transfer for a decision on the full marked slot vector. -/
theorem restricted_risk (s : Slots ι) (r : Finset ι) (p q : s.Params)
    (hp : interior s p) (hq : interior s q) (ord : ordered s p q)
    (err : s.Bits → ℝ) (nn : ∀ y, 0 ≤ err y) (B : ℝ) (hB : 0 ≤ B) :
    total s (fun x => prob s p x * total s (fun y => residual s q (trace s r x) y *
      (if penalty s p q (trace s r x) ≤ B then err y else 0))) ≤
      B * total s (fun y => prob s q y * err y) := by
  classical
  rw [common_expect s r p q hp (fun h y => if penalty s p q h ≤ B then err y else 0)]
  simp_rw [total_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  split_ifs with h
  · have dom := penalty_domination s r p q y ord
    calc
      _ ≤ (B * prob s q y) * err y := mul_le_mul_of_nonneg_right
        (dom.trans (mul_le_mul_of_nonneg_right h (prob_pos s q hq y).le)) (nn y)
      _ = _ := mul_assoc _ _ _
  · simp [mul_nonneg hB (mul_nonneg (prob_pos s q hq y).le (nn y))]

end ORDiscovery.Slots
