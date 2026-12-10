import ORDiscovery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace ORDiscovery.Slots

variable {ι : Type*} [DecidableEq ι]

/-- Expected sum of the predictable costs attached to inspected slots. -/
noncomputable def charge : (s : Slots ι) → Finset ι → s.Params → s.Params → ℝ
  | nil, _, _, _ => 0
  | step m t, r, (p,ps), (v,vs) =>
    (if active r m then v else 0) +
    (1-p)*charge t r ps vs + p*charge t (r \ m) ps vs

noncomputable def bernKL (p q : ℝ) :=
  p*Real.log (p/q) + (1-p)*Real.log ((1-p)/(1-q))

noncomputable def costs : (s : Slots ι) → s.Params → s.Params → s.Params
  | nil, _, _ => PUnit.unit
  | step _ t, (p,ps), (q,qs) => (bernKL p q, costs t ps qs)

def interior : (s : Slots ι) → s.Params → Prop
  | nil, _ => True
  | step _ t, (p,ps) => 0 < p ∧ p < 1 ∧ interior t ps

omit [DecidableEq ι] in
theorem total_add (s : Slots ι) (f g : s.Bits → ℝ) :
    total s (fun x => f x + g x) = total s f + total s g := by
  induction s with
  | nil => rfl
  | step m t ih => simp only [total,ih]; ring

theorem artificial_total (s : Slots ι) (r : Finset ι) (p q : s.Params) :
    total s (artificial s r p q) = 1 := by
  induction s generalizing r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨q,qs⟩ := q
    cases he : active r m <;> simp [total,artificial,total_mul,ih,coin,he]

private theorem coin_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 < coin p b := by
  cases b <;> simp [coin, *]

theorem artificial_pos (s : Slots ι) (r : Finset ι) (p q : s.Params)
    (hp : interior s p) (hq : interior s q) (x : s.Bits) : 0 < artificial s r p q x := by
  induction s generalizing r with
  | nil => exact zero_lt_one
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨q,qs⟩ := q
    obtain ⟨b,x⟩ := x
    obtain ⟨p0,p1,ph⟩ := hp
    obtain ⟨q0,q1,qh⟩ := hq
    apply mul_pos _ (ih _ ps qs ph qh x)
    cases active r m <;> simp [coin_pos,p0,p1,q0,q1]

omit [DecidableEq ι] in
theorem prob_pos (s : Slots ι) (q : s.Params) (hq : interior s q) (x : s.Bits) :
    0 < prob s q x := by
  induction s with
  | nil => exact zero_lt_one
  | step m t ih =>
    obtain ⟨q,qs⟩ := q
    obtain ⟨b,x⟩ := x
    obtain ⟨h0,h1,ht⟩ := hq
    exact mul_pos (coin_pos h0 h1 b) (ih qs ht x)

private theorem entropy_branch (t : Slots ι) (r : Finset ι) (ps qs : t.Params)
    (hp : interior t ps) (hq : interior t qs) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    total t (fun x => (a * artificial t r ps qs x) *
        Real.log (a * artificial t r ps qs x / (b * prob t qs x))) =
      a * Real.log (a/b) + a * total t (fun x => artificial t r ps qs x *
        Real.log (artificial t r ps qs x / prob t qs x)) := by
  have point (x : t.Bits) :
      a * artificial t r ps qs x * Real.log (a * artificial t r ps qs x / (b * prob t qs x)) =
      (a * Real.log (a/b)) * artificial t r ps qs x + a *
        (artificial t r ps qs x * Real.log (artificial t r ps qs x / prob t qs x)) := by
    have hu := artificial_pos t r ps qs hp hq x
    have hv := prob_pos t qs hq x
    rw [mul_div_mul_comm,Real.log_mul (div_pos ha hb).ne' (div_pos hu hv).ne']
    ring
  simp_rw [point]
  rw [total_add,total_mul,total_mul,artificial_total,mul_one]

/-- A completed second transcript may sample skipped bits at the reference
rate. Its KL is exactly the expected sum of the eligible Bernoulli KL costs.
The equality holds for all incidence matrices and strictly interior rates. -/
theorem entropy_eq_charge (s : Slots ι) (r : Finset ι) (p q : s.Params)
    (hp : interior s p) (hq : interior s q) :
    total s (fun x => artificial s r p q x *
        Real.log (artificial s r p q x / prob s q x)) =
      charge s r p (costs s p q) := by
  induction s generalizing r with
  | nil => simp [total,artificial,prob,charge]
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨q,qs⟩ := q
    obtain ⟨p0,p1,ph⟩ := hp
    obtain ⟨q0,q1,qh⟩ := hq
    cases h : active r m with
    | true =>
      simp only [total,artificial,prob,charge,costs,h,Bool.false_eq_true,↓reduceIte,coin,next]
      rw [entropy_branch t r ps qs ph qh (by linarith) (by linarith),
          entropy_branch t (r \ m) ps qs ph qh p0 q0,ih _ ps qs ph qh,ih _ ps qs ph qh]
      unfold bernKL
      ring
    | false =>
      have er : r \ m = r := inactive_next r m h true
      simp only [total,artificial,prob,charge,costs,h,Bool.false_eq_true,↓reduceIte,
        coin,next,er,zero_add]
      rw [entropy_branch t r ps qs ph qh (by linarith) (by linarith),
          entropy_branch t r ps qs ph qh q0 q0,ih _ ps qs ph qh]
      simp only [div_self (by linarith : 1-q ≠ 0),div_self q0.ne',Real.log_one,mul_zero,
        zero_add]
      ring

/-- Decreasing a sparse Bernoulli rate by relative amount θ costs at most
4pθ² units of KL. -/
theorem bernKL_relative {p θ : ℝ} (hp : 0 < p) (hu : p ≤ 1/2)
    (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) :
    bernKL p ((1-θ)*p) ≤ 4*p*θ^2 := by
  let q := (1-θ)*p
  have hq : 0 < q := mul_pos (by linarith) hp
  have hqp : q ≤ p := by dsimp [q]; nlinarith [mul_nonneg hθ hp.le]
  have hqq : 0 < 1-q := by linarith
  have hp1 : 0 < 1-p := by linarith
  have L := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have R := Real.log_le_sub_one_of_pos (div_pos hp1 hqq)
  have den : p/4 ≤ q*(1-q) := by
    have hhalf : p/2 ≤ q := by dsimp [q]; nlinarith [mul_nonneg (show 0 ≤ 1/2-θ by linarith) hp.le]
    nlinarith [mul_le_mul hhalf (show 1/2 ≤ 1-q by linarith) (by norm_num) hq.le]
  calc
    bernKL p q ≤ p*(p/q-1)+(1-p)*((1-p)/(1-q)-1) :=
      add_le_add (mul_le_mul_of_nonneg_left L hp.le) (mul_le_mul_of_nonneg_left R hp1.le)
    _ = (p-q)^2/(q*(1-q)) := by field_simp [hq.ne',hqq.ne']; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (mul_pos hq hqq)]
      have eq : p-q = θ*p := by dsimp [q]; ring
      rw [eq]
      nlinarith [mul_le_mul_of_nonneg_left den (show 0 ≤ 4*p*θ^2 by positivity)]

/-- The expected number of second discoveries is at most the batch width. -/
theorem charge_wins_le (s : Slots ι) (r : Finset ι) (p : s.Params) (hp : valid s p) :
    charge s r p p ≤ r.card := by
  induction s generalizing r with
  | nil => simp [charge]
  | step m t ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨h0,h1,ht⟩ := hp
    have right := mul_le_mul_of_nonneg_left (ih (r \ m) ps ht) h0
    have left := mul_le_mul_of_nonneg_left (ih r ps ht) (by linarith : 0 ≤ 1-p)
    cases h : active r m with
    | false =>
      have er : r \ m = r := inactive_next r m h true
      simp only [charge,h,Bool.false_eq_true,↓reduceIte,zero_add,er]
      linarith [ih r ps ht]
    | true =>
      obtain ⟨i,hi⟩ : (r ∩ m).Nonempty := by simpa [active] using h
      obtain ⟨hir,him⟩ := Finset.mem_inter.mp hi
      have strict : r \ m ⊂ r :=
        (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨i,hir,by simp [him]⟩
      have bound : ((r \ m).card : ℝ)+1 ≤ r.card := by exact_mod_cast Finset.card_lt_card strict
      simp only [charge,h,↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_left bound h0]

end ORDiscovery.Slots
