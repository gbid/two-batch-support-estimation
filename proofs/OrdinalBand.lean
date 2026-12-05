import Mathlib

/-! Core invariants of the two-batch ordinal lower bound with exact masses. -/
namespace OrdinalBand

section Pivot
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- On appending a singleton witness row, an unprocessed column with zero in
that row is spanned precisely when its old column was already spanned. -/
theorem singleton_preserves_span (S : Set V) (w x : V) :
    (x, (0 : ℚ)) ∈ Submodule.span ℚ
        (insert (w, (1 : ℚ)) ((LinearMap.inl ℚ V ℚ) '' S)) ↔ x ∈ Submodule.span ℚ S := by
  rw [Submodule.mem_span_insert, Submodule.span_image]
  constructor
  · rintro ⟨a,z,⟨y,hy,rfl⟩,eq⟩
    have s := congrArg Prod.snd eq
    have f := congrArg Prod.fst eq
    simp at s f
    have ha : a = 0 := by simpa [eq_comm] using s
    subst a
    simp only [zero_smul,zero_add] at f
    rwa [f]
  · intro hx
    exact ⟨0,(x,0),⟨x,hx,rfl⟩,by simp⟩

/-- The witness itself is a genuine new column pivot, including when its old
measurement column was dependent before its singleton row was appended. -/
theorem witness_is_new (S : Set V) (w : V) :
    (w, (1 : ℚ)) ∉ Submodule.span ℚ ((LinearMap.inl ℚ V ℚ) '' S) := by
  rw [Submodule.span_image]
  rintro ⟨x,hx,he⟩
  simpa using congrArg Prod.snd he
end Pivot

/-- Inverse first-eligibility time change with switch t/2 and compression
speed v≥1, written with parameter v for clarity. -/
noncomputable def warp (t v e : ℝ) : ℝ :=
  if e ≤ t/2 then e else t/2 + (e-t/2)/v

/-- On every early upper threshold, both occurrence and the actual value of a
post-exit arrival agree with the unwarped chronological master. -/
theorem early_equal {t v e W c : ℝ} (hv : 0 < v) (hw : 0 ≤ W) (hc : c ≤ t/2) :
    (warp t v e + W ≤ c ↔ e+W ≤ c) ∧
      (warp t v e + W ≤ c → warp t v e + W = e+W) := by
  by_cases h : e ≤ t/2
  · simp [warp,h]
  · have late : 0 < (e-t/2)/v := div_pos (by linarith) hv
    simp only [warp,ite_eq_right h]
    constructor
    · constructor <;> intro _ <;> linarith
    · intro _; linarith

/-- For the early candidate, every comparison with an old pivot agrees, even
when the old pivot already owns a level from before the second scan. -/
theorem early_comparison {t v z e : ℝ} (hv : 0 < v) (hz : z ≤ t/2) :
    (warp t v e ≤ z ↔ e ≤ z) ∧ (z ≤ warp t v e ↔ z ≤ e) := by
  by_cases h : e ≤ t/2
  · simp [warp,h]
  · have late : 0 < (e-t/2)/v := div_pos (by linarith) hv
    simp only [warp,ite_eq_right h]
    constructor <;> constructor <;> intro _ <;> linarith

/-- Complete identity of the band perturbed by this particular test. -/
theorem band_identity {t v e W : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (hw : 0 ≤ W) :
    (t/8 < warp t v e + W ∧ warp t v e + W ≤ t/4) ↔
    (t/8 < e+W ∧ e+W ≤ t/4) := by
  have low := (early_equal (e:=e) hv hw (show t/8 ≤ t/2 by linarith)).1
  have high := (early_equal (e:=e) hv hw (show t/4 ≤ t/2 by linarith)).1
  exact and_congr (by simpa only [not_le] using not_congr low) high

/-- A fresh placement leaves room for both next gaps, whatever the next
relative order is. Strict room invariant supports n successive insertions. -/
theorem midpoint_capacity (a b k : ℕ) (room : a + 2^(k+1) ≤ b) :
    ∃ c, a < c ∧ c < b ∧ a+2^k ≤ c ∧ c+2^k ≤ b := by
  have hk : 0 < (2:ℕ)^k := by positivity
  refine ⟨a+2^k, by omega, ?_, by omega, ?_⟩
  · rw [pow_succ] at room
    have : 0 < 2^k := by positivity
    omega
  · rw [pow_succ] at room; omega

end OrdinalBand
