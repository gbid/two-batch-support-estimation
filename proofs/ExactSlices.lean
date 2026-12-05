import TestingLower

namespace ExactSlices

open TestingLower

noncomputable section

/-- Low/high answers and forced termination after a fixed number of fresh probes. -/
inductive Answer where
  | low | high | cap
deriving DecidableEq

/-- The scan tree retains only fresh membership probes. `predict` identifies
the bit value that finishes the current oracle call. -/
inductive Scan where
  | leaf (result : Answer) (queriesBegun : Nat)
  | coin (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) (zero one : Scan)
  | probe (predict : Bool) (zero one : Scan)

def prob (h k j s : ℝ) := (h-s)/(4*k-j)

def expectation (h k : ℝ) (f : Answer → Nat → ℝ) (j s : ℝ) : Scan → ℝ
  | .leaf a n => f a n
  | .coin w _ _ z o => mix w (expectation h k f j s z) (expectation h k f j s o)
  | .probe _ z o => mix (prob h k j s) (expectation h k f (j+1) s z)
                                         (expectation h k f (j+1) (s+1) o)

def fresh (h k j s : ℝ) : Scan → ℝ
  | .leaf _ _ => 0
  | .coin w _ _ z o => mix w (fresh h k j s z) (fresh h k j s o)
  | .probe _ z o => 1 + mix (prob h k j s) (fresh h k (j+1) s z) (fresh h k (j+1) (s+1) o)

/-- Predicate records the cap on fresh probes and pays at most one
successful prediction per begun call along each path. -/
def Valid (t j : ℝ) (paid : Nat) : Scan → Prop
  | .leaf a n => paid ≤ n ∧ (a = .cap → t ≤ j)
  | .coin _ _ _ z o => Valid t j paid z ∧ Valid t j paid o
  | .probe b z o => j < t ∧
      Valid t (j+1) (paid + (if b then 0 else 1)) z ∧
      Valid t (j+1) (paid + (if b then 1 else 0)) o

private theorem posterior {k g j s : ℝ} (hk : 0 < k) (hg : 0 ≤ g) (hgk : g ≤ k)
    (_hj : 0 ≤ j) (hjk : j ≤ k/2) (hs : 0 ≤ s) (hsj : s ≤ j) :
    1/8 ≤ prob k k j s ∧ prob k k j s ≤ prob (k+g) k j s ∧
    prob (k+g) k j s ≤ 4/7 ∧ prob (k+g) k j s - prob k k j s ≤ 2/7*(g/k) := by
  have hd : 0 < 4*k-j := by linarith
  simp only [prob]
  refine ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_div_iff_of_pos_right hd).2 (by linarith),
    (div_le_iff₀ hd).2 (by linarith), ?_⟩
  rw [←sub_div, div_le_iff₀ hd]
  field_simp
  nlinarith [mul_nonneg hg (show 0 ≤ k-2*j by linarith)]

private theorem kl_chi {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    binaryKL p q ≤ (q-p)^2/(q*(1-q)) := by
  have hp' : 0 < 1-p := by linarith
  have hq' : 0 < 1-q := by linarith
  have h₀ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp' hq')) hp'.le
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  calc
    _ ≤ (1-p)*((1-p)/(1-q)-1) + p*(p/q-1) := add_le_add h₀ h₁
    _ = _ := by field_simp; ring

/-- The directional information in one exact-slice posterior probe. -/
theorem posterior_information {k g j s : ℝ} (hk : 0 < k) (hg : 0 ≤ g) (hgk : g ≤ k)
    (hj : 0 ≤ j) (hjk : j ≤ k/2) (hs : 0 ≤ s) (hsj : s ≤ j) :
    binaryKL (prob k k j s) (prob (k+g) k j s) ≤ 2*(g/k)^2 := by
  obtain ⟨hp,hpq,hq,hd⟩ := posterior hk hg hgk hj hjk hs hsj
  let p := prob k k j s
  let q := prob (k+g) k j s
  change 1/8 ≤ p at hp
  change p ≤ q at hpq
  change q ≤ 4/7 at hq
  change q-p ≤ _ at hd
  have hden : 3/56 ≤ q*(1-q) := by
    nlinarith [mul_nonneg (show 0 ≤ q-1/8 by linarith) (show 0 ≤ 1-q by linarith)]
  have hsquare := mul_self_le_mul_self (show 0 ≤ q-p by linarith) hd
  have hc := kl_chi (show 0<p by linarith) (show p<1 by linarith)
                    (show 0<q by linarith) (show q<1 by linarith)
  apply hc.trans
  rw [div_le_iff₀ (show 0 < q*(1-q) by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hden (sq_nonneg (g/k)), sq_nonneg (g/k)]

private theorem positive (tree : Scan) {k g t j s : ℝ} {a : Nat}
    (hk : 0 < k) (hg : 0 ≤ g) (hgk : g ≤ k) (htk : t ≤ k/2)
    (hj : 0 ≤ j) (hs : 0 ≤ s) (hsj : s ≤ j) (hv : Valid t j a tree)
    {f : Answer → Nat → ℝ} (hf : ∀ b n, 0 < f b n) : 0 < expectation (k+g) k f j s tree := by
  induction tree generalizing j s a with
  | leaf b n => exact hf b n
  | coin w hw h1 z o iz io => exact mix_pos hw h1 (iz hj hs hsj hv.1) (io hj hs hsj hv.2)
  | probe b z o iz io =>
    obtain ⟨hp,hpq,hq,_⟩ := posterior hk hg hgk hj (le_trans hv.1.le htk) hs hsj
    exact mix_pos (by linarith) (by linarith)
      (iz (by linarith) hs (by linarith) hv.2.1) (io (s := s+1) (by linarith) (by linarith) (by linarith) hv.2.2)

private theorem information (tree : Scan) {k g t j s : ℝ} {a : Nat}
    (hk : 0 < k) (hg : 0 ≤ g) (hgk : g ≤ k) (htk : t ≤ k/2)
    (hj : 0 ≤ j) (hs : 0 ≤ s) (hsj : s ≤ j) (hv : Valid t j a tree)
    {f : Answer → Nat → ℝ} (hf : ∀ b n, 0 < f b n) :
    expectation k k (fun b n => Real.log (f b n)) j s tree ≤
    Real.log (expectation (k+g) k f j s tree) + fresh k k j s tree * (2*(g/k)^2) := by
  induction tree generalizing j s a with
  | leaf b n => simp [expectation,fresh]
  | coin w hw h1 z o iz io =>
    have h := mix_mono hw h1 (iz hj hs hsj hv.1) (io hj hs hsj hv.2)
    have hl := log_mix hw h1 (positive z hk hg hgk htk hj hs hsj hv.1 hf)
      (positive o hk hg hgk htk hj hs hsj hv.2 hf)
    simp only [expectation,fresh,mix] at *; linarith
  | probe b z o iz io =>
    have hjk := le_trans hv.1.le htk
    obtain ⟨hp,hpq,hq,_⟩ := posterior hk hg hgk hj hjk hs hsj
    have h := mix_mono (show 0 ≤ prob k k j s by linarith) (by linarith)
      (iz (by linarith) hs (by linarith) hv.2.1)
      (io (s := s+1) (by linarith) (by linarith) (by linarith) hv.2.2)
    have hl := change_bias (show 0<prob k k j s by linarith) (by linarith)
      (show 0<prob (k+g) k j s by linarith) (by linarith)
      (positive z hk hg hgk htk (by linarith) hs (by linarith) hv.2.1 hf)
      (positive o (s := s+1) hk hg hgk htk (by linarith) (by linarith) (by linarith) hv.2.2 hf)
    have hkl := posterior_information hk hg hgk hj hjk hs hsj
    simp only [expectation,fresh,mix] at *; linarith

private theorem charge (tree : Scan) {k t j s : ℝ} {a : Nat}
    (hk : 0 < k) (htk : t ≤ k/2) (hj : 0 ≤ j) (hs : 0 ≤ s) (hsj : s ≤ j)
    (hv : Valid t j a tree) :
    (a : ℝ) + (1/8)*fresh k k j s tree ≤ expectation k k (fun _ n => (n:ℝ)) j s tree := by
  induction tree generalizing j s a with
  | leaf b n => simpa [expectation,fresh] using (show (a:ℝ) ≤ n by exact_mod_cast hv.1)
  | coin w hw h1 z o iz io =>
    have h := mix_mono hw h1 (iz hj hs hsj hv.1) (io hj hs hsj hv.2)
    simp only [expectation,fresh,mix] at *; linarith
  | probe b z o iz io =>
    obtain ⟨hp,_,hq,_⟩ := posterior hk (le_refl (0:ℝ)) hk.le hj (le_trans hv.1.le htk) hs hsj
    simp only [add_zero] at hq
    have h := mix_mono (show 0 ≤ prob k k j s by linarith) (by linarith)
      (iz (by linarith) hs (by linarith) hv.2.1)
      (io (s := s+1) (by linarith) (by linarith) (by linarith) hv.2.2)
    cases b <;> simp [expectation,fresh,mix] at * <;> linarith

def flag (which a : Answer) (_n : Nat) : ℝ := if a = which then 1 else 0

private theorem cap_paid (tree : Scan) {k t j s : ℝ} {a : Nat}
    (hk : 0 < k) (htk : t ≤ k/2) (hj : 0 ≤ j) (hs : 0 ≤ s) (hsj : s ≤ j)
    (hv : Valid t j a tree) :
    t*expectation k k (flag .cap) j s tree ≤ j+fresh k k j s tree := by
  induction tree generalizing j s a with
  | leaf b n =>
    by_cases h : b = .cap
    · simpa [expectation,fresh,flag,h] using hv.2 h
    · simpa [expectation,fresh,flag,h] using hj
  | coin w hw h1 z o iz io =>
    have h := mix_mono hw h1 (iz hj hs hsj hv.1) (io hj hs hsj hv.2)
    simp only [expectation,fresh,mix] at *; linarith
  | probe b z o iz io =>
    obtain ⟨hp,_,hq,_⟩ := posterior hk (le_refl (0:ℝ)) hk.le hj (le_trans hv.1.le htk) hs hsj
    simp only [add_zero] at hq
    have h := mix_mono (show 0 ≤ prob k k j s by linarith) (by linarith)
      (iz (by linarith) hs (by linarith) hv.2.1)
      (io (s := s+1) (by linarith) (by linarith) (by linarith) hv.2.2)
    simp only [expectation,fresh,mix] at *; linarith

private theorem affine (tree : Scan) (h k j s x y : ℝ) :
    expectation h k (fun a _ => if a = .low then x else y) j s tree =
    y + (x-y)*expectation h k (flag .low) j s tree := by
  induction tree generalizing j s with
  | leaf a n => cases a <;> simp [expectation,flag]
  | coin w hw h1 z o iz io => simp only [expectation,iz,io,mix]; ring
  | probe b z o iz io => simp only [expectation,iz,io,mix]; ring

/-- On uniform slices of sizes k and k+g in a universe of 4k coordinates,
any stopped adaptive scan satisfying the two one-sided error conditions has
the specified low-prior expected cost. Each fresh probe has the exact
without-replacement posterior. The cap itself is counted as a separate outcome. -/
theorem stopped_slice_cost (tree : Scan) {k g t δ : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hgk : g ≤ k) (hkt : k/3 ≤ t) (htk : t ≤ k/2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (hv : Valid t 0 0 tree)
    (hlo : 1-δ ≤ expectation k k (flag .low) 0 0 tree + expectation k k (flag .cap) 0 0 tree)
    (hhi : expectation (k+g) k (flag .low) 0 0 tree ≤ δ) :
    min (k/100) ((5/192)*(k/g)^2*Real.log (1/δ)) ≤
      expectation k k (fun _ n => (n:ℝ)) 0 0 tree := by
  let C := expectation k k (fun _ n => (n:ℝ)) 0 0 tree
  by_cases hC : k/100 ≤ C
  · exact (min_le_left _ _).trans hC
  apply (min_le_right _ _).trans
  have hc := charge tree hk htk (le_refl 0) (le_refl 0) (le_refl 0) hv
  have ht := cap_paid tree hk htk (le_refl 0) (le_refl 0) (le_refl 0) hv
  simp only [Nat.cast_zero,zero_add] at hc ht
  change _ ≤ C at hc
  have hcap : expectation k k (flag .cap) 0 0 tree ≤ 24/100 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right hkt (show 0 ≤ expectation k k (flag .cap) 0 0 tree by linarith)
    nlinarith [mul_pos hk (sub_pos.mpr h)]
  have hevent : 2/3 ≤ expectation k k (flag .low) 0 0 tree := by linarith
  let f : Answer → Nat → ℝ := fun a _ => if a = .low then 1/δ else 1
  have hf : ∀ a n, 0 < f a n := by intro a n; cases a <;> simp [f,hδ]
  have hi := information tree hk hg.le hgk htk (le_refl 0) (le_refl 0) (le_refl 0) hv hf
  have he : expectation (k+g) k f 0 0 tree = 1 + (1/δ-1)*expectation (k+g) k (flag .low) 0 0 tree :=
    affine tree _ _ _ _ _ _
  have hf' : (fun a n => Real.log (f a n)) =
      (fun (a : Answer) (_ : Nat) => if a = .low then Real.log (1/δ) else 0) := by
    funext a n; cases a <;> simp [f]
  rw [hf',affine,sub_zero,zero_add] at hi
  have hd : 16 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
  have hemax : expectation (k+g) k f 0 0 tree ≤ 2 := by
    rw [he]
    have hm := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 1/δ-1 by linarith)
    have hprod : (1/δ-1)*δ = 1-δ := by field_simp
    linarith
  have hlog := Real.log_le_log (positive tree hk hg.le hgk htk (le_refl 0) (le_refl 0) (le_refl 0) hv hf) hemax
  have hδlog : 4*Real.log 2 ≤ Real.log (1/δ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<16) hd
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at h; simpa using h
  have hlow := mul_le_mul_of_nonneg_right hevent (Real.log_nonneg (by linarith : 1 ≤ 1/δ))
  have hcalc := mul_le_mul_of_nonneg_right hc (sq_nonneg (g/k))
  have hres : (5/192)*Real.log (1/δ) ≤ C*(g/k)^2 := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hres (sq_nonneg (k/g))
  have cancel : (g/k)^2 * (k/g)^2 = 1 := by field_simp
  rw [mul_assoc C, cancel, mul_one] at hfinal
  change _ ≤ C
  linarith

end
end ExactSlices
