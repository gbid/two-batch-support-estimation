import Mathlib

/-! Finite rational replacement for the volume step in adaptive mass simulation. -/
namespace FiniteGrid

noncomputable section

/-- One integer clears every coefficient in a finite rational alphabet. -/
theorem common_denominator (C : Finset ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ c ∈ C, ∃ a : ℤ, c * (D : ℚ) = a := by
  refine ⟨∏ c ∈ C, c.den, Finset.prod_pos (fun c _ => c.den_pos), ?_⟩
  intro c hc
  obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem Rat.den hc
  refine ⟨c.num * (q : ℤ), ?_⟩
  rw [hq,Nat.cast_mul,← mul_assoc]
  have hd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  have he : c * (c.den : ℚ) = c.num := (eq_div_iff hd).mp c.num_div_den.symm
  simp [he]

/-- The diagonal embedding of an integer lattice into rational weight space. -/
def embed {m : ℕ} (D G : ℕ) (u : Fin m → ℤ) (i : Fin m) : ℚ :=
  (D : ℚ)^i.val * u i / G

/-- Each upper triangular rational substitution with unit diagonal preserves
this lattice, even if its coefficients are selected after looking at the input. -/
theorem lattice_closed {m D G : ℕ} (C : Finset ℚ)
    (clear : ∀ c ∈ C, ∃ a : ℤ, c * (D : ℚ) = a)
    (u : Fin m → ℤ) (M : Matrix (Fin m) (Fin m) ℚ)
    (below : ∀ i j, j < i → M i j = 0) (diag : ∀ i, M i i = 1)
    (above : ∀ i j, i < j → M i j ∈ C) :
    ∃ v : Fin m → ℤ, M.mulVec (embed D G u) = embed D G v := by
  classical
  have term (i j : Fin m) : ∃ a : ℤ,
      M i j * embed D G u j = (D : ℚ)^i.val * a / G := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact ⟨0,by simp [below i j h]⟩
    · exact ⟨u j,by simp [diag,embed]⟩
    · obtain ⟨p,hp⟩ := clear _ (above _ _ h)
      have hn : j.val = i.val + 1 + (j.val-i.val-1) := by have := h; omega
      refine ⟨p * (D : ℤ)^(j.val-i.val-1) * u j, ?_⟩
      unfold embed
      conv_lhs => arg 2; arg 1; arg 1; rw [hn,pow_add,pow_succ]
      push_cast
      linear_combination ((D : ℚ)^i.val * (D : ℚ)^(j.val-i.val-1) * u j / G) * hp
  choose a ha using term
  refine ⟨fun i => ∑ j, a i j,?_⟩
  funext i
  change ∑ j, M i j * embed D G u j = _
  simp_rw [ha]
  simp [embed,Finset.mul_sum,Finset.sum_div]

/-- Integer box whose ith coordinate has length exactly W k_i. -/
def box {m : ℕ} (A W : ℕ) (k : Fin m → ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset (fun i => Finset.Ico ((A*k i : ℕ) : ℤ) (((A+W)*k i : ℕ) : ℤ))

theorem card_box {m : ℕ} (A W : ℕ) (k : Fin m → ℕ) :
    (box A W k).card = W^m * ∏ i, k i := by
  have width (i : Fin m) : (Finset.Ico ((A*k i : ℕ) : ℤ) (((A+W)*k i : ℕ) : ℤ)).card = W*k i := by
    rw [Int.card_Ico, add_mul, Nat.cast_add, add_sub_cancel_left,Int.toNat_natCast]
  rw [box,Fintype.card_piFinset]
  simp only [width,Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin]

/-- For every event the discrepancy of counts after an injection is at most
its number of inputs outside an interior that maps into the original box. -/
theorem finite_event {α : Type*} [DecidableEq α] (B I : Finset α) (hIB : I ⊆ B)
    (F : α → α) (hinj : Function.Injective F) (hin : ∀ z ∈ I, F z ∈ B)
    (E : α → Prop) [DecidablePred E] :
    (B.filter (fun z => E (F z))).card ≤ (B.filter E).card + (B.card-I.card) := by
  classical
  let S := B.filter (fun z => E (F z))
  have hi : (S.filter (fun z => z∈I)).card ≤ (B.filter E).card := by
    apply Finset.card_le_card_of_injOn F _ hinj.injOn
    intro z hz
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hin z hi,(Finset.mem_filter.mp hs).2⟩
  have ho : (S.filter (fun z => z∉I)).card ≤ (B \ I).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hs).1,hi⟩
  have hc := Finset.card_filter_add_card_filter_not (s:=S) (fun z => z∈I)
  rw [Finset.card_sdiff_of_subset hIB] at ho
  change S.card ≤ _
  omega

/-- Finite analogue of the geometric probability estimate for every event.
No measurability is required. P controls the desired accuracy and k_i may
be arbitrary coordinate-dependent integers. -/
theorem box_event {m P : ℕ} (hP : 2 ≤ P) (k : Fin m → ℕ)
    (F : (Fin m → ℤ) → (Fin m → ℤ)) (hinj : Function.Injective F)
    (move : ∀ z ∈ box P P k, ∀ i, |F z i - z i| ≤ (k i : ℤ))
    (E : (Fin m → ℤ) → Prop) [DecidablePred E] :
    ((box P P k).filter (fun z => E (F z))).card * P ≤
      ((box P P k).filter E).card * P + 2*m*(box P P k).card := by
  classical
  let I := box (P+1) (P-2) k
  let B := box P P k
  have ends : P + 1 + (P - 2) + 1 = P + P := by omega
  have interior (z : Fin m → ℤ) (hz : z ∈ I) (i : Fin m) :
      ((P * k i : ℕ) : ℤ) + (k i : ℤ) ≤ z i ∧ z i + (k i : ℤ) < (((P+P)*k i : ℕ) : ℤ) := by
    have hh := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
    have he := congrArg (fun a : ℕ => (a * k i : ℤ)) ends
    push_cast at hh he ⊢
    constructor <;> nlinarith [hh.1,hh.2]
  have hs : I ⊆ B := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := interior z hz i
    apply Finset.mem_Ico.mpr
    omega
  have hf (z : Fin m → ℤ) (hz : z∈I) : F z ∈ B := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := interior z hz i
    have hm := abs_le.mp (move z (hs hz) i)
    apply Finset.mem_Ico.mpr
    omega
  have h := finite_event B I hs F hinj hf E
  have hcard : (B.card-I.card)*P ≤ 2*m*B.card := by
    have hpos : 0 < (P : ℝ) := by exact_mod_cast (show 0<P by omega)
    have hp₂ : (2:ℝ) ≤ P := by exact_mod_cast hP
    have hfrac : -1 ≤ (P-2:ℝ)/P := by apply (le_div_iff₀ hpos).mpr; linarith
    have hbern := one_add_mul_sub_le_pow hfrac m
    have hmul := mul_le_mul_of_nonneg_right hbern (show 0 ≤ (P:ℝ)^m by positivity)
    rw [div_pow] at hmul
    field_simp [ne_of_gt hpos] at hmul
    have hq : (P:ℝ)^m*(P:ℝ) ≤ ((P:ℝ)-2)^m*(P:ℝ)+2*m*(P:ℝ)^m := by nlinarith
    rw [show (P : ℝ)-2 = ((P-2 : ℕ) : ℝ) by simp [Nat.cast_sub hP]] at hq
    have hqn : P^m*P ≤ (P-2)^m*P+2*m*P^m := by exact_mod_cast hq
    have hk := Nat.mul_le_mul_right (∏ i,k i) hqn
    rw [show B.card = _ from card_box P P k,show I.card = _ from card_box (P+1) (P-2) k,Nat.sub_mul]
    apply Nat.sub_le_iff_le_add.mpr
    calc
      P^m * (∏ i,k i) * P = (P^m * P) * ∏ i,k i := by ring
      _ ≤ ((P-2)^m*P+2*m*P^m) * ∏ i,k i := hk
      _ = _ := by ring
  have hh := Nat.mul_le_mul_right P h
  rw [Nat.add_mul] at hh
  change (B.filter (fun z => E (F z))).card * P ≤ (B.filter E).card * P + 2*m*B.card
  omega

end
end FiniteGrid
