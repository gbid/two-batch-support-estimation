import PivotReplay
import Mathlib.LinearAlgebra.Span.Basic

/-! Chronological column exposure and the adaptive scalar mock use the same
earliest surviving coordinate for every row in the batch row space. -/

namespace EvalPivotScan

open PivotReplay

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable section

def earlierSpan (active : Fin m → Bool) (col : Fin m → V) (j : Fin m) :=
  Submodule.span ℝ (col '' {i | i < j ∧ active i = true})

noncomputable def selected (active : Fin m → Bool) (col : Fin m → V) (j : Fin m) : Bool := by
  classical
  exact decide (active j = true ∧ col j ∉ earlierSpan active col j)

/-- Every leading nonzero of a linear form vanishing on prior active columns
is selected by chronological greedy column elimination. -/
theorem leading_selected (active : Fin m → Bool) (col : Fin m → V)
    (L : V →ₗ[ℝ] ℝ) (j : Fin m) (hj : active j = true) (hn : L (col j) ≠ 0)
    (hz : ∀ i < j, active i = true → L (col i) = 0) : selected active col j = true := by
  classical
  have hker : earlierSpan active col j ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, ⟨hi, ha⟩, rfl⟩
    exact hz i hi ha
  exact decide_eq_true ⟨hj, fun h => hn (hker h)⟩

private def supported (col : Fin m → V) (r : Vec m) : Prop :=
  ∃ L : V →ₗ[ℝ] ℝ, ∀ i, r i = L (col i)

theorem first_on_selected (active : Fin m → Bool) (col : Fin m → V) (r : Vec m)
    (hr : ∃ L : V →ₗ[ℝ] ℝ, ∀ i, r i = L (col i)) :
    first r (selected active col) = first r active := by
  classical
  obtain ⟨L, hL⟩ := hr
  let s := Finset.univ.filter (fun i => active i = true ∧ r i ≠ 0)
  let t := Finset.univ.filter (fun i => selected active col i = true ∧ r i ≠ 0)
  change t.min = s.min
  have hs : ∀ i, i ∈ s ↔ active i = true ∧ r i ≠ 0 := by simp [s]
  have ht : ∀ i, i ∈ t ↔ selected active col i = true ∧ r i ≠ 0 := by simp [t]
  have sub : t ⊆ s := by
    intro i hi
    obtain ⟨ha, hn⟩ := (ht i).mp hi
    exact (hs i).mpr ⟨(of_decide_eq_true ha).1, hn⟩
  apply le_antisymm _ (Finset.min_mono sub)
  by_cases ne : s.Nonempty
  · obtain ⟨j, hj⟩ := Finset.min_of_nonempty ne
    obtain ⟨ha, hn⟩ := (hs j).mp (Finset.mem_of_min hj)
    have hz (i : Fin m) (hi : i < j) (hai : active i = true) : L (col i) = 0 := by
      by_contra hbad
      have hm := (hs i).mpr ⟨hai, by simpa [hL] using hbad⟩
      exact hi.not_ge (Finset.min_le_of_eq hm hj)
    rw [hj]
    exact Finset.min_le ((ht j).mpr ⟨leading_selected active col L j ha (by simpa [hL] using hn) hz, hn⟩)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private theorem sub_supported {col : Fin m → V} {q r : Vec m}
    (hq : supported col q) (hr : supported col r) (a : ℝ) :
    supported col (subRow q r a) := by
  obtain ⟨f,hf⟩ := hq
  obtain ⟨g,hg⟩ := hr
  exact ⟨f - a • g, fun i => by simp [subRow,hf,hg]⟩

private theorem normalized_supported {col : Fin m → V} {q : Vec m}
    (hq : supported col q) (j : Fin m) : supported col (normalized q j) := by
  obtain ⟨f,hf⟩ := hq
  exact ⟨(q j)⁻¹ • f, fun i => by simp [normalized, hf, div_eq_inv_mul]⟩

private theorem reduced_supported {col : Fin m → V} (l : List (Pivot m)) (q : Vec m)
    (hl : ∀ e ∈ l, supported col e.row) (hq : supported col q) :
    supported col (reduce q l).1 := by
  induction l generalizing q with
  | nil => exact hq
  | cons e l ih =>
    exact ih _ (fun z hz => hl z (by simp [hz]))
      (sub_supported hq (hl e (by simp)) _)

private theorem supported_step {col : Fin m → V} (active : Fin m → Bool) (w v q : Vec m)
    (s : State m) (hs : ∀ e ∈ s.pivots, supported col e.row) (hq : supported col q) :
    ∀ e ∈ (step (some v) active w q s).pivots, supported col e.row := by
  classical
  have hred := reduced_supported s.pivots q hs hq
  intro e he
  cases h : first (reduce q s.pivots).1 active with
  | none => exact hs e (by simpa [step,h] using he)
  | some j =>
    simp only [step,h,List.mem_append,List.mem_singleton] at he
    rcases he with hprev | rfl
    · exact hs e hprev
    · exact normalized_supported hred j

/-- All numeric replies of the scalar simulator can be replayed using only
greedy pivot names and their virtual masses. Query choices may inspect earlier
exact numbers. Matrix coordinates used only in the coupling are omitted. -/
theorem replay_selected (active : Fin m → Bool) (col : Fin m → V)
    (w v v' : Vec m) (policy : List ℝ → Vec m)
    (hrow : ∀ hist, ∃ L : V →ₗ[ℝ] ℝ, ∀ i, policy hist i = L (col i))
    (hvalues : ∀ j, selected active col j = true → v j = v' j) (t : ℕ) :
    let genuine := run (some v) active w policy t
    let pruned := run (some v') (selected active col) w policy t
    genuine.pivots = pruned.pivots ∧ genuine.replies = pruned.replies := by
  classical
  have hs (k : ℕ) : ∀ e ∈ (run (some v) active w policy k).pivots, supported col e.row := by
    induction k with
    | zero => simp [run,initial]
    | succ k ih => exact supported_step active w v _ _ ih (hrow _)
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    let s := run (some v) active w policy t
    let s' := run (some v') (selected active col) w policy t
    obtain ⟨hp,hr⟩ := ih
    change s.pivots = s'.pivots at hp
    change s.replies = s'.replies at hr
    let q := policy s.replies
    let r := (reduce q s.pivots).1
    have efirst : first r (selected active col) = first r active :=
      first_on_selected active col r (reduced_supported _ _ (hs t) (hrow _))
    change (step (some v) active w q s).pivots = (step _ _ _ (policy s'.replies) s').pivots ∧
      (step (some v) active w q s).replies = (step _ _ _ (policy s'.replies) s').replies
    rw [←hr]
    change (step (some v) active w q s).pivots = (step (some v') _ w q s').pivots ∧
      (step (some v) active w q s).replies = (step (some v') _ w q s').replies
    cases hj : first r active with
    | none => simp [step, ←hp, ←hr, efirst, hj, r] at *
    | some j =>
      have hpr : first r (selected active col) = some j := efirst.trans hj
      have hmem := Finset.mem_of_min hpr
      have hsel : selected active col j = true := (Finset.mem_filter.mp hmem).2.1
      simp only [step, ←hp, ←hr, show (reduce q s.pivots).1 = r from rfl, hj, hpr, hvalues j hsel,
        and_self]

end
end EvalPivotScan
