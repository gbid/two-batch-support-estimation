import SqrtORPolicy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Reduction from arbitrary private randomness to a finite law of policies.
There are finitely many inputs, hence finitely many possible tables of
correctness flags and bounded costs. The table keeps their joint dependence
across all inputs and each representative is a genuine two-batch policy. -/
namespace ORFinitePolicy

open Finset MeasureTheory TwoBatchPolicy SqrtORPolicy
noncomputable section
open scoped Classical

variable {Ω T : Type*} [MeasurableSpace Ω] [Fintype T]

theorem profile_expect (μ : Measure Ω) [IsProbabilityMeasure μ] (tag : Ω → T)
    (meas : ∀ t, MeasurableSet {ω | tag ω = t}) (v : T → ℝ) :
    (∫ ω,v (tag ω) ∂μ) = ∑ t, μ.real {ω | tag ω = t} * v t := by
  let f (t : T) := ({ω | tag ω = t} : Set Ω).indicator (fun _ => v t)
  have he (ω : Ω) : v (tag ω) = ∑ t, f t ω := by
    simp [f,Set.indicator_apply,Finset.sum_ite_eq]
  calc
    _ = ∫ ω,∑ t,f t ω ∂μ := integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∑ t,∫ ω,f t ω ∂μ := integral_finsetSum _ (fun t _ => (integrable_const (v t)).indicator (meas t))
    _ = _ := by simp only [f,integral_indicator_const _ (meas _),smul_eq_mul]

abbrev ORPolicy (n : ℕ) := Policy (Pool n) Bool ℝ

def censusCap {n : ℕ} (p : ORPolicy n) : ORPolicy n :=
  cap p (singletons n) (countHits id)

private theorem census_exact {n : ℕ} (s : Pool n) :
    countHits id (answers (reply s) (singletons n)) = s.card := by
  apply singleton_count
  intro j i
  simp [reply,Finset.nonempty_iff_ne_empty,Finset.ext_iff]

private theorem cap_formula {n : ℕ} (p : ORPolicy n) (s : Pool n) :
    cost (censusCap p) (reply s) =
      if n < p.first.length then n else min (cost p (reply s)) (p.first.length+n) := by
  simp only [censusCap,cap,cost,singletons_length]
  split_ifs <;> simp_all <;> omega

private theorem cap_wrong {n : ℕ} (p : ORPolicy n) (s : Pool n) {ε : ℝ} (he : 0 ≤ ε) :
    (ε*s.card < |output (censusCap p) (reply s) (reply s)-s.card|) ↔
      p.first.length ≤ n ∧ cost p (reply s) ≤ p.first.length+n ∧
        ε*s.card < |output p (reply s) (reply s)-s.card| := by
  have he' : 0 ≤ ε*(s.card:ℝ) := mul_nonneg he (Nat.cast_nonneg _)
  simp only [censusCap,cap,output,cost,singletons_length]
  split_ifs <;> simp_all [census_exact,not_lt.mpr he',not_le.mpr]

structure Record (n : ℕ) where
  bad : Bool
  queries : Fin (2*n+1)
deriving DecidableEq, Fintype

def record {n : ℕ} (ε : ℝ) (p : ORPolicy n) (s : Pool n) : Record n where
  bad := decide (ε*s.card < |output (censusCap p) (reply s) (reply s)-s.card|)
  queries := ⟨cost (censusCap p) (reply s), by
    have h := cap_widths p (singletons n) (countHits id)
    simp only [singletons_length] at h
    change (censusCap p).first.length + ((censusCap p).second _).length < _
    have a : (censusCap p).first.length ≤ n := h.1
    have b := h.2 (answers (reply s) (censusCap p).first)
    change ((censusCap p).second _).length ≤ n at b
    omega⟩

private theorem record_error {n : ℕ} (ε : ℝ) (p : ORPolicy n) (s : Pool n) :
    (if (record ε p s).bad then (1:ℝ) else 0) = TestingLower.errorIndicator ε s.card
      (output (censusCap p) (reply s) (reply s)) := by
  simp [record,TestingLower.errorIndicator,←not_le]

private theorem cap_meas {n : ℕ} (p : Ω → ORPolicy n) (s : Pool n)
    (first : Measurable (fun ω => (p ω).first.length))
    (costs : Measurable (fun ω => cost (p ω) (reply s))) :
    Measurable (fun ω => cost (censusCap (p ω)) (reply s)) := by
  simp_rw [cap_formula]
  apply Measurable.ite (measurableSet_lt measurable_const first) measurable_const
  exact costs.min (first.add measurable_const)

private theorem fiber_meas {n : ℕ} (p : Ω → ORPolicy n) (s : Pool n) {ε : ℝ} (he : 0 ≤ ε)
    (first : Measurable (fun ω => (p ω).first.length))
    (costs : Measurable (fun ω => cost (p ω) (reply s)))
    (bad : MeasurableSet {ω | ε*s.card < |output (p ω) (reply s) (reply s)-s.card|})
    (v : Record n) : MeasurableSet {ω | record ε (p ω) s = v} := by
  let b := {ω | ε*s.card < |output (censusCap (p ω)) (reply s) (reply s)-s.card|}
  have hb : MeasurableSet b := by
    simp only [b,cap_wrong _ _ he]
    exact (measurableSet_le first measurable_const).inter
      ((measurableSet_le costs (first.add measurable_const)).inter bad)
  have hc : MeasurableSet {ω | cost (censusCap (p ω)) (reply s) = v.queries.val} :=
    measurableSet_eq_fun (cap_meas p s first costs) measurable_const
  cases v with
  | mk flag num =>
    cases flag
    · convert hb.compl.inter hc using 1
      ext ω
      simp [record,b,Record.mk.injEq,Fin.ext_iff]
    · convert hb.inter hc using 1
      ext ω
      simp [record,b,Record.mk.injEq,Fin.ext_iff]

/-- Every measurable randomized OR policy admits a finite law of genuine
policies with no greater error or expected cost on any input. The original
widths and the private seed space can both be unbounded. -/
theorem finite_law {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ORPolicy n) {ε : ℝ} (he : 0 ≤ ε)
    (first : Measurable (fun ω => (p ω).first.length))
    (costs : ∀ s, Measurable (fun ω => cost (p ω) (reply s)))
    (ci : ∀ s, Integrable (fun ω => (cost (p ω) (reply s):ℝ)) μ)
    (bad : ∀ s : Pool n, MeasurableSet {ω | ε*s.card < |output (p ω) (reply s) (reply s)-s.card|}) :
    ∃ (T : Type) (_ : Fintype T) (π : T → ℝ) (P : T → ORPolicy n),
      (∀ t, 0 ≤ π t) ∧ (∑ t,π t = 1) ∧ ∀ s : Pool n,
      (∑ t,π t*TestingLower.errorIndicator ε s.card (output (P t) (reply s) (reply s))) ≤
        μ.real {ω | ε*s.card < |output (p ω) (reply s) (reply s)-s.card|} ∧
      (∑ t,π t*(cost (P t) (reply s):ℝ)) ≤ ∫ ω,(cost (p ω) (reply s):ℝ) ∂μ := by
  classical
  let raw (ω : Ω) : Pool n → Record n := record ε (p ω)
  let T := Set.range raw
  let tag (ω : Ω) : T := ⟨raw ω,ω,rfl⟩
  let rep (t : T) : Ω := t.property.choose
  let π (t : T) := μ.real {ω | tag ω = t}
  let P (t : T) := censusCap (p (rep t))
  have same (t : T) : raw (rep t) = t.val := t.property.choose_spec
  have meas (t : T) : MeasurableSet {ω | tag ω = t} := by
    have eq : {ω | tag ω = t} = ⋂ s : Pool n,{ω | record ε (p ω) s = t.val s} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Subtype.ext_iff]
      exact funext_iff
    rw [eq]
    exact MeasurableSet.iInter (fun s => fiber_meas p s he first (costs s) (bad s) _)
  have norm := profile_expect μ tag meas (fun _ => 1)
  refine ⟨T,inferInstance,π,P,fun _ => measureReal_nonneg,by simpa [π] using norm.symm,?_⟩
  intro s
  have matchTag (t : T) : record ε (p (rep t)) s = t.val s := congrFun (same t) s
  constructor
  · let f (t : T) := if (t.val s).bad then (1:ℝ) else 0
    have val (t : T) : TestingLower.errorIndicator ε s.card (output (P t) (reply s) (reply s)) = f t := by
      rw [←record_error]; simp only [matchTag,f]
    simp_rw [val]
    rw [←profile_expect μ tag meas f]
    let B := {ω | ε*s.card < |output (p ω) (reply s) (reply s)-s.card|}
    have bound (ω : Ω) : f (tag ω) ≤ B.indicator (fun _ => (1:ℝ)) ω := by
      simp only [f,tag,raw,record,B,Set.indicator_apply,Set.mem_ofPred_eq,decide_eq_true_eq,cap_wrong _ _ he]
      split_ifs <;> norm_num <;> tauto
    have fi : Integrable (fun ω => f (tag ω)) μ := by
      have fv (ω : Ω) : f (tag ω) = ∑ t, ({w | tag w = t} : Set Ω).indicator (fun _ => f t) ω := by
        simp [Set.indicator_apply,Finset.sum_ite_eq]
      simp_rw [fv]
      exact integrable_finsetSum _ (fun t _ => (integrable_const _).indicator (meas t))
    refine (integral_mono fi ((integrable_const _).indicator (bad s)) bound).trans_eq ?_
    simp [integral_indicator_const _ (bad s)]
  · let f (t : T) : ℝ := ((t.val s).queries.val : ℝ)
    have val (t : T) : (cost (P t) (reply s):ℝ) = f t := by
      exact congrArg (fun v : Record n => (v.queries.val:ℝ)) (matchTag t)
    simp_rw [val]
    rw [←profile_expect μ tag meas f]
    have cast : Measurable (fun k : ℕ => (k:ℝ)) := measurable_of_countable _
    have hi := (cast.comp (cap_meas p s first (costs s))).aestronglyMeasurable (μ:=μ)
    have hle (ω : Ω) : (cost (censusCap (p ω)) (reply s):ℝ) ≤ cost (p ω) (reply s) := by
      exact_mod_cast cap_cost_le (p ω) (singletons n) (countHits id) (reply s)
    have fi := (ci s).mono' hi (Filter.Eventually.of_forall (fun ω => by simpa using hle ω))
    exact integral_mono fi (ci s) hle

end
end ORFinitePolicy
