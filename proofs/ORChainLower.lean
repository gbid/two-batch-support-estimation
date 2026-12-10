import TwoBatchPolicy
import ChainCapacity
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A lower bound for arbitrary randomized two-batch OR protocols on a nested
chain of supports. The second width may depend on the entire first transcript.
No independence between the queries of either batch is used. -/
namespace ORChainLower

open TwoBatchPolicy
open scoped ENNReal BigOperators
open MeasureTheory

variable {α : Type*} [DecidableEq α]

def orBit (s q : Finset α) : Bool := decide ((s ∩ q).Nonempty)

def table (s : Finset α) (_ : ℕ) (q : Finset α) := orBit s q

private def test (chain : ℕ → Finset α) (mono : Monotone chain) (q : Finset α) :
    ChainCapacity.Test where
  run i := orBit (chain i) q
  upward h i := by
    simp only [orBit, decide_eq_true_eq] at i ⊢
    obtain ⟨x,hx⟩ := i
    exact ⟨x,Finset.mem_inter.mpr ⟨mono h (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩⟩

private theorem answers_eq (chain : ℕ → Finset α) (mono : Monotone chain)
    (qs : List (Finset α)) (i : ℕ) :
    ChainCapacity.answers (qs.map (test chain mono)) i = answers (table (chain i)) qs := by
  suffices ∀ j, (qs.map (orBit (chain i))) =
      (qs.zipIdx j).map (fun qi => table (chain i) qi.2 qi.1) by
    simpa [ChainCapacity.answers,test,List.map_map,Function.comp_def,answers] using this 0
  intro j
  induction qs generalizing j with
  | nil => rfl
  | cons q qs ih => simp [List.zipIdx_cons,table] at *; exact ih (j+1)

/-- A fixed cap is used only to count the correctly decoded cheap paths.
Over-budget branches of the real protocol are charged separately. -/
private def tree (chain : ℕ → Finset α) (mon : Monotone chain)
    (p : Policy (Finset α) Bool ℕ) (t : ℕ) : ChainCapacity.Protocol [t,t] :=
  .ask ((p.first.take t).map (test chain mon)) (by simp) fun h =>
    .ask (((p.second h).take t).map (test chain mon)) (by simp) fun k =>
      .done (p.estimate h k)

private theorem tree_agrees (chain : ℕ → Finset α) (mon : Monotone chain)
    (p : Policy (Finset α) Bool ℕ) (t i : ℕ)
    (h : cost p (table (chain i)) ≤ t) :
    ChainCapacity.run (tree chain mon p t) i = output p (table (chain i)) (table (chain i)) := by
  simp only [cost] at h
  have h₁ : p.first.length ≤ t := by omega
  have h₂ : (p.second (answers (table (chain i)) p.first)).length ≤ t := by omega
  simp only [tree,ChainCapacity.run,List.take_of_length_le h₁,answers_eq,
    List.take_of_length_le h₂,output]

theorem cheap_correct_count (chain : ℕ → Finset α) (mon : Monotone chain)
    (p : Policy (Finset α) Bool ℕ) (t k : ℕ) :
    ((Finset.range k).filter (fun i => cost p (table (chain i)) ≤ t ∧
       output p (table (chain i)) (table (chain i)) = i)).card ≤ (t+1)^2 := by
  classical
  obtain ⟨l,hlen,hcover⟩ := ChainCapacity.output_cover (tree chain mon p t)
  have incl : ((Finset.range k).filter (fun i => cost p (table (chain i)) ≤ t ∧
      output p (table (chain i)) (table (chain i)) = i)) ⊆ l.toFinset := by
    intro i hi
    obtain ⟨_,hc,he⟩ := Finset.mem_filter.mp hi
    simpa [tree_agrees chain mon p t i hc,he] using hcover i
  exact (Finset.card_le_card incl).trans (l.toFinset_card_le.trans (by
    simpa [ChainCapacity.capacity,pow_two] using hlen))

def score (p : Policy (Finset α) Bool ℕ) (s : Finset α) (i : ℕ) : ℝ :=
  if output p (table s) (table s) = i then 1 else 0

/-- Each correct expensive path pays at least t+1 queries. This avoids
paying the cutoff probability on both sides of a high-confidence comparison. -/
theorem sum_score_le (chain : ℕ → Finset α) (mon : Monotone chain)
    (p : Policy (Finset α) Bool ℕ) (t k : ℕ) :
    ∑ i ∈ Finset.range k, (score p (chain i) i -
      (cost p (table (chain i)) : ℝ) / (t+1)) ≤ ((t+1)^2 : ℕ) := by
  classical
  let G (i : ℕ) := cost p (table (chain i)) ≤ t ∧ output p (table (chain i)) (table (chain i)) = i
  have ht : (0:ℝ) < t+1 := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.range k, (if G i then (1:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      unfold G score
      split_ifs with h h' h'
      · have : (0:ℝ) ≤ (cost p (table (chain i)) : ℝ)/(t+1) := by positivity
        linarith
      · have hb : t+1 ≤ cost p (table (chain i)) := by omega
        have hb' : (t:ℝ)+1 ≤ (cost p (table (chain i)) : ℝ) := by exact_mod_cast hb
        linarith [(le_div_iff₀ ht).mpr (show 1*((t:ℝ)+1) ≤ _ by simpa using hb')]
      all_goals have : (0:ℝ) ≤ (cost p (table (chain i)) : ℝ)/(t+1) := by positivity
      all_goals linarith
    _ = (((Finset.range k).filter G).card : ℝ) := Finset.sum_boole _ _
    _ ≤ _ := by exact_mod_cast cheap_correct_count chain mon p t k

/-- A hard *expected* budget for unrestricted, potentially nonatomic private
randomness. Only the cost and success observables on each tested input need
to be integrable. The count of distinct cheap outputs holds per private seed. -/
theorem randomized_chain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (chain : ℕ → Finset α) (mon : Monotone chain)
    (p : Ω → Policy (Finset α) Bool ℕ) (t k : ℕ) {δ Q : ℝ}
    (gain : ℕ → Ω → ℝ) (le_score : ∀ i < k, ∀ ω, gain i ω ≤ score (p ω) (chain i) i)
    (hi : ∀ i < k, Integrable (gain i) μ)
    (ci : ∀ i < k, Integrable (fun ω => (cost (p ω) (table (chain i)) : ℝ)) μ)
    (success : ∀ i < k, 1-δ ≤ ∫ ω, gain i ω ∂μ)
    (budget : ∀ i < k, (∫ ω, (cost (p ω) (table (chain i)) : ℝ) ∂μ) ≤ Q) :
    (k:ℝ)*(1-δ-Q/(t+1)) ≤ ((t+1)^2 : ℕ) := by
  let f (i : ℕ) (ω : Ω) : ℝ := gain i ω -
    (cost (p ω) (table (chain i)) : ℝ)/(t+1)
  have integ (i) (hi' : i ∈ Finset.range k) : Integrable (f i) μ :=
    (hi i (Finset.mem_range.mp hi')).sub ((ci i (Finset.mem_range.mp hi')).div_const _)
  calc
    _ = ∑ _i ∈ Finset.range k, (1-δ-Q/(t+1)) := by simp; ring
    _ ≤ ∑ i ∈ Finset.range k, ∫ ω, f i ω ∂μ := by
      apply Finset.sum_le_sum
      intro i hi'
      have h := Finset.mem_range.mp hi'
      rw [show (∫ ω, f i ω ∂μ) = (∫ ω, gain i ω ∂μ) -
        (∫ ω, (cost (p ω) (table (chain i)) : ℝ) ∂μ)/(t+1) by
          unfold f; rw [integral_sub (hi i h) ((ci i h).div_const _),integral_div]]
      exact sub_le_sub (success i h) (div_le_div_of_nonneg_right (budget i h) (by positivity))
    _ = ∫ ω, ∑ i ∈ Finset.range k, f i ω ∂μ := (integral_finsetSum _ integ).symm
    _ ≤ ∫ _ω, (((t+1)^2 : ℕ) : ℝ) ∂μ :=
      integral_mono (integrable_finsetSum _ integ) (integrable_const _) (fun ω =>
        (Finset.sum_le_sum (fun i ih => sub_le_sub_right (le_score i (Finset.mem_range.mp ih) ω) _)).trans
          (sum_score_le chain mon (p ω) t k))
    _ = _ := by simp

def prefixSet (n i : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => j.val < 2^i

theorem prefix_mono (n : ℕ) : Monotone (prefixSet n) := by
  intro i j h x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)⟩

theorem prefix_card {n i : ℕ} (h : 2^i < n) : (prefixSet n i).card = 2^i := by
  have he : prefixSet n i = Finset.Iio (⟨2^i,h⟩ : Fin n) := by
    ext x; simp [prefixSet,Fin.lt_def]
  rw [he,Fin.card_Iio]

private def close (ε z : ℝ) (i : ℕ) := |z-(2:ℝ)^i| ≤ ε*2^i

private theorem close_unique (ε z : ℝ) (small : ε ≤ 1/4) {i j : ℕ}
    (hi : close ε z i) (hj : close ε z j) : i=j := by
  suffices strict : ∀ a b : ℕ, a < b → close ε z a → ¬close ε z b by
    rcases lt_trichotomy i j with h|h|h
    · exact (strict i j h hi hj).elim
    · exact h
    · exact (strict j i h hj hi).elim
  intro a b hab ha hb
  have hd : (2:ℝ)^a * 2 ≤ 2^b := by
    rw [←pow_succ]; exact pow_le_pow_right₀ (by norm_num) hab
  have lo := (abs_le.mp hb).1
  have upp := (abs_le.mp ha).2
  have h₁ := mul_le_mul_of_nonneg_right small (show 0≤(2:ℝ)^a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right small (show 0≤(2:ℝ)^b by positivity)
  linarith [show 0<(2:ℝ)^a by positivity]

private noncomputable def decode (ε z : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, close ε z i then h.choose else 0

noncomputable def accurateScore {n : ℕ} (ε : ℝ) (p : Policy (Finset (Fin n)) Bool ℝ)
    (s : Finset (Fin n)) : ℝ :=
  if |output p (table s) (table s) - s.card| ≤ ε*s.card then 1 else 0

/-- If a two-batch OR estimator is accurate on each input with probability at
least 3/4, its worst-input expected query count Q satisfies
k ≤ 2(4Q+2)² whenever 2^k ≤ n. The random seed can have any probability law. -/
theorem expected_OR_dimension {n k : ℕ} (fits : 2^k ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (policy : Ω → Policy (Finset (Fin n)) Bool ℝ)
    {ε Q : ℝ} (small : ε ≤ 1/4) (qnonneg : 0 ≤ Q)
    (hi : ∀ s, Integrable (fun ω => accurateScore ε (policy ω) s) μ)
    (ci : ∀ s, Integrable (fun ω => (cost (policy ω) (table s) : ℝ)) μ)
    (succ : ∀ s, (3:ℝ)/4 ≤ ∫ ω, accurateScore ε (policy ω) s ∂μ)
    (budget : ∀ s, (∫ ω, (cost (policy ω) (table s) : ℝ) ∂μ) ≤ Q) :
    (k:ℝ) ≤ 2*(4*Q+2)^2 := by
  classical
  let d (ω : Ω) : Policy (Finset (Fin n)) Bool ℕ :=
    { first := (policy ω).first, second := (policy ω).second,
      estimate := fun a b => decode ε ((policy ω).estimate a b) }
  let t : ℕ := ⌈4*Q⌉₊
  let gain i ω := accurateScore ε (policy ω) (prefixSet n i)
  have leScore : ∀ i < k, ∀ ω, gain i ω ≤ score (d ω) (prefixSet n i) i := by
    intro i hik ω
    have hc := prefix_card ((Nat.pow_lt_pow_right (by decide : 1 < 2) hik).trans_le fits)
    unfold gain accurateScore
    split_ifs with h
    · rw [hc,Nat.cast_pow,Nat.cast_ofNat] at h
      have ex : ∃ j, close ε (output (policy ω) (table (prefixSet n i)) (table (prefixSet n i))) j :=
        ⟨i,h⟩
      have eq := close_unique _ _ small ex.choose_spec (show close ε _ i from h)
      have hd : output (d ω) (table (prefixSet n i)) (table (prefixSet n i)) = i := by
        change decode ε (output (policy ω) _ _) = i
        simpa [decode,ex] using eq
      simp [score,hd]
    · unfold score; split <;> norm_num
  have h := randomized_chain μ (prefixSet n) (prefix_mono n) d t k (δ:=1/4) (Q:=Q) gain leScore
    (fun i _ => hi _) (fun i _ => ci (prefixSet n i))
    (fun i _ => by dsimp only [gain]; linarith [succ (prefixSet n i)]) (fun i _ => budget (prefixSet n i))
  have ceilLo : 4*Q ≤ (t:ℝ) := Nat.le_ceil _
  have ceilHi : (t:ℝ) < 4*Q+1 := Nat.ceil_lt_add_one (by positivity)
  have frac : Q/((t:ℝ)+1) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  push_cast at h
  have square : ((t:ℝ)+1)^2 ≤ (4*Q+2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left frac (show 0≤(k:ℝ) by positivity)]

end ORChainLower
