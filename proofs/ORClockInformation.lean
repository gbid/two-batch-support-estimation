import ORClockGrid
import ORAnchorBudget

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots TwoBatchPolicy Finset
variable {n : ℕ} {Z : Type*}

private theorem patch_trace (s : Slots ι) [DecidableEq ι] (r : Finset ι) (x y : s.Bits) :
    trace s r (patch s (trace s r x) y) = trace s r x := by
  induction s generalizing r with
  | nil => rfl
  | step m t ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    cases h : active r m with
    | false => simp [trace,h,patch,inactive_next r m h,ih]
    | true => simp [trace,h,patch,ih]

def observed (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (x : (design p.first l).Bits) : Z :=
  output p (reply (support p.first l x)) (reply (support p.first l x))

def event (test : Z → Bool) (z : Z) : ℝ := if test z then 1 else 0

def secondCols (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) :=
  columns p.first (p.second (firstWord p.first l h)) l

def secondScan (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) := freeSlots _ h (secondCols p l h)

def secondStages (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) : (secondScan p l h).Stages :=
  freeStages _ h (secondCols p l h) (times p.first l)

noncomputable def conditionalRisk (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) (q : ℕ → ℝ) (test : Z → Bool) :=
  total _ (fun y => residual _ (rates _ (times p.first l) q) h y * event test (observed p l y))

def decision (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) (test : Z → Bool)
    (miss : Finset (Fin (p.second (firstWord p.first l h)).length)) : Bool :=
  test (decode p l h (forced _ h (secondCols p l h) ∪ (univ \ miss)))

theorem conditionalRisk_eq (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (x : (design p.first l).Bits) (q : ℕ → ℝ) (test : Z → Bool) :
    let h := trace _ univ x
    let s := secondScan p l h
    conditionalRisk p l h q test =
      total s (fun y => if decision p l h test (unanswered s univ y) then
        prob s (rates s (secondStages p l h) q) y else 0) := by
  dsimp only
  let h := trace _ univ x
  let cs := secondCols p l h
  have fix (y : (design p.first l).Bits) :
      observed p l (patch _ h y) = decode p l h (secondHits _ cs (patch _ h y)) := by
    have H := policy_output p l (patch _ h y)
    dsimp only at H
    rw [show trace _ univ (patch _ h y) = h from patch_trace _ _ x y] at H
    exact H.symm
  unfold conditionalRisk
  rw [patch_expect]
  change total _ (fun y => prob _ _ y * event test (observed p l (patch _ h y))) = _
  simp_rw [fix,replay]
  have tr := free_total _ h cs (times p.first l) q
    (fun z => event test (decode p l h (forced _ h cs ∪ hitPools _ z)))
  rw [tr]
  apply congrArg (total _)
  funext y
  simp [decision,secondScan,secondStages,unanswered_eq,event,h,cs,mul_ite]

theorem conditionalRisk_not (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) (q : ℕ → ℝ) (test : Z → Bool) :
    conditionalRisk p l h q (fun z => !(test z)) + conditionalRisk p l h q test = 1 := by
  unfold conditionalRisk
  rw [← total_add]
  have point (y : (design p.first l).Bits) :
      residual _ (rates _ (times p.first l) q) h y * event (fun z => !(test z)) (observed p l y) +
      residual _ (rates _ (times p.first l) q) h y * event test (observed p l y) =
      residual _ (rates _ (times p.first l) q) h y := by
    cases h : test (observed p l y) <;> simp [event,h]
  simp_rw [point]
  exact residual_total _ _ _

noncomputable def information (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) (q q' : ℕ → ℝ) :=
  scanKL (secondScan p l h) univ (rates _ (secondStages p l h) q) (rates _ (secondStages p l h) q')

theorem information_of_risk (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (x : (design p.first l).Bits) (q q' : ℕ → ℝ) (test : Z → Bool) {c : ℝ}
    (hc : 0 < c) (hu : c ≤ 1) :
    let h := trace _ univ x
    let ks := secondStages p l h
    interior _ (rates _ ks q) → interior _ (rates _ ks q') →
    conditionalRisk p l h q (fun z => !(test z)) ≤ c → conditionalRisk p l h q' test ≤ c →
      (1-c) * Real.log (1/c) - Real.log 2 ≤ information p l h q q' := by
  dsimp only
  intro hi lo err1 err2
  have pass : 1-c ≤ conditionalRisk p l (trace _ univ x) q test := by
    linarith [conditionalRisk_not p l (trace _ univ x) q test]
  rw [conditionalRisk_eq] at pass err2
  exact testing_scanKL _ _ _ _ _ hi lo hc hu pass err2

/-- All information costs at this anchor are charged to the submitted
second width on exactly this history. -/
theorem sum_information (p : Policy (Pool n) Bool Z) (l : List (Tick n))
    (h : (design p.first l).History) (J : Finset ℕ) (b : ℕ → ℝ) (honest : ℕ → ℕ → ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hm : θ ≤ 1/2) (chron : chronological _ 0 (times p.first l))
    (hb : ∀ k, 0 < b k ∧ b k ≤ 1/2) (hh : ∀ j k, 0 < honest j k ∧ honest j k < 1)
    (same : ∀ j k, k ≤ j → honest j k = b k) :
    ∑ j ∈ J, information p l h (honest j) (tilted (honest j) j θ) ≤
      4*θ^2*(p.second (firstWord p.first l h)).length := by
  have z := sum_scanKL_le (secondScan p l h) (secondStages p l h) univ J b honest hθ hm
    (free_chronological _ h _ _ 0 chron) hb hh same
  simpa only [information,Finset.card_univ,Fintype.card_fin] using z

end ORClockPolicy
