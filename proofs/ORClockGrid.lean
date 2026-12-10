import ORClockPolicy
import ORClockPrior

namespace ORClockPolicy
open ORDiscovery ORDiscovery.Slots Finset
variable {n : ℕ}

def scheduled : (N : ℕ) → (Fin N → Tick n) → List (Tick n)
  | 0, _ => []
  | N+1, tick => tick 0 :: scheduled N (fun i => tick i.succ)

def fill (qs : List (Pool n)) : (N : ℕ) → (tick : Fin N → Tick n) →
    (Fin N → Bool) ≃ (design qs (scheduled N tick)).Bits
  | 0, _ => { toFun := fun _ => PUnit.unit, invFun := fun _ i => i.elim0,
               left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => rfl }
  | N+1, tick =>
    let e := fill qs N (fun i => tick i.succ)
    { toFun := fun x => (x 0,e (fun i => x i.succ))
      invFun := fun x => Fin.cons x.1 (e.symm x.2)
      left_inv := fun x => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp [e]
      right_inv := fun ⟨b,x⟩ => by simp; rfl }

theorem fill_prob (qs : List (Pool n)) (N : ℕ) (tick : Fin N → Tick n)
    (q : ℕ → ℝ) (x : Fin N → Bool) :
    prob _ (rates _ (times qs (scheduled N tick)) q) (fill qs N tick x) =
      ∏ j, coin (q (tick j).1) (x j) := by
  induction N with
  | zero => simp [scheduled,prob]
  | succ N ih =>
    rw [Fin.prod_univ_succ]
    change coin (q (tick 0).1) (x 0) * _ = _
    rw [ih (fun i => tick i.succ) (fun i => x i.succ)]

theorem fill_support (qs : List (Pool n)) (N : ℕ) (tick : Fin N → Tick n)
    (x : Fin N → Bool) (a : Fin n) :
    a ∈ support qs (scheduled N tick) (fill qs N tick x) ↔
      ∃ j, (tick j).2 = a ∧ x j = true := by
  induction N with
  | zero => simp [scheduled,support]
  | succ N ih =>
    change a ∈ (if x 0 then {(tick 0).2} else ∅) ∪
      support qs (scheduled N (fun i => tick i.succ)) (fill qs N (fun i => tick i.succ) (fun i => x i.succ)) ↔ _
    rw [mem_union,ih,Fin.exists_fin_succ]
    cases h : x 0 <;> simp [h,eq_comm (a:=(tick 0).2) (b:=a)]

theorem scheduled_chronological (qs : List (Pool n)) (N : ℕ) (tick : Fin N → Tick n)
    (start : ℕ) (hs : ∀ i, start ≤ (tick i).1) (hm : Monotone (fun i => (tick i).1)) :
    chronological _ start (times qs (scheduled N tick)) := by
  induction N generalizing start with
  | zero => trivial
  | succ N ih =>
    refine ⟨hs 0, ih _ _ (fun i => hm (Fin.zero_le _)) (fun a b hab => hm ?_)⟩
    exact Fin.succ_le_succ_iff.mpr hab

def gridTick (n m : ℕ) (j : Fin (m*n)) : Tick n := (j.divNat.val, j.modNat)
@[reducible] def grid (n m : ℕ) := scheduled (m*n) (gridTick n m)

theorem grid_chronological (qs : List (Pool n)) (m : ℕ) :
    chronological _ 0 (times qs (grid n m)) :=
  scheduled_chronological qs _ _ _ (fun _ => Nat.zero_le _)
    (fun _ _ h => Nat.div_le_div_right (show _ ≤ _ from h))

/-- The order on the clock scans every label once in each stage. The matrix
stores the same bits by label and then by stage. -/
def matrixFlat (n m : ℕ) : (Fin n → Fin m → Bool) ≃ (Fin (m*n) → Bool) where
  toFun x j := x j.modNat j.divNat
  invFun y i k := y (finProdFinEquiv (k,i))
  left_inv x := by
    funext i k
    have H := finProdFinEquiv.symm_apply_apply (k,i)
    exact congrArg (fun z : Fin m × Fin n => x z.2 z.1) H
  right_inv y := by
    funext j
    exact congrArg y (finProdFinEquiv.apply_symm_apply j)

def matrixSlots (qs : List (Pool n)) (m : ℕ) :
    (Fin n → Fin m → Bool) ≃ (design qs (grid n m)).Bits :=
  (matrixFlat n m).trans (fill qs (m*n) (gridTick n m))

theorem matrix_prob (qs : List (Pool n)) (m : ℕ) (q : ℕ → ℝ)
    (x : Fin n → Fin m → Bool) :
    prob _ (rates _ (times qs (grid n m)) q) (matrixSlots qs m x) =
      ORClockPrior.density n (fun k : Fin m => q k) x := by
  change prob _ (rates _ (times qs (scheduled (m*n) (gridTick n m))) q)
    (fill qs (m*n) (gridTick n m) (matrixFlat n m x)) = _
  rw [fill_prob]
  let f (z : Fin m × Fin n) := coin (q z.1) (x z.2 z.1)
  change (∏ j, f (finProdFinEquiv.symm j)) = _
  rw [finProdFinEquiv.symm.prod_comp,Fintype.prod_prod_type,Finset.prod_comm]
  rfl

theorem matrix_support (qs : List (Pool n)) (m : ℕ) (x : Fin n → Fin m → Bool) :
    support qs (grid n m) (matrixSlots qs m x) =
      univ.filter (fun i => ORClockPrior.active (x i)) := by
  ext i
  rw [mem_filter]
  simp only [mem_univ,true_and]
  change i ∈ support qs (scheduled (m*n) (gridTick n m)) (fill qs (m*n) (gridTick n m) (matrixFlat n m x)) ↔ _
  rw [fill_support]
  change (∃ j : Fin (m*n), j.modNat = i ∧ x j.modNat j.divNat = true) ↔ _
  simp only [ORClockPrior.active,decide_eq_true_eq]
  constructor
  · rintro ⟨j,rfl,hj⟩ h
    simp [h] at hj
  · intro hn
    obtain ⟨k,hk⟩ : ∃ k, x i k = true := by
      by_contra! h
      exact hn (funext fun k => Bool.eq_false_of_not_eq_true (h k))
    let j := finProdFinEquiv (k,i)
    have pair : (j.divNat,j.modNat) = (k,i) := finProdFinEquiv.symm_apply_apply (k,i)
    have hi : j.modNat = i := congrArg Prod.snd pair
    have he : j.divNat = k := congrArg Prod.fst pair
    exact ⟨j,hi,by rw [hi,he]; exact hk⟩

theorem matrix_count (qs : List (Pool n)) (m : ℕ) (x : Fin n → Fin m → Bool) :
    ((support qs (grid n m) (matrixSlots qs m x)).card : ℝ) = ORClockPrior.count n x := by
  rw [matrix_support,Finset.card_filter]
  simp [ORClockPrior.count]

/-- The honest slot experiment has exactly the product distribution used by
the sparse binomial concentration theorem, for every payoff or decision. -/
theorem grid_prior (qs : List (Pool n)) (m : ℕ) (q : ℕ → ℝ)
    (f : (design qs (grid n m)).Bits → ℝ) :
    total _ (fun y => prob _ (rates _ (times qs (grid n m)) q) y * f y) =
      ∑ x, ORClockPrior.density n (fun k : Fin m => q k) x * f (matrixSlots qs m x) := by
  rw [total_sum,← (matrixSlots qs m).sum_comp]
  simp_rw [matrix_prob]

end ORClockPolicy
