import SqrtPrecision
import NumericPrecision
import TwoBatchPolicy

/-! Expected precision cost for a randomized two-batch policy on arbitrary OR
pools. Each batch incurs its full submitted width. -/
namespace SqrtORPolicy
open TwoBatchPolicy TestingLower
noncomputable section

abbrev Pool (m : ℕ) := Finset (Fin m)

/-- The fixed-input OR reply, independent of the query's position. -/
def reply {m : ℕ} (support : Pool m) (_ : ℕ) (s : Pool m) : Bool :=
  decide (s ∩ support).Nonempty

def supportOf (m : ℕ) (x : Bits) : Pool m :=
  ConditionalMass.available (FirstActivePrecision.restrict x) Finset.univ

private def indices {m : ℕ} (s : Pool m) : List ℕ := s.toList.map Fin.val

private theorem index_bound {m : ℕ} (s : Pool m) : ∀ i ∈ indices s, i < m := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact j.isLt

private theorem or_reply {m : ℕ} (s : Pool m) (x : Bits) (i : ℕ) :
    directOR x (indices s) = reply (supportOf m x) i s := by
  apply Bool.eq_iff_iff.mpr
  simp [directOR,indices,reply,Finset.Nonempty,supportOf,ConditionalMass.available,FirstActivePrecision.restrict]
  constructor
  · rintro ⟨j,hj,hx⟩
    exact ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hx⟩⟩
  · rintro ⟨j,hj,hx⟩
    exact ⟨j,hj,(Finset.mem_filter.mp hx).2⟩

private def batch {m : ℕ} : List (Pool m) → (List Bool → Estimator m) → Estimator m
  | [],next => next []
  | s::ss,next => .pool (indices s) (index_bound s) (fun b => batch ss (fun rest => next (b::rest)))

private theorem eval_batch {m : ℕ} (ss : List (Pool m)) (next : List Bool → Estimator m)
    (x : Bits) (f : ℝ → ℕ → ℝ) (k : ℕ) :
    estimatorExpect (batch ss next) x f k =
      estimatorExpect (next (ss.map (reply (supportOf m x) 0))) x f (k+ss.length) := by
  induction ss generalizing next k with
  | nil => simp [batch]
  | cons s ss ih => simp [batch,estimatorExpect,or_reply s x 0,ih,Nat.add_comm,Nat.add_left_comm]

theorem answers_eq {m : ℕ} (s : Pool m) (qs : List (Pool m)) :
    answers (reply s) qs = qs.map (reply s 0) := by
  have aux (l : List (Pool m)) (j : ℕ) : (l.zipIdx j).map (fun qi => reply s qi.2 qi.1) = l.map (reply s 0) := by
    induction l generalizing j with
    | nil => simp
    | cons x xs ih => simp only [List.zipIdx_cons,List.map_cons,ih]; rfl
  exact aux qs 0

private def compile {m : ℕ} (p : Policy (Pool m) Bool ℝ) : Estimator m :=
  batch p.first (fun h => batch (p.second h) (fun k => .halt (p.estimate h k)))

private theorem eval_compile {m : ℕ} (p : Policy (Pool m) Bool ℝ) (x : Bits) (f : ℝ→ℕ→ℝ) (k : ℕ) :
    estimatorExpect (compile p) x f k =
      f (output p (reply (supportOf m x)) (reply (supportOf m x))) (k+cost p (reply (supportOf m x))) := by
  simp [compile,eval_batch,estimatorExpect,output,cost,answers_eq,Nat.add_assoc]

/-- For every finite law of deterministic policies and every uniformly
accurate decoder, some actual support incurs the saturated precision cost. -/
theorem expected_precision {m : ℕ} {Seed : Type} [Fintype Seed] (π : Seed → ℝ)
    (pos : ∀ s, 0 ≤ π s) (norm : ∑ s, π s = 1) (p : Seed → Policy (Pool m) Bool ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/32) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16)
    (accurate : ∀ support : Pool m, (∑ s, π s * errorIndicator ε support.card
      (output (p s) (reply support) (reply support))) ≤ δ) :
    ∃ support : Pool m, min (m:ℝ) (Real.log (1/δ)/ε^2) ≤ 5000* ∑ s, π s*cost (p s) (reply support) := by
  classical
  obtain ⟨a,ha⟩ := NumericPrecision.realize π pos (fun s => compile (p s)) Finset.univ
  have he (x : Bits) (f : ℝ→ℕ→ℝ) : estimatorExpect a x f 0 = ∑ s, π s*
      f (output (p s) (reply (supportOf m x)) (reply (supportOf m x))) (cost (p s) (reply (supportOf m x))) := by
    simpa only [eval_compile,norm,one_mul,Nat.zero_add] using ha x f 0
  have acc (x : Bits) : estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m 0 x) z) 0 ≤ δ := by
    rw [he]
    have eq : ConditionalMass.available (FirstActivePrecision.restrict x) Finset.univ = supportOf m x := rfl
    simpa only [shiftedCount,zero_add,FirstActivePrecision.count_eq,eq] using accurate (supportOf m x)
  obtain ⟨x,hx⟩ := SqrtPrecision.saturated a hε hε1 hδ hδ1 acc
  exact ⟨supportOf m x,by simpa only [he] using hx⟩

end
end SqrtORPolicy
