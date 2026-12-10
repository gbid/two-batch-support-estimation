import ExactInput
import EvalSlotOracle
import ORClockGrid

/-! Finite hard distributions on the public labels. A label with several
rings receives mass from its first ring. The geometric masses and the
normalizing label define a genuine probability distribution. -/
namespace ExactHardInputs

open ExactInput ConditionalMass EvalSlotOracle MassSimulation Finset
noncomputable section
open scoped Classical

variable {g n : ℕ}

private theorem geometric_anchor {R : ℕ} (hr : 4*g+1 < R) (x : Fin g → Bool) (w : PivotReplay.Vec g)
    (hw : w∈GeometricWeights.box (geom (R:ℝ)⁻¹)) : 0 < anchor x w := by
  have p : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have r : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have h : 4*(g:ℝ)*(R:ℝ)⁻¹ ≤ 1 := by rw [←div_eq_mul_inv,div_le_one p]; exact_mod_cast (by omega : 4*g ≤ R)
  have z := zero_returns_failure (inv_pos.mpr p) ((inv_le_one₀ p).mpr r) h x w hw ⟨true,∅⟩
  have b := nonnegative_mass (inv_pos.mpr p).le ((inv_le_one₀ p).mpr r) h x w hw ⟨true,∅⟩
  simp [mass,markedSum,trueCanonicalName] at z b
  exact lt_of_le_of_ne b (Ne.symm z)

def geometric {R : ℕ} (hr : 4*g+1 < R) (label : Label g n) (x : Fin g → Bool)
    (w : PivotReplay.Vec g) (hw : w∈GeometricWeights.box (geom (R:ℝ)⁻¹)) : Distribution n where
  active := present label x
  weight := weights label x w
  positive i hi := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hi
    have r : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
    have h : 0 < geom (R:ℝ)⁻¹ a := by unfold geom; positivity
    simpa [weights,ha] using h.trans_le (hw.1 a)
  normalized := by
    have h := geometric_anchor hr (firstOnly label x) w hw
    rw [←anchor_projection label x w] at h
    unfold anchor at h; linarith

@[simp] theorem geometric_size {R : ℕ} (hr : 4*g+1 < R) (label : Label g n) (x : Fin g → Bool)
    (w : PivotReplay.Vec g) (hw : w∈GeometricWeights.box (geom (R:ℝ)⁻¹)) :
    size (geometric hr label x w hw) = 1+(univ.filter (fun i => present label x i)).card := by
  simp [size,geometric,anchor_projection,geometric_anchor hr _ _ hw,available,Nat.add_comm]
  congr 1

abbrev Grid (g D R P : ℕ) := ↥(FiniteGrid.box P P (RationalMass.lengths (m:=g) D R))

abbrev Family (g D R P : ℕ) := (Fin g → Bool) × Grid g D R P

def distribution {D R P : ℕ} (hD : 0<D) (hR : 4*g+1<R) (hP : 0<P) (label : Label g n)
    (i : Family g D R P) : Distribution n :=
  geometric hR label i.1 (RationalMass.weight D (RationalMass.gridDen g D R P) i.2.val)
    (RationalMass.weights_in_box hD (by omega) hP _ i.2.property)

/-- Right-pad a shorter clock experiment with silent stages. The public
ordering agrees on the entire prefix and the finite hard family is shared
by all cutoffs. -/
def embed (n m s : ℕ) (x : Fin n → Fin m → Bool) (j : Fin (s*n)) : Bool :=
  if h : j.divNat.val < m then x j.modNat ⟨_,h⟩ else false

theorem present_embed {s m : ℕ} (hm : m ≤ s) (x : Fin n → Fin m → Bool) (i : Fin n) :
    present (fun j : Fin (s*n) => j.modNat) (embed n m s x) i = ORClockPrior.active (x i) := by
  apply Bool.eq_iff_iff.mpr
  rw [present_iff]
  simp only [ORClockPrior.active,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl⟩ eq
    unfold embed at hj
    split at hj <;> simp_all
  · intro hn
    obtain ⟨k,hk⟩ : ∃ k, x i k = true := by
      by_contra! h
      exact hn (funext fun k => Bool.eq_false_of_not_eq_true (h k))
    let ks : Fin s := k.castLE hm
    let j := finProdFinEquiv (ks,i)
    have pair : (j.divNat,j.modNat) = (ks,i) := finProdFinEquiv.symm_apply_apply (ks,i)
    have he := congrArg Prod.fst pair
    have hi := congrArg Prod.snd pair
    change j.divNat = ks at he
    change j.modNat = i at hi
    refine ⟨j,?_,hi⟩
    simp [embed,he,ks,hi,k.isLt,hk]

theorem embed_size {s m D R P : ℕ} (hD : 0<D) (hR : 4*(s*n)+1<R) (hP : 0<P)
    (hm : m ≤ s) (x : Fin n → Fin m → Bool) (u : Grid (s*n) D R P) :
    (size (distribution hD hR hP (fun j : Fin (s*n) => j.modNat) (embed n m s x,u)) : ℝ) =
    1+ORClockPrior.count n x := by
  simp only [distribution,geometric_size,Nat.cast_add,Nat.cast_one,present_embed hm]
  rw [Finset.card_filter]
  simp [ORClockPrior.count]

end
end ExactHardInputs
