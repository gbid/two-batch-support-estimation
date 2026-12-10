import EvalSlotOracle
import EvalWitnessScan

/-! A true ring at a duplicated clock label need only contribute its first
slot. The greedy scanner can implement this convention from past discoveries. -/

namespace EvalRepeatedScan

open EvalSlotOracle EvalWitnessScan EvalPivotScan

variable {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable section
open scoped Classical

def poolSlots (label : Label m n) (pools : Finset (Pool n)) : Finset (Pool m) :=
  pools.image (fun q => Finset.univ.filter (fun i => label i ∈ q))

private theorem same_pools (label : Label m n) (pools : Finset (Pool n))
    {i j : Fin m} (he : label i = label j) {s : Pool m} (hs : s ∈ poolSlots label pools) :
    i ∈ s ↔ j ∈ s := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
  simp [he]

def witnessedEarlier (label : Label m n) (active : Bits m) (pools : Finset (Pool m)) (j : Fin m) :=
  ∃ i < j, i ∈ witnesses active pools ∧ label i = label j

/-- Only recorded witnesses at this label need an explicit duplicate test.
If a previous nonwitness at the same label was hidden, its column is already
spanned and all queries containing this label already have a witness. -/
def inspect (label : Label m n) (col : Fin n → V) (x : Bits m) (pools : Finset (Pool n))
    (j : Fin m) :=
  let s := poolSlots label pools
  let a := firstOnly label x
  ¬witnessedEarlier label a s j ∧ eligible (col ∘ label) a s j

private theorem earlier_first_not_witness {label : Label m n} {col : Fin n → V}
    {x : Bits m} {pools : Finset (Pool n)} {i j : Fin m}
    (hi : firstOnly label x i = true) (hij : i < j) (he : label i = label j)
    (hw : i ∉ witnesses (firstOnly label x) (poolSlots label pools)) :
    ¬eligible (col ∘ label) (firstOnly label x) (poolSlots label pools) j := by
  rintro (need | outside)
  · obtain ⟨s,hs,hj,hprev⟩ := need
    exact hprev i ((same_pools label pools he hs).mpr hj) hij hi
  · apply outside
    have := (Submodule.subset_span (R:=ℝ) ⟨i,⟨hij,hi,hw⟩,rfl⟩ :
      (col ∘ label) i ∈ ordinaryBefore (col ∘ label) (firstOnly label x)
        (witnesses (firstOnly label x) (poolSlots label pools)) j)
    simpa [ordinaryBefore,Function.comp_def,he] using this

/-- Reading independent raw bits at the implemented eligibility test selects
exactly the chronological pivots of the deduplicated numerical distribution. -/
theorem hit_iff_selected (label : Label m n) (col : Fin n → V)
    (x : Bits m) (pools : Finset (Pool n)) (j : Fin m) :
    (x j = true ∧ inspect label col x pools j) ↔
      selected (firstOnly label x)
        (augmented (col ∘ label) (witnesses (firstOnly label x) (poolSlots label pools))) j = true := by
  rw [selected_iff_probe_hit]
  constructor
  · rintro ⟨hx,hn,he⟩
    refine ⟨?_,he⟩
    by_contra hdup
    obtain ⟨i,hi,ha,hname⟩ := earlier_first_of_repeat label x j hx hdup
    by_cases hw : i ∈ witnesses (firstOnly label x) (poolSlots label pools)
    · exact hn ⟨i,hi,hw,hname⟩
    · exact earlier_first_not_witness ha hi hname hw he
  · rintro ⟨ha,he⟩
    obtain ⟨hx,hprev⟩ := (firstOnly_iff label x j).mp ha
    refine ⟨hx,?_,he⟩
    rintro ⟨i,hi,hw,hname⟩
    have hav : firstOnly label x i = true := (Finset.mem_filter.mp hw).2.1
    exact hprev i hi hname ((firstOnly_iff label x i).mp hav).1

theorem hit_bound [FiniteDimensional ℝ V] (label : Label m n) (col : Fin n → V)
    (x : Bits m) (pools : Finset (Pool n)) :
    (Finset.univ.filter (fun j => x j = true ∧ inspect label col x pools j)).card ≤
      pools.card + Module.finrank ℝ V := by
  simp_rw [hit_iff_selected]
  exact (selected_card _ _ _).trans (Nat.add_le_add_right
    ((witnesses_card _ _).trans Finset.card_image_le) _)

def recorded (label : Label m n) (col : Fin n → V) (x : Bits m) (pools : Finset (Pool n)) :=
  prune (col ∘ label) (firstOnly label x) (poolSlots label pools)

private theorem selected_dedup (label : Label m n) (col : Fin n → V)
    (x : Bits m) (pools : Finset (Pool n)) :
    firstOnly label (recorded label col x pools) = recorded label col x pools := by
  let r := recorded label col x pools
  have sub (i : Fin m) (hi : r i = true) : firstOnly label x i = true := prune_sub _ _ _ i hi
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [firstOnly_iff]
  refine ⟨And.left,fun hi => ⟨hi,?_⟩⟩
  intro k hk he hrec
  exact ((firstOnly_iff label x i).mp (sub i hi)).2 k hk he ((firstOnly_iff _ _ _).mp (sub k hrec)).1

theorem inspect_recorded (label : Label m n) (col : Fin n → V) (x : Bits m)
    (pools : Finset (Pool n)) (j : Fin m) :
    inspect label col (recorded label col x pools) pools j ↔ inspect label col x pools j := by
  simp only [inspect,selected_dedup]
  simp only [recorded,witnessedEarlier,eligible_prune,witnesses_prune]

theorem inspect_past (label : Label m n) (col : Fin n → V) (pools : Finset (Pool n))
    {x y : Bits m} {j : Fin m} (h : ∀ i < j, x i = y i) :
    inspect label col x pools j ↔ inspect label col y pools j := by
  have prior (i : Fin m) (hi : i < j) : firstOnly label x i = firstOnly label y i := by
    apply Bool.eq_iff_iff.mpr
    simp only [firstOnly_iff,h i hi]
    constructor <;> rintro ⟨hy,hprev⟩ <;> refine ⟨hy,?_⟩
    · intro k hk he
      simpa only [←h k (hk.trans hi)] using hprev k hk he
    · intro k hk he
      simpa only [h k (hk.trans hi)] using hprev k hk he
  have memW (i : Fin m) (hi : i < j) :
      i ∈ witnesses (firstOnly label x) (poolSlots label pools) ↔
      i ∈ witnesses (firstOnly label y) (poolSlots label pools) := by
    simp only [witnesses,Finset.mem_filter,Finset.mem_univ,true_and,prior i hi]
    unfold needsName
    constructor <;> rintro ⟨hv,q,hq,hm,hprev⟩ <;> refine ⟨hv,q,hq,hm,?_⟩
    · intro k hk hki
      simpa only [←prior k (hki.trans hi)] using hprev k hk hki
    · intro k hk hki
      simpa only [prior k (hki.trans hi)] using hprev k hk hki
  simp only [inspect,witnessedEarlier,eligible_past _ _ prior]
  exact and_congr (not_congr (exists_congr (fun i => and_congr_right (fun hi =>
    and_congr (memW i hi) Iff.rfl)))) Iff.rfl

/-- Concrete one-pass adaptive scanner. Only when the already recorded
history identifies a new eligible slot does it evaluate the current raw bit. -/
def scan (label : Label m n) (col : Fin n → V) (pools : Finset (Pool n)) (x : Bits m) :
    ℕ → Bits m
  | 0 => fun _ => false
  | k+1 =>
    let h := scan label col pools x k
    if hk : k < m then
      let j : Fin m := ⟨k,hk⟩
      if inspect label col h pools j then Function.update h j (x j) else h
    else h

theorem scan_prefix (label : Label m n) (col : Fin n → V) (pools : Finset (Pool n)) (x : Bits m)
    (k : ℕ) (j : Fin m) :
    scan label col pools x k j = (if j.val < k then recorded label col x pools j else false) := by
  induction k generalizing j with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    by_cases hk : k < m
    · simp only [dite_eq_left hk]
      let i : Fin m := ⟨k,hk⟩
      have agree (u : Fin m) (hu : u < i) : scan label col pools x k u = recorded label col x pools u := by
        simpa [show u.val < k from hu] using ih u
      have hp := (inspect_past label col pools agree).trans (inspect_recorded label col x pools i)
      by_cases ji : j = i
      · subst j
        simp only [show i.val < k+1 by exact Nat.lt_succ_self k, ↓reduceIte]
        by_cases hit : inspect label col (scan label col pools x k) pools i
        · rw [ite_eq_left hit,Function.update_self]
          apply Bool.eq_iff_iff.mpr
          exact (and_iff_left (hp.mp hit)).symm.trans (hit_iff_selected label col x pools i)
        · rw [ite_eq_right hit,ih]
          simp only [show ¬i.val < k from Nat.lt_irrefl _,↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp [recorded,prune,←hit_iff_selected,show ¬inspect label col x pools i from mt hp.mpr hit]
      · have hv : j.val ≠ k := fun he => ji (Fin.ext he)
        have ltiff : j.val < k ↔ j.val < k+1 := by omega
        split
        · rw [Function.update_of_ne ji,ih]
          by_cases hj : j.val < k
          · rw [ite_eq_left hj,ite_eq_left (ltiff.mp hj)]
          · rw [ite_eq_right hj,ite_eq_right (mt ltiff.mpr hj)]
        · rw [ih]
          by_cases hj : j.val < k
          · rw [ite_eq_left hj,ite_eq_left (ltiff.mp hj)]
          · rw [ite_eq_right hj,ite_eq_right (mt ltiff.mpr hj)]
    · rw [dite_eq_right hk,ih]
      simp [show j.val < k by omega,show j.val < k+1 by omega]

theorem scan_exact (label : Label m n) (col : Fin n → V) (pools : Finset (Pool n)) (x : Bits m) :
    scan label col pools x m = recorded label col x pools := by
  funext j
  simpa [j.isLt] using scan_prefix label col pools x m j

def truncate (k : ℕ) (x : Bits m) : Bits m := fun i => if i.val < k then x i else false

theorem recorded_truncate (label : Label m n) (col : Fin n → V) (pools : Finset (Pool n))
    (x : Bits m) (k : ℕ) :
    recorded label col (truncate k x) pools = scan label col pools x k := by
  funext j
  rw [scan_prefix]
  apply Bool.eq_iff_iff.mpr
  by_cases hj : j.val < k
  · rw [ite_eq_left hj]
    change selected _ _ _ = true ↔ selected _ _ _ = true
    rw [←hit_iff_selected,←hit_iff_selected]
    have h := inspect_past label col pools (x:=truncate k x) (y:=x) (j:=j) (fun i hi =>
      by simp [truncate,show i.val < k from lt_trans (show i.val < j.val from hi) hj])
    simp [truncate,hj,h]
  · rw [ite_eq_right hj]
    change selected _ _ _ = true ↔ false = true
    rw [←hit_iff_selected]
    simp [truncate,hj]

end
end EvalRepeatedScan
