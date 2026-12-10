import SqrtORLower
import SqrtEvalPrecision
import EvalRepeatedScan

/-! Simultaneous high-confidence testing of the actual anchor-plus-prefix
support sizes. Clipping a long run can only decrease the high-prior error. -/
namespace SqrtEvalTests
open SqrtBand SqrtORLower SqrtProduct SqrtEvalGrid SqrtORScan
open TestingLower (Bits errorIndicator)
noncomputable section
open scoped Classical

def maskAt (m k : ℕ) (y : Bits) : Mask m := EvalRepeatedScan.truncate k (FirstActivePrecision.restrict y)

def size {m : ℕ} (a : Mask m) : ℝ := 1+(ConditionalMass.available a Finset.univ).card

def clipped (m c : ℕ) (r : ℝ×ℕ) : ℝ := if c<r.2 then 2*m+3 else r.1

private theorem size_at (m k : ℕ) (y : Bits) : size (maskAt m k y)=1+count (List.range m) k y := by
  rw [observed_card]; unfold size
  have hh : ConditionalMass.available (maskAt m k y) Finset.univ = prefixSupport y k := by
    ext j
    simp only [ConditionalMass.available,prefixSupport,Finset.mem_filter,Finset.mem_univ,true_and,
      maskAt,EvalRepeatedScan.truncate,FirstActivePrecision.restrict]
    by_cases h : j.val<k <;> simp [h]
  rw [hh]

private theorem shifted_sep (high : Bool) {ε k μ d z : ℝ} (hε : 0<ε) (hd : d≤k)
    (hμ : if high then k/2+4*ε*k ≤ μ else μ=k/2) (hk : 2≤k)
    (typ : ¬atypical high ε k μ d) (acc : |z-(1+d)| ≤ ε*(1+d)) : ¬fails high z (1+threshold ε k) := by
  have hz := abs_le.mp acc
  have herr := mul_le_mul_of_nonneg_left hd hε.le
  have he : 0 < ε/4 := by positivity
  have hnon := mul_le_mul_of_nonneg_left hk hε.le
  cases high with
  | false =>
    simp only [atypical,step,Bool.false_eq_true,↓reduceIte,not_le] at typ
    have ht : d-μ < ε*k/2 := (mul_lt_mul_iff_right₀ he).mp (by nlinarith only [typ])
    simpa [fails,threshold] using (show z ≤ 1+(k/2+2*ε*k) by simp at hμ; linarith)
  | true =>
    simp only [atypical,step,↓reduceIte,not_le] at typ
    have ht : μ-d < ε*k/2 := (mul_lt_mul_iff_right₀ he).mp (by nlinarith only [typ])
    simpa [fails,threshold] using (show 1+(k/2+2*ε*k) < z by simp at hμ; linarith)

private theorem point {m c k : ℕ} (r : ℝ×ℕ) (high : Bool) {ε μ d : ℝ} (hε : 0<ε) (he : ε≤1/32)
    (hk : k ≤ m) (hk2 : 2≤k) (hd : d≤k) (hμ : if high then k/2+4*ε*k ≤ μ else μ=k/2) :
    indicator (fails high (clipped m c r) (1+threshold ε k)) ≤
      errorIndicator ε (1+d) r.1 + indicator (atypical high ε k μ d) + indicator (high=false ∧ c<r.2) := by
  have er : errorIndicator ε (1+d) r.1 = indicator (¬|r.1-(1+d)| ≤ ε*(1+d)) := by
    unfold indicator errorIndicator; split_ifs <;> rfl
  rw [er]; apply indicator_union
  intro h; by_contra! na
  obtain ⟨accurate,typ,ov⟩ := na
  by_cases ho : c<r.2
  · have hh : high=true := by cases high <;> simp_all; omega
    subst high
    have hK : (k:ℝ) ≤ m := by exact_mod_cast hk
    have h' := mul_le_mul_of_nonneg_right he (show 0≤(k:ℝ) by positivity)
    simp [clipped,ho,fails,threshold] at h; linarith
  · simp only [clipped,ite_eq_right ho] at h
    exact shifted_sep high hε hd hμ (by exact_mod_cast hk2) typ accurate h

private theorem test_bound {m c k : ℕ} {S : Type} [Fintype S] (π : S→ℝ) (pos : ∀ s,0≤π s)
    (norm : ∑ s,π s=1) (run : S → Mask m → ℝ×ℕ) (high : Bool) {ε δ : ℝ} (hε : 0<ε) (he : ε≤1/32)
    (hk : k ≤ m) (hk2 : 2≤k) (hc : 0<c) (p : ℕ→ℝ) (hp : ∀ i, 0≤p i ∧ p i≤1)
    (hμ : if high then k/2+4*ε*k ≤ expected (List.range m) k p else expected (List.range m) k p=k/2)
    (large : Real.exp (-(k:ℝ)*(ε/4)^2) ≤ δ)
    (risk : ∀ x,(∑ s,π s*errorIndicator ε (size x) (run s x).1) ≤ 2*δ)
    (cost : ∀ x,(∑ s,π s*((run s x).2:ℝ)) ≤ c/16) :
    (∑ s,π s*avg p (List.range m) (fun _ => false) (fun y => indicator (fails high
        (clipped m c (run s (maskAt m k y))) (1+threshold ε k)))) ≤ 3*δ + (if high then 0 else 1/16) := by
  let μ := expected (List.range m) k p
  let Ψ (y : Bits) := indicator (atypical high ε k μ (count (List.range m) k y))
  have t1 : |step high ε| ≤ 1 := by cases high <;> simp [step,abs_of_nonneg (by positivity : 0≤ε/4)] <;> linarith
  have tail : avg p (List.range m) (fun _ => false) Ψ ≤ δ := by
    have ht := signed_tail p hp (List.range m) List.nodup_range k t1 (fun _ => false)
    rw [width,min_eq_right hk] at ht
    have hs : (step high ε)^2=(ε/4)^2 := by cases high <;> simp [step]
    simp only [Ψ,indicator,atypical,μ,mul_assoc]
    apply ht.trans; simpa only [hs,neg_mul] using large
  have upper (y : Bits) :
      (∑ s,π s*indicator (fails high (clipped m c (run s (maskAt m k y))) (1+threshold ε k))) ≤
        2*δ+(if high then 0 else 1/16)+Ψ y := by
    let d := count (List.range m) k y
    let x := maskAt m k y
    have hs : d ≤ k := by simpa [d,width,min_eq_right hk] using count_le (List.range m) k y
    have ea := risk x
    rw [show size x=1+d from size_at ..] at ea
    have ec := cost x
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left
      (point (c:=c) (run a x) high hε he hk hk2 hs hμ) (pos a))
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,norm,one_mul] at sum
    have ov : (∑ a,π a*indicator (high=false ∧ c<(run a x).2)) ≤ if high then 0 else 1/16 := by
      cases high with
      | true => simp [indicator]
      | false =>
        simp only [true_and,Bool.false_eq_true,↓reduceIte]
        have bs := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left
          (show indicator (c<(run a x).2) ≤ (run a x).2/(c:ℝ) by
            rw [le_div_iff₀ (by exact_mod_cast hc)]; by_cases h : c<(run a x).2
            · simp [indicator,h]; exact_mod_cast h.le
            · simp [indicator,h]) (pos a))
        simp only [←mul_div_assoc,←Finset.sum_div] at bs
        exact bs.trans ((div_le_iff₀ (by exact_mod_cast hc : (0:ℝ)<c)).mpr (by linarith))
    change (∑ s,π s*indicator (fails high (clipped m c (run s x)) (1+threshold ε k))) ≤ 2*δ+_+indicator (atypical high ε k μ d)
    linarith
  rw [←avg_sum]
  have hh := mono p hp (List.range m) (fun _ => false) _ _ upper
  have add (a : ℝ) : avg p (List.range m) (fun _ => false) (fun y => a+Ψ y) = a+avg p (List.range m) (fun _ => false) Ψ := by
    simpa [const] using linear p (List.range m) (fun _ => false) (fun _ => (1:ℝ)) Ψ a 1
  rw [add] at hh
  linarith

/-- The mask risks and widths refer only to completed numerical outputs. The
master's per-tape fixed-input simulation can be supplied separately. -/
theorem dyadic_info {m c B J u : ℕ} {S : Type} [Fintype S] (π : S→ℝ) (pos : ∀ s,0≤π s)
    (norm : ∑ s,π s=1) (run : S→Mask m→ℝ×ℕ) (tr : S→SqrtBand.Tree (ℕ→ℝ)) {ε δ : ℝ}
    (hε : 0<ε) (he : ε≤1/32) (hδ : 0<δ) (hd : δ≤1/16) (hc : 0<c) (hu : 2≤u)
    (fits : u*2^J ≤ m) (large : Real.exp (-(u:ℝ)*(ε/4)^2) ≤ δ)
    (risk : ∀ x,(∑ s,π s*errorIndicator ε (size x) (run s x).1) ≤ 2*δ)
    (cost : ∀ x,(∑ s,π s*((run s x).2:ℝ)) ≤ c/16)
    (paid : ∀ s,Within (tr s) B)
    (law : ∀ s p f,mean p f (tr s)=avg p (List.range m) (fun _ => false) (fun y =>
      f (fun k => clipped m c (run s (maskAt m k y))))) :
    J*Real.log (1/(3*δ)) ≤ 4096*ε^2*B := by
  classical
  obtain ⟨t,hb,ht⟩ := mixture π pos (fun _ => (0:ℝ)) tr B paid Finset.univ
  have joint (p : ℕ→ℝ) (f : (ℕ→ℝ)→ℝ) : mean p f t=∑ s,π s*avg p (List.range m) (fun _ => false)
        (fun y => f (fun k => clipped m c (run s (maskAt m k y)))) := by
    simpa only [norm,one_mul,law] using ht p f
  let test (j : Fin J) (out : ℕ→ℝ) := decide (out (cut u j.val) ≤ 1+threshold ε (cut u j.val))
  have room (j : Fin J) : cut u j.val ≤ m := (cut_le_next u j.isLt).trans fits
  have up (j : Fin J) : u ≤ cut u j.val := by
    have hn : 1 ≤ 2^j.val := Nat.one_le_pow _ _ (by decide)
    have h := Nat.mul_le_mul_left u hn
    simp [cut,left] at *; omega
  have big (j : Fin J) : Real.exp (-(cut u j.val:ℝ)*(ε/4)^2) ≤ δ := by
    have h : (u:ℝ) ≤ cut u j.val := by exact_mod_cast up j
    exact (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (ε/4))])).trans large
  have low (j : Fin J) : 3/4 ≤ mean (fun _ => 1/2) (fun a => if test j a then 1 else 0) t := by
    let k := cut u j.val
    let g (out : ℕ→ℝ) := out k ≤ 1+threshold ε k
    have hμ : expected (List.range m) k (fun _ => 1/2) = k/2 := by
      rw [expectation_prefix (room j)]; simp [k,nsmul_eq_mul,div_eq_mul_inv]
    have hh := test_bound π pos norm run false hε he (room j) (hu.trans (up j)) hc (fun _ => 1/2)
      (fun _ => by norm_num) hμ (big j) risk cost
    have heq : (fun out : ℕ→ℝ => indicator (fails false (out k) (1+threshold ε k))) = fun out => indicator (¬g out) := by
      funext a; simp [fails,g]
    have ff := joint (fun _ => 1/2) (fun out : ℕ→ℝ => indicator (fails false (out k) (1+threshold ε k)))
    change _ ≤ 3*δ+(1:ℝ)/16 at hh
    rw [←ff,heq] at hh
    have hcompl := complement t (fun _ => 1/2) g
    have e : (fun out => if test j out then (1:ℝ) else 0) = fun out => indicator (g out) := by
      funext a; simp [test,indicator,g,k]
    rw [e]; linarith
  have high (j : Fin J) : mean (alt (which u J) ε j) (fun a => if test j a then 1 else 0) t ≤ 3*δ := by
    let p := alt (which u J) ε j
    have hp (i : ℕ) : 0 ≤ p i ∧ p i ≤ 1 := by unfold p alt; split <;> constructor <;> linarith
    have hh := test_bound π pos norm run true hε he (room j) (hu.trans (up j)) hc p hp
      (alt_mean u j hε.le (room j)) (big j) risk cost
    have e : (fun out => if test j out then (1:ℝ) else 0) = fun out => indicator (fails true (out (cut u j.val)) (1+threshold ε (cut u j.val))) := by
      funext a; simp [test,indicator,fails]
    rw [e,joint]; simpa [p] using hh
  exact joint_bound t (which u J) test hε.le he (by positivity : 0<3*δ) (by linarith) hb low high

end
end SqrtEvalTests
