import SqrtProduct

/-! Simultaneous disjoint-band lower bound on the actual expected number
of queries of randomized two-batch OR policies. -/
namespace SqrtORLower
open SqrtBand SqrtORPolicy SqrtORScan SqrtProduct TwoBatchPolicy
open TestingLower (Bits errorIndicator)
noncomputable section
open scoped Classical

private theorem observed_card (m k : ℕ) (x : Bits) :
    count (List.range m) k x = ((prefixSupport (m:=m) x k).card : ℝ) := by
  let y : Bits := fun i => decide (i<k) && x i
  have h (l : List ℕ) : count l k x = (TestingLower.countBits true l y : ℝ) := by
    induction l with
    | nil => simp [count,TestingLower.countBits]
    | cons i l ih =>
      cases hx : x i <;> by_cases hi : i<k <;> simp_all [count,TestingLower.countBits,y]
  rw [h,FirstActivePrecision.count_eq]
  congr 2
  ext i
  change i ∈ Finset.univ.filter (fun j : Fin m => y j.val=true) ↔ i ∈ Finset.univ.filter _
  simp [y,Finset.mem_filter,and_comm]

private theorem width (m k : ℕ) : (List.range m).countP (fun i => i<k) = min m k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : m<k <;> simp [h] <;> omega

private theorem count_le (l : List ℕ) (k : ℕ) (x : Bits) : count l k x ≤ (l.countP (fun i => i<k): ℝ) := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    cases h : x i <;> by_cases hi : i<k <;> simp [count,h,hi] at * <;> linarith

private theorem expectation_prefix {m k : ℕ} (hk : k ≤ m) (p : ℕ → ℝ) :
    expected (List.range m) k p = ∑ i ∈ Finset.range k, p i := by
  have sum (n : ℕ) : expected (List.range n) k p = ∑ i ∈ Finset.range n, if i<k then p i else 0 := by
    induction n with
    | zero => simp [expected]
    | succ n ih => simpa [expected,List.range_succ,Finset.sum_range_succ] using congrArg (· + (if n<k then p n else 0)) ih
  rw [sum,←Finset.sum_filter]
  congr 1; ext i; simp; omega

private theorem avg_sum {A : Type} [Fintype A] (p : ℕ → ℝ) (l : List ℕ) (x : Bits)
    (π : A → ℝ) (f : A → Bits → ℝ) : avg p l x (fun y => ∑ s, π s*f s y) = ∑ s, π s*avg p l x (f s) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [avg,ih,TestingLower.mix,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; ring

private theorem mixture {A α : Type} [DecidableEq A] (π : A→ℝ) (pos : ∀ a,0≤π a)
    (base : α) (tr : A → SqrtBand.Tree α) (B : ℕ) (pay : ∀ a, Within (tr a) B) (S : Finset A) :
    ∃ t : SqrtBand.Tree α, Within t B ∧ ∀ p f,
      (∑ a∈S,π a)*mean p f t = ∑ a∈S,π a*mean p f (tr a) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.leaf base,trivial,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨prev,paid,hprev⟩ := ih
    let v := ∑ b∈S,π b
    let total := π a+v
    have hv : 0≤v := Finset.sum_nonneg (fun b _ => pos b)
    have ht : 0≤total := add_nonneg (pos _) hv
    cases eq_or_lt_of_le ht with
    | inl h =>
      have hz : π a=0 := by unfold total at h; linarith [pos a]
      exact ⟨prev,paid,fun p f => by rw [Finset.sum_insert ha,Finset.sum_insert ha,hz,zero_mul,zero_add,zero_add,hprev]⟩
    | inr h =>
      have hw : 0≤π a/total := div_nonneg (pos _) h.le
      have hw1 : π a/total≤1 := (div_le_one h).mpr (by unfold total; linarith)
      refine ⟨.coin (π a/total) hw hw1 prev (tr a),⟨paid,pay _⟩,?_⟩
      intro p f
      rw [Finset.sum_insert ha,Finset.sum_insert ha,mean]
      have hp := hprev p f
      change v*mean p f prev=_ at hp
      have he : total*(π a/total)=π a := by field_simp
      change total*((1-π a/total)*mean p f prev + (π a/total)*mean p f (tr a))=_
      calc
        _ = (total-total*(π a/total))*mean p f prev + (total*(π a/total))*mean p f (tr a) := by ring
        _ = _ := by rw [he,show total-π a=v by unfold total; ring,hp,add_comm]

/-- Skip an oversized batch and report the upper sentinel. The sentinel
can only reduce the probability of reporting the low hypothesis. -/
private def clip {m : ℕ} (b : ℕ) (p : Policy (Pool m) Bool ℝ) : Policy (Pool m) Bool ℝ where
  first := if b < p.first.length then [] else p.first
  second h := if b < p.first.length ∨ b < (p.second h).length then [] else p.second h
  estimate h v := if b < p.first.length ∨ b < (p.second h).length then m+1 else p.estimate h v

private theorem clip_small {m : ℕ} (b : ℕ) (p : Policy (Pool m) Bool ℝ) :
    (clip b p).first.length ≤ b ∧ ∀ h, ((clip b p).second h).length ≤ b := by
  simp only [clip]; constructor
  · split <;> simp_all
  · intro h; split <;> simp_all

private def overflow {m : ℕ} (b : ℕ) (p : Policy (Pool m) Bool ℝ) (s : Pool m) : Prop :=
  b < p.first.length ∨ b < (p.second (answers (reply s) p.first)).length

private theorem clip_output {m : ℕ} (b : ℕ) (p : Policy (Pool m) Bool ℝ) (s : Pool m) :
    output (clip b p) (reply s) (reply s) = if overflow b p s then (m:ℝ)+1 else output p (reply s) (reply s) := by
  classical
  by_cases h : b < p.first.length
  · simp [clip,output,overflow,h]
  · by_cases h' : b < (p.second (answers (reply s) p.first)).length <;> simp [clip,output,overflow,h,h']

private theorem overflow_cost {m b : ℕ} (p : Policy (Pool m) Bool ℝ) (s : Pool m) (hb : 0<b) :
    (if overflow b p s then (1:ℝ) else 0) ≤ cost p (reply s)/(b:ℝ) := by
  classical
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  by_cases h : overflow b p s
  · simp only [ite_eq_left h,one_mul]; exact_mod_cast (show b ≤ cost p (reply s) by unfold cost; unfold overflow at h; omega)
  · simp [h]

private def indicator (P : Prop) : ℝ := if P then 1 else 0
private def fails (high : Bool) (z θ : ℝ) : Prop := if high then z ≤ θ else θ < z
private def step (high : Bool) (ε : ℝ) : ℝ := if high then -(ε/4) else ε/4
private def threshold (ε k : ℝ) : ℝ := k/2+2*ε*k
private def atypical (high : Bool) (ε k μ d : ℝ) : Prop :=
  2*k*(step high ε)^2 ≤ step high ε*(d-μ)

private theorem separated (high : Bool) {ε k μ d z : ℝ} (hε : 0<ε) (hd : d≤k)
    (hμ : if high then k/2+4*ε*k ≤ μ else μ=k/2) (hk : 0≤k)
    (typ : ¬atypical high ε k μ d) (acc : |z-d| ≤ ε*d) : ¬fails high z (threshold ε k) := by
  have hz := abs_le.mp acc
  have herr := mul_le_mul_of_nonneg_left hd hε.le
  have he : 0 < ε/4 := by positivity
  have hnon := mul_nonneg hε.le hk
  cases high with
  | false =>
    simp only [atypical,step,Bool.false_eq_true,↓reduceIte,not_le] at typ
    have ht : d-μ < ε*k/2 := (mul_lt_mul_iff_right₀ he).mp (by nlinarith only [typ])
    simpa [fails,threshold] using (show z ≤ k/2+2*ε*k by simp at hμ; linarith)
  | true =>
    simp only [atypical,step,↓reduceIte,not_le] at typ
    have ht : μ-d < ε*k/2 := (mul_lt_mul_iff_right₀ he).mp (by nlinarith only [typ])
    simpa [fails,threshold] using (show k/2+2*ε*k < z by simp at hμ; linarith)

private theorem indicator_union {P E D O : Prop} (h : P → E ∨ D ∨ O) :
    indicator P ≤ indicator E+indicator D+indicator O := by
  by_cases hp : P
  · rcases h hp with he|hd|ho <;> simp_all [indicator] <;> split_ifs <;> norm_num
  · simp [indicator,hp]; split_ifs <;> norm_num

private theorem point_risk {m b k : ℕ} (p : Policy (Pool m) Bool ℝ) (s : Pool m)
    (high : Bool) {ε μ : ℝ} (hε : 0<ε) (he : ε≤1/32) (hk : k ≤ m) (hs : s.card ≤ k)
    (hμ : if high then k/2+4*ε*k ≤ μ else μ=k/2) :
    indicator (fails high (output (clip b p) (reply s) (reply s)) (threshold ε k)) ≤
      errorIndicator ε s.card (output p (reply s) (reply s)) + indicator (atypical high ε k μ s.card) +
      indicator (high=false ∧ overflow b p s) := by
  have er (z : ℝ) : errorIndicator ε s.card z = indicator (¬|z-(s.card:ℝ)| ≤ ε*s.card) := by
    unfold indicator errorIndicator; split_ifs <;> rfl
  rw [er]
  apply indicator_union
  intro h; by_contra! na
  obtain ⟨accurate,typ,ov⟩ := na
  rcases eq_or_ne high true with rfl|low
  · by_cases ho : overflow b p s
    · have hK : (k:ℝ) ≤ m := by exact_mod_cast hk
      have he' := mul_le_mul_of_nonneg_right he (show 0≤(k:ℝ) by positivity)
      simp [clip_output,ho,fails,threshold] at h; linarith
    · rw [clip_output,ite_eq_right ho] at h
      exact separated true hε (by exact_mod_cast hs) hμ (by positivity) typ accurate h
  · have hh : high=false := by cases high <;> simp_all
    have ho := ov hh
    rw [clip_output,ite_eq_right ho] at h
    exact separated high hε (by exact_mod_cast hs) hμ (by positivity) typ accurate h

private theorem risk_bound {m b k : ℕ} {A : Type} [Fintype A] (π : A→ℝ) (pos : ∀ a,0≤π a)
    (norm : ∑ a,π a=1) (P : A→Policy (Pool m) Bool ℝ) (high : Bool) {ε δ : ℝ} (hε : 0<ε) (he : ε≤1/32)
    (_hδ : 0<δ) (hk : k ≤ m) (hb : 0<b) (p : ℕ → ℝ) (hp : ∀ i, 0≤p i ∧ p i≤1)
    (hμ : if high then k/2+4*ε*k ≤ expected (List.range m) k p else expected (List.range m) k p=k/2)
    (large : Real.exp (-(k:ℝ)*(ε/4)^2) ≤ δ)
    (accurate : ∀ s : Pool m, ∑ a, π a*errorIndicator ε s.card (output (P a) (reply s) (reply s)) ≤ δ)
    (cheap : ∀ s : Pool m, ∑ a, π a*cost (P a) (reply s) ≤ b/16) :
    (∑ a,π a*mean p (fun out => indicator (fails high (out k) (threshold ε k))) (master (clip b (P a)))) ≤
      2*δ + (if high then 0 else 1/16) := by
  let μ := expected (List.range m) k p
  let Ψ (y : Bits) := indicator (atypical high ε k μ (count (List.range m) k y))
  have t1 : |step high ε| ≤ 1 := by cases high <;> simp [step,abs_of_nonneg (by positivity : 0 ≤ ε/4)] <;> linarith
  have tail : avg p (List.range m) (fun _ => false) Ψ ≤ δ := by
    have ht := signed_tail p hp (List.range m) List.nodup_range k t1 (fun _ => false)
    rw [width,min_eq_right hk] at ht
    have hs : (step high ε)^2=(ε/4)^2 := by cases high <;> simp [step]
    simp only [Ψ,indicator,atypical,μ,mul_assoc]
    apply ht.trans
    simpa only [hs,neg_mul] using large
  have upper (y : Bits) :
      (∑ a, π a*indicator (fails high (output (clip b (P a)) (reply (prefixSupport y k)) (reply (prefixSupport y k))) (threshold ε k))) ≤
        δ+(if high then 0 else 1/16)+Ψ y := by
    let s : Pool m := prefixSupport y k
    have hcard : count (List.range m) k y = (s.card:ℝ) := observed_card m k y
    have hs : s.card ≤ k := by
      have hh := count_le (List.range m) k y
      rw [hcard,width,min_eq_right hk] at hh
      exact_mod_cast hh
    have ea := accurate s
    have ec := cheap s
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left
      (point_risk (b:=b) (P a) s high hε he hk hs hμ) (pos a))
    dsimp [Ψ]; rw [hcard]
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,norm,one_mul] at sum
    have ov : (∑ a,π a*indicator (high=false ∧ overflow b (P a) s)) ≤ if high then 0 else 1/16 := by
      cases high with
      | true => simp [indicator]
      | false =>
        simp only [true_and,Bool.false_eq_true,↓reduceIte]
        have bs := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => mul_le_mul_of_nonneg_left (overflow_cost (P a) s hb) (pos a))
        simp only [←mul_div_assoc,←Finset.sum_div] at bs
        exact bs.trans ((div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr (by linarith))
    linarith
  simp only [master_law]
  rw [←avg_sum]
  have hh := mono p hp (List.range m) (fun _ => false) _ _ upper
  have add (c : ℝ) : avg p (List.range m) (fun _ => false) (fun y => c+Ψ y) = c+avg p (List.range m) (fun _ => false) Ψ := by
    simpa [const] using linear p (List.range m) (fun _ => false) (fun _ => (1:ℝ)) Ψ c 1
  rw [add] at hh
  linarith

private def left (u j : ℕ) := u*2^j
private def cut (u j : ℕ) := left u j+left u j

private theorem cut_le_next (u : ℕ) {i j : ℕ} (h : i<j) : cut u i ≤ left u j := by
  have he : cut u i=u*2^(i+1) := by simp [cut,left,pow_succ]; ring
  rw [he]; exact Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) h)

private def which (u J i : ℕ) : Option (Fin J) :=
  if h : ∃ j : Fin J, left u j.val ≤ i ∧ i < cut u j.val then some h.choose else none

private theorem which_band (u : ℕ) {J : ℕ} (j : Fin J) {i : ℕ} (lo : left u j.val ≤ i) (hi : i < cut u j.val) :
    which u J i = some j := by
  have ex : ∃ k : Fin J, left u k.val ≤ i ∧ i < cut u k.val := ⟨j,lo,hi⟩
  rw [which,dite_eq_left ex]
  congr 1; apply Fin.ext
  have ⟨lb,ub⟩ := ex.choose_spec
  rcases lt_trichotomy ex.choose.val j.val with h|h|h
  · have := cut_le_next u h; omega
  · exact h
  · have := cut_le_next u h; omega

private theorem alt_mean {m J : ℕ} (u : ℕ) (j : Fin J) {ε : ℝ} (hε : 0≤ε) (fits : cut u j.val ≤ m) :
    (cut u j.val:ℝ)/2+4*ε*cut u j.val ≤ expected (List.range m) (cut u j.val) (alt (which u J) ε j) := by
  let n := left u j.val
  have hn : cut u j.val=n+n := rfl
  rw [expectation_prefix fits,hn,Finset.sum_range_add]
  have low : (n:ℝ)*(1/2) ≤ ∑ i ∈ Finset.range n, alt (which u J) ε j i := by
    have hl (i : ℕ) : (1:ℝ)/2 ≤ alt (which u J) ε j i := by unfold alt; split <;> linarith
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.range n) (fun i _ => hl i)
  have hi : (∑ i ∈ Finset.range n, alt (which u J) ε j (n+i)) = n*(1/2+8*ε) := by
    have he (i : ℕ) (ih : i ∈ Finset.range n) : alt (which u J) ε j (n+i)=1/2+8*ε := by
      have il := Finset.mem_range.mp ih
      simp only [alt,which_band u j (by change n≤n+i; omega) (by rw [hn]; omega),ite_true]
    rw [Finset.sum_congr rfl he]; simp [nsmul_eq_mul]; ring
  rw [hi]; push_cast; linarith

private theorem complement {α : Type} (t : SqrtBand.Tree α) (p : ℕ → ℝ) (g : α → Prop) :
    mean p (fun a => indicator (¬g a)) t + mean p (fun a => indicator (g a)) t = 1 := by
  induction t with
  | leaf a => by_cases h : g a <;> simp [mean,indicator,h]
  | coin w hw hw1 z o iz io => simp only [mean,TestingLower.mix]; linear_combination (1-w)*iz + w*io
  | read i z o iz io => simp only [mean,TestingLower.mix]; linear_combination (1-p i)*iz + p i*io

/-- `u` starts the dyadic grid. The hypotheses constrain only the numerical
parameters, the expected submitted widths and the accuracy on each actual
support. No hypotheses about tests, information, or simulations are needed. -/
theorem dyadic_lower {m J b u : ℕ} {A : Type} [Fintype A] (π : A→ℝ) (pos : ∀ a,0≤π a)
    (norm : ∑ a,π a=1) (P : A→Policy (Pool m) Bool ℝ) {ε δ : ℝ} (hε : 0<ε) (he : ε≤1/32)
    (hδ : 0<δ) (hd : δ≤1/16) (hb : 0<b) (fits : u*2^J ≤ m)
    (large : Real.exp (-(u:ℝ)*(ε/4)^2) ≤ δ)
    (accurate : ∀ s : Pool m, ∑ a, π a*errorIndicator ε s.card (output (P a) (reply s) (reply s)) ≤ δ)
    (cheap : ∀ s : Pool m, ∑ a, π a*cost (P a) (reply s) ≤ b/16) :
    J*Real.log (1/(2*δ)) ≤ 4096*ε^2*((b:ℝ)+1)^2 := by
  classical
  let ts (a : A) := master (clip b (P a))
  have budget (a : A) : Within (ts a) ((b+1)^2) := by
    obtain ⟨h1,h2⟩ := clip_small b (P a)
    apply SqrtORScan.within_mono _ _ (master_cost _ h2)
    have h := Nat.mul_le_mul_right b (Nat.add_le_add_right h1 1)
    nlinarith
  obtain ⟨t,paid,ht⟩ := mixture π pos (fun _ => (0:ℝ)) ts ((b+1)^2) budget Finset.univ
  have law (p : ℕ → ℝ) (f : (ℕ→ℝ) → ℝ) : mean p f t = ∑ a,π a*mean p f (ts a) := by
    simpa only [norm,one_mul] using ht p f
  let test (j : Fin J) (out : ℕ→ℝ) := decide (out (cut u j.val) ≤ threshold ε (cut u j.val))
  have room (j : Fin J) : cut u j.val ≤ m := (cut_le_next u j.isLt).trans fits
  have big (j : Fin J) : Real.exp (-(cut u j.val:ℝ)*(ε/4)^2) ≤ δ := by
    have up : u ≤ cut u j.val := by
      have hn : 1 ≤ 2^j.val := Nat.one_le_pow _ _ (by decide)
      have h := Nat.mul_le_mul_left u hn
      simp [cut,left] at *; omega
    have up' : (u:ℝ) ≤ cut u j.val := by exact_mod_cast up
    exact (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right up' (sq_nonneg (ε/4))])).trans large
  have low (j : Fin J) : 3/4 ≤ mean (fun _ => 1/2) (fun a => if test j a then 1 else 0) t := by
    let k := cut u j.val
    let g (out : ℕ→ℝ) := out k ≤ threshold ε k
    have hμ : expected (List.range m) k (fun _ => 1/2) = k/2 := by
      rw [expectation_prefix (room j)]; simp [k,nsmul_eq_mul,div_eq_mul_inv]
    have hh := risk_bound π pos norm P false hε he hδ (room j) hb (fun _ => 1/2) (fun _ => by norm_num)
      hμ (big j) accurate cheap
    have heq : (fun out : ℕ→ℝ => indicator (fails false (out k) (threshold ε k))) = fun out => indicator (¬g out) := by
      funext a; simp [fails,g]
    change (∑ a,π a * mean _ (fun out => indicator (fails false (out k) (threshold ε k))) (ts a)) ≤ _ at hh
    rw [heq,←law] at hh
    have hc := complement t (fun _ => 1/2) g
    have e : (fun out => if test j out then (1:ℝ) else 0) = fun out => indicator (g out) := by
      funext a; simp [test,indicator,g,k]
    rw [e]; norm_num at hh; linarith
  have high (j : Fin J) : mean (alt (which u J) ε j) (fun a => if test j a then 1 else 0) t ≤ 2*δ := by
    let p := alt (which u J) ε j
    have hp (i : ℕ) : 0 ≤ p i ∧ p i ≤ 1 := by unfold p alt; split <;> constructor <;> linarith
    have hh := risk_bound π pos norm P true hε he hδ (room j) hb p hp
      (alt_mean u j hε.le (room j)) (big j) accurate cheap
    have e : (fun out => if test j out then (1:ℝ) else 0) = fun out => indicator (fails true (out (cut u j.val)) (threshold ε (cut u j.val))) := by
      funext a; simp [test,indicator,fails]
    rw [e,law]
    simpa [ts,p] using hh
  have result := joint_bound t (which u J) test hε.le he (by positivity : 0<2*δ) (by linarith) paid low high
  exact_mod_cast result

end
end SqrtORLower
