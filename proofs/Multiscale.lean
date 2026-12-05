import TestingLower

namespace Multiscale
open TestingLower

noncomputable section

abbrev Rows := List (Finset Nat)

def rowUnion (rows : Rows) := rows.foldr (· ∪ ·) ∅

def queryAnswers (rows : Rows) (marked : Finset Nat) :=
  rows.map (fun row => decide ((row ∩ marked).Nonempty))

/-- Reveal all the remaining coordinates to a decoder, retaining exactly
the successful ones. There is one fresh probe for each distinct coordinate. -/
def disclose (finish : Finset Nat → Bool) (initial : Finset Nat) : List Nat → Tree
  | [] => .leaf (finish initial) 0
  | i::l => .read i true (disclose finish initial l) (disclose finish (insert i initial) l)

private theorem disclose_reads (p : ℝ) (finish : Finset Nat → Bool) (x : Finset Nat) (l : List Nat) :
    reads p (disclose finish x l) = l.length := by
  induction l generalizing x with
  | nil => simp [disclose,reads]
  | cons i l ih => simp [disclose,reads,ih,mix]; ring

/-- Sample the common marked subset and disclose only coordinates in rows
which contain no such mark. The decoder sees ordinary OR responses. -/
def simulator (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (finish : Finset Nat → Bool)
    (live : Rows) (known : Finset Nat) : List Nat → Tree
  | [] => disclose finish known (rowUnion live).toList
  | i::l => .coin a ha ha1 (simulator a ha ha1 finish live known l)
    (simulator a ha ha1 finish (live.filter (fun S => i ∉ S)) (insert i known) l)

def miss (a : ℝ) (S : Finset Nat) : List Nat → ℝ
  | [] => 1
  | i::l => (if i ∈ S then 1-a else 1) * miss a S l

def potential (a : ℝ) (l : List Nat) (rows : Rows) : ℝ :=
  (rows.map (fun S => (S.card:ℝ) * miss a S l)).sum

private theorem terminal (rows : Rows) (a : ℝ) : ((rowUnion rows).card:ℝ) ≤ potential a [] rows := by
  induction rows with
  | nil => simp [rowUnion,potential]
  | cons S l ih =>
    have h := Finset.card_union_le S (rowUnion l)
    simp only [rowUnion,List.foldr_cons] at *
    simp [potential,miss] at *
    exact (show ((S ∪ l.foldr (· ∪ ·) ∅).card : ℝ) ≤ S.card + (l.foldr (· ∪ ·) ∅).card by exact_mod_cast h).trans (by linarith)

private theorem step (a : ℝ) (i : Nat) (l : List Nat) (rows : Rows) :
    mix a (potential a l rows) (potential a l (rows.filter (fun S => i ∉ S))) =
    potential a (i::l) rows := by
  induction rows with
  | nil => simp [potential,mix]
  | cons S rows ih =>
    by_cases h : i ∈ S <;> simp [potential,mix,miss,h] at * <;> linarith

/-- An arbitrary overlapping design is charged only for rows that avoid
the independent common marked subset. The bound is uniform over decoders. -/
theorem masked_exposure (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (p : ℝ) (f : Finset Nat → Bool)
    (rows : Rows) (x : Finset Nat) (l : List Nat) :
    reads p (simulator a ha ha1 f rows x l) ≤ potential a l rows := by
  induction l generalizing rows x with
  | nil => simpa [simulator,disclose_reads] using terminal rows a
  | cons i l ih =>
    exact (mix_mono ha ha1 (ih rows x) (ih _ (insert i x))).trans_eq (step a i l rows)

private theorem miss_pow (a : ℝ) (S : Finset Nat) (l : List Nat) :
    miss a S l = (1-a)^((l.filter (fun i => i ∈ S)).length) := by
  induction l with
  | nil => simp [miss]
  | cons i l ih => by_cases h : i∈S <;> simp [miss,h,ih,pow_succ,mul_comm]

private theorem filter_length {S : Finset Nat} {n : Nat} (h : S ⊆ Finset.range n) :
    ((List.range n).filter (fun i => i ∈ S)).length = S.card := by
  let l := (List.range n).filter (fun i => i ∈ S)
  have hn : l.Nodup := List.Nodup.filter _ List.nodup_range
  have he : l.toFinset = S := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun x => ⟨Finset.mem_range.mp (h x),x⟩⟩
  exact (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)

theorem concrete_exposure {a p : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (n : Nat) (rows : Rows) (contained : ∀ S∈rows, S ⊆ Finset.range n)
    (decode : List Bool → Bool) :
    reads p (simulator a ha ha1 (fun X => decode (queryAnswers rows X)) rows ∅ (List.range n)) ≤
    (rows.map (fun S => (S.card : ℝ)*(1-a)^S.card)).sum := by
  apply (masked_exposure a ha ha1 p _ _ _ _).trans_eq
  unfold potential
  congr 1
  apply List.map_congr_left
  intro S h
  rw [miss_pow,filter_length (contained S h)]

/-- A dyadic sum of the information profiles of a single query telescopes. -/
theorem dyadic_profile (J : Nat) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ Finset.range J, ((2:ℝ)^i*x)*Real.exp (-((2:ℝ)^i*x)/2) ≤ 4 := by
  suffices hh : ∑ i ∈ Finset.range J, ((2:ℝ)^i*x)*Real.exp (-((2:ℝ)^i*x)/2) ≤
      4*(Real.exp (-x/4)-Real.exp (-((2:ℝ)^J*x)/4)) by
    have := Real.exp_le_one_iff.mpr (show -x/4 ≤ 0 by linarith)
    linarith [Real.exp_pos (-((2:ℝ)^J*x)/4)]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    let y := (2:ℝ)^J*x
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y/4)) (Real.exp_pos (-y/2)).le
    rw [←Real.exp_add] at h
    have hh : y/4 + -y/2 = -y/4 := by ring
    rw [hh] at h
    have hh' : -((2:ℝ)^J*2*x)/4 = -y/2 := by dsimp [y]; ring
    rw [hh']; change _ + y*Real.exp (-y/2) ≤ _
    change _ ≤ 4*(Real.exp (-x/4)-Real.exp (-y/4)) at ih
    linarith

def residual (p h : ℝ) := (h-p/2)/(1-p/2)

/-- A common mark or an independent residual mark has the requested bias. -/
theorem marginal {p h : ℝ} (hp : p ≤ 1/4) :
    p/2 + (1-p/2)*residual p h = h := by
  unfold residual
  have hn : 1-p/2 ≠ 0 := by linarith
  rw [mul_div_cancel₀ _ hn]
  ring

private theorem residual_parameters {p ε : ℝ} (hp : 0 < p) (hp1 : p ≤ 1/4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) :
    p/2 ≤ residual p p ∧ residual p p ≤ residual p ((1+8*ε)*p) ∧
    residual p ((1+8*ε)*p) ≤ 1/2 ∧
    residual p ((1+8*ε)*p) - residual p p ≤ 10*ε*p := by
  have hd : 0 < 1-p/2 := by linarith
  have hep := mul_nonneg hε hp.le
  unfold residual
  refine ⟨(le_div_iff₀ hd).2 (by nlinarith [sq_nonneg p]), (div_le_div_iff_of_pos_right hd).2 (by linarith),
    (div_le_iff₀ hd).2 (by nlinarith [mul_le_mul_of_nonneg_right hε1 hp.le]), ?_⟩
  rw [←sub_div,div_le_iff₀ hd]
  nlinarith [mul_nonneg hep (show 0≤1/4-p by linarith)]

theorem residual_KL {p ε : ℝ} (hp : 0 < p) (hp1 : p ≤ 1/4) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) :
    0 ≤ binaryKL (residual p p) (residual p ((1+8*ε)*p)) ∧
    binaryKL (residual p p) (residual p ((1+8*ε)*p)) ≤ 400*ε^2*p := by
  obtain ⟨hb,hbc,hc,hd⟩ := residual_parameters hp hp1 hε hε1
  let b := residual p p
  let c := residual p ((1+8*ε)*p)
  change p/2 ≤ b at hb
  change b ≤ c at hbc
  change c ≤ 1/2 at hc
  change c-b ≤ 10*ε*p at hd
  change 0 ≤ binaryKL b c ∧ binaryKL b c ≤ _
  have hb₀ : 0<b := by linarith
  have hc₀ : 0<c := by linarith
  have hb₁ : 0<1-b := by linarith
  have hc₁ : 0<1-c := by linarith
  have h₀ := change_bias (p:=b) (q:=c) hb₀ (by linarith) hc₀ (by linarith) zero_lt_one zero_lt_one
  have hmix : mix c 1 1 = 1 := by unfold mix; ring
  rw [hmix,Real.log_one] at h₀
  refine ⟨by simpa [mix] using h₀,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb₁ hc₁)) hb₁.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb₀ hc₀)) hb₀.le
  calc
    _ ≤ (1-b)*((1-b)/(1-c)-1) + b*(b/c-1) := add_le_add h₁ h₂
    _ = (c-b)^2/(c*(1-c)) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (mul_pos hc₀ hc₁)]
      have hden : p/4 ≤ c*(1-c) := by
        nlinarith [mul_nonneg (show 0 ≤ c-p/2 by linarith) hc₁.le,
          mul_nonneg hp.le (show 0 ≤ 1/2-c by linarith)]
      have hsq := mul_self_le_mul_self (show 0 ≤ c-b by linarith) hd
      nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ 400*ε^2*p by positivity)]

def envelope (p : ℝ) (rows : Rows) : ℝ :=
  (rows.map (fun S => p*S.card*Real.exp (-(p*S.card)/2))).sum

private theorem expBound {p : ℝ} (_hp : 0 ≤ p) (hp1 : p ≤ 1/4) (s : Nat) :
    (1-p/2)^s ≤ Real.exp (-(p*s)/2) := by
  have h := pow_le_pow_left₀ (show 0 ≤ 1-p/2 by linarith)
    (show 1-p/2 ≤ Real.exp (-p/2) by linarith [Real.add_one_le_exp (-p/2)]) s
  rw [←Real.exp_nat_mul] at h
  convert h using 2; ring

private theorem scaled_exposure {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1/4) (rows : Rows) :
    p * (rows.map (fun S => (S.card:ℝ)*(1-p/2)^S.card)).sum ≤ envelope p rows := by
  induction rows with
  | nil => simp [envelope]
  | cons S l ih =>
    have h := mul_le_mul_of_nonneg_left (expBound hp hp1 S.card) (show 0 ≤ p*S.card by positivity)
    simp [envelope] at *; linarith

private theorem expSum (J : Nat) (p : ℝ) (hp : 0 ≤ p) (rows : Rows) :
    ∑ i ∈ Finset.range J, envelope ((2:ℝ)^i*p) rows ≤ 4*rows.length := by
  induction rows with
  | nil => simp [envelope]
  | cons S l ih =>
    have h := dyadic_profile J (x:=p*S.card) (by positivity)
    simp only [envelope,List.map_cons,List.sum_cons,Finset.sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    simp only [mul_assoc] at *
    linarith

/-- The expected fresh disclosures times the exact residual bit divergence
sum to O(ε²) per row across every dyadic density. Each scale may use any
decoder of ordinary OR responses to separate its particular hypotheses. -/
theorem information_capacity {ε p : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) (hp : 0 < p) (J n : Nat)
    (validScales : ∀ i∈Finset.range J, (2:ℝ)^i*p ≤ 1/4)
    (rows : Rows) (contained : ∀ S∈rows, S ⊆ Finset.range n) (decode : Nat → List Bool → Bool) :
    let scale := fun i : Nat => (2:ℝ)^i*p
    let tree := fun i (h : scale i / 2 ≤ 1) =>
      simulator (scale i / 2) (by positivity) h (fun X => decode i (queryAnswers rows X)) rows ∅ (List.range n)
    (∑ i ∈ (Finset.range J).attach,
      reads (residual (scale i.val) (scale i.val)) (tree i.val (by linarith [validScales i.val i.property])) *
      binaryKL (residual (scale i.val) (scale i.val)) (residual (scale i.val) ((1+8*ε)*scale i.val))) ≤
        1600*ε^2*rows.length := by
  dsimp only
  calc
    _ ≤ ∑ i ∈ (Finset.range J).attach, (400*ε^2)*envelope ((2:ℝ)^i.val*p) rows := by
      apply Finset.sum_le_sum
      intro i _
      let d := (2:ℝ)^i.val*p
      have hd : 0 < d := by dsimp [d]; positivity
      have hd1 := validScales i.val i.property
      have ha : 0 ≤ d/2 := by positivity
      have ha1 : d/2 ≤ 1 := by dsimp [d]; linarith
      obtain ⟨hk0,hk⟩ := residual_KL hd hd1 hε hε1
      have he := concrete_exposure (p:=residual d d) ha ha1 n rows contained (decode i.val)
      have hs := scaled_exposure hd.le hd1 rows
      have nn : 0 ≤ (rows.map (fun S => (S.card:ℝ)*(1-d/2)^S.card)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨S,_,rfl⟩ := List.mem_map.mp hx
        positivity
      exact (mul_le_mul_of_nonneg_right he hk0).trans ((mul_le_mul_of_nonneg_left hk nn).trans
        (by convert mul_le_mul_of_nonneg_left hs (show 0 ≤ 400*ε^2 by positivity) using 1; ring))
    _ = (400*ε^2)* ∑ i ∈ Finset.range J, envelope ((2:ℝ)^i*p) rows := by
      rw [←Finset.mul_sum]
      congr 1
      exact Finset.sum_attach (Finset.range J) (fun i => envelope ((2:ℝ)^i*p) rows)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left (expSum J p hp.le rows) (show 0 ≤ 400*ε^2 by positivity) using 1; ring

private theorem subset_rowUnion {S : Finset Nat} {rows : Rows} (h : S∈rows) :
    S ⊆ rowUnion rows := by
  induction rows with
  | nil => simp at h
  | cons r l ih =>
    rcases List.mem_cons.mp h with he|hl
    · subst S; exact Finset.subset_union_left
    · exact (ih hl).trans Finset.subset_union_right

/-- Fixed-input justification for exposing the union of unmasked rows:
every OR answer is exactly the same for every pair of marked subsets. -/
theorem masked_answers (rows : Rows) (A Y : Finset Nat) :
    let U := rowUnion (rows.filter (fun S => !(S ∩ A).Nonempty))
    queryAnswers rows (A ∪ (Y ∩ U)) = queryAnswers rows (A ∪ Y) := by
  dsimp only
  apply List.map_congr_left
  intro S h
  congr 1
  apply propext
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := hn
    rcases Finset.mem_inter.mp hi with ⟨hs,hm⟩
    exact ⟨i,Finset.mem_inter.mpr ⟨hs,Finset.mem_union.mpr ((Finset.mem_union.mp hm).imp_right (fun k => (Finset.mem_inter.mp k).1))⟩⟩
  · intro hn
    by_cases hA : (S ∩ A).Nonempty
    · obtain ⟨i,hi⟩ := hA
      exact ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,Finset.mem_union_left _ (Finset.mem_inter.mp hi).2⟩⟩
    · have hU := subset_rowUnion (S:=S) (rows:=rows.filter (fun S => !(S ∩ A).Nonempty)) (List.mem_filter.mpr ⟨h,by simp [hA]⟩)
      obtain ⟨i,hi⟩ := hn
      rcases Finset.mem_inter.mp hi with ⟨hs,hm⟩
      rcases Finset.mem_union.mp hm with ha|hy
      · exact ⟨i,Finset.mem_inter.mpr ⟨hs,Finset.mem_union_left _ ha⟩⟩
      · exact ⟨i,Finset.mem_inter.mpr ⟨hs,Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy,hU hs⟩)⟩⟩

private theorem affine (t : Tree) (p a b : ℝ) :
    expect p (fun flag _ => if flag then a else b) t = b + (a-b)*probLow p t := by
  induction t with
  | leaf flag k => cases flag <;> simp [expect,probLow]
  | coin w hw hw1 z o iz io => simp only [probLow,expect,mix] at *; rw [iz,io]; ring
  | read _ fl z o iz io => simp only [probLow,expect,mix] at *; rw [iz,io]; ring

/-- Two-sided small risk forces a logarithmic expected information budget. -/
theorem risk_cost (t : Tree) {b c δ : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hc1 : c < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (hlo : 1-2*δ ≤ probLow b t) (hhi : probLow c t ≤ 2*δ) :
    (1/4)*Real.log (1/δ) ≤ reads b t * binaryKL b c := by
  let f : Bool → Nat → ℝ := fun flag _ => if flag then 1/(2*δ) else 1
  have hf : ∀ flag k, 0 < f flag k := by intro flag k; cases flag <;> simp [f,hδ]
  have hv := variational t hb hb1 hc hc1 hf
  have he : expect c f t = 1 + (1/(2*δ)-1)*probLow c t := affine t c _ _
  have hf' : (fun flag k => Real.log (f flag k)) =
      (fun (flag : Bool) (_ : Nat) => if flag then Real.log (1/(2*δ)) else 0) := by
    funext flag k; cases flag <;> simp [f]
  rw [hf', affine, sub_zero,zero_add] at hv
  have hd : 1 ≤ 1/(2*δ) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hemax : expect c f t ≤ 2 := by
    rw [he]
    have hm := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hd)
    have hprod : (1/(2*δ)-1)*(2*δ) = 1-2*δ := by field_simp
    linarith
  have hlog := Real.log_le_log (expect_pos t hc.le hc1.le hf) hemax
  have hlog4 : 4*Real.log 2 ≤ Real.log (1/δ) := by
    have hh := Real.log_le_log (show (0:ℝ)<16 by norm_num) ((le_div_iff₀ hδ).2 (by linarith) : 16 ≤ 1/δ)
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at hh
    simpa using hh
  have hlow := mul_le_mul_of_nonneg_right (show 7/8 ≤ probLow b t by linarith) (Real.log_nonneg hd)
  have heq : Real.log (1/(2*δ)) = Real.log (1/δ) - Real.log 2 := by
    rw [Real.log_div (by norm_num) (by positivity),Real.log_div (by norm_num) hδ.ne', Real.log_mul (by norm_num) hδ.ne']
    ring
  rw [heq] at hlow hv
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]

set_option maxHeartbeats 600000 in
/-- Direct lower bound on the number of OR queries in any fixed design that
distinguishes each of the dyadic pairs with the indicated error. -/
theorem row_lower_bound {ε p δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) (hp : 0 < p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (J n : Nat)
    (validScales : ∀ i∈Finset.range J, (2:ℝ)^i*p ≤ 1/4)
    (rows : Rows) (contained : ∀ S∈rows, S ⊆ Finset.range n) (decode : Nat → List Bool → Bool)
    (successful : ∀ i (hi : i ∈ Finset.range J),
      let d := (2:ℝ)^i*p
      let tr := simulator (d/2) (by positivity) (by dsimp [d]; linarith [validScales i hi])
        (fun X => decode i (queryAnswers rows X)) rows ∅ (List.range n)
      1-2*δ ≤ probLow (residual d d) tr ∧ probLow (residual d ((1+8*ε)*d)) tr ≤ 2*δ) :
    J * Real.log (1/δ) ≤ 6400*ε^2*rows.length := by
  have cap := information_capacity hε hε1 hp J n validScales rows contained decode
  dsimp only at cap
  let scale := fun i : Nat => (2:ℝ)^i*p
  have hsum : ∑ i ∈ (Finset.range J).attach, (1/4:ℝ)*Real.log (1/δ) ≤ _ := le_trans
    (Finset.sum_le_sum (s := (Finset.range J).attach) (g:=fun i =>
      reads (residual (scale i.val) (scale i.val))
        (simulator (scale i.val/2) (by dsimp [scale]; positivity)
          (by dsimp [scale]; linarith [validScales i.val i.property])
          (fun X => decode i.val (queryAnswers rows X)) rows ∅ (List.range n)) *
      binaryKL (residual (scale i.val) (scale i.val)) (residual (scale i.val) ((1+8*ε)*scale i.val)))
      (by
        intro i _
        have hd : 0 < scale i.val := by dsimp [scale]; positivity
        have h₁ := validScales i.val i.property
        obtain ⟨hb,hbc,hc,_⟩ := residual_parameters hd h₁ hε hε1
        exact risk_cost _ (by linarith) (by linarith) (by linarith) (by linarith) hδ hδ1
          (successful i.val i.property).1 (successful i.val i.property).2)) cap
  simp at hsum
  rw [Real.log_div one_ne_zero hδ.ne',Real.log_one]
  linarith

/-- A nonadaptive design may randomize every row and even its batch size. -/
inductive Design (n : Nat) where
  | fixed (rows : Rows) (contained : ∀ S∈rows, S ⊆ Finset.range n) (decode : Nat → List Bool → Bool)
  | coin (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) (zero one : Design n)

def queries {n : Nat} : Design n → ℝ
  | .fixed rows _ _ => rows.length
  | .coin w _ _ z o => mix w (queries z) (queries o)

def draw {n : Nat} (p : ℝ) (h₀ : 0 ≤ p/2) (h₁ : p/2 ≤ 1) (i : Nat) : Design n → Tree
  | .fixed rows _ decode =>
    simulator (p/2) h₀ h₁ (fun x => decode i (queryAnswers rows x)) rows ∅ (List.range n)
  | .coin w hw h1 z o => .coin w hw h1 (draw p h₀ h₁ i z) (draw p h₀ h₁ i o)

def gain {n : Nat} (p ε : ℝ) (h₀ : 0 ≤ p/2) (h₁ : p/2 ≤ 1) (i : Nat) (A : Design n) :=
  reads (residual p p) (draw p h₀ h₁ i A) * binaryKL (residual p p) (residual p ((1+8*ε)*p))

private theorem sum_mix {α : Type} (s : Finset α) (w : ℝ) (f g : α → ℝ) :
    ∑ i ∈ s, mix w (f i) (g i) = mix w (∑ i ∈ s, f i) (∑ i ∈ s,g i) := by
  simp only [mix,Finset.sum_add_distrib,Finset.mul_sum]

private theorem cap_design {ε p : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) (hp : 0 < p) (J n : Nat)
    (validScales : ∀ i∈Finset.range J, (2:ℝ)^i*p ≤ 1/4) (A : Design n) :
    ∑ i ∈ (Finset.range J).attach, gain ((2:ℝ)^i.val*p) ε (by positivity)
      (by linarith [validScales i.val i.property]) i.val A ≤ 1600*ε^2*queries A := by
  induction A with
  | fixed rows contained decode => exact information_capacity hε hε1 hp J n validScales rows contained decode
  | coin w hw h1 z o iz io =>
    let f := fun (i : ↥(Finset.range J)) (d : Design n) => gain ((2:ℝ)^i.val*p) ε (by positivity)
      (by linarith [validScales i.val i.property]) i.val d
    calc
      _ = ∑ i ∈ (Finset.range J).attach, mix w (f i z) (f i o) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f,gain,draw,reads,mix]; ring
      _ = mix w (∑ i ∈ (Finset.range J).attach, f i z) (∑ i ∈ (Finset.range J).attach, f i o) :=
        sum_mix _ _ _ _
      _ ≤ mix w (1600*ε^2*queries z) (1600*ε^2*queries o) := mix_mono hw h1 iz io
      _ = _ := by simp only [queries,mix]; ring

/-- Uniform small risk for the randomized procedure forces a multiplicative
batch-size bound. A fixed seed need not succeed on every density scale. -/
theorem randomized_batch_lower {ε p δ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) (hp : 0 < p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (J n : Nat)
    (validScales : ∀ i∈Finset.range J, (2:ℝ)^i*p ≤ 1/4) (A : Design n)
    (successful : ∀ i (hi : i ∈ Finset.range J),
      let d := (2:ℝ)^i*p
      let tr := draw d (by dsimp [d]; positivity) (by dsimp [d]; linarith [validScales i hi]) i A
      1-2*δ ≤ probLow (residual d d) tr ∧ probLow (residual d ((1+8*ε)*d)) tr ≤ 2*δ) :
    J * Real.log (1/δ) ≤ 6400*ε^2*queries A := by
  have cap := cap_design hε hε1 hp J n validScales A
  let f := fun (i : ↥(Finset.range J)) => gain ((2:ℝ)^i.val*p) ε (by positivity)
    (by linarith [validScales i.val i.property]) i.val A
  have hsum : ∑ i ∈ (Finset.range J).attach, (1/4:ℝ)*Real.log (1/δ) ≤ _ :=
    (Finset.sum_le_sum (s:=(Finset.range J).attach) (g:=f) (by
      intro i _
      let d := (2:ℝ)^i.val*p
      have hd : 0 < d := by dsimp [d]; positivity
      have h₁ := validScales i.val i.property
      obtain ⟨hb,hbc,hc,_⟩ := residual_parameters hd h₁ hε hε1
      exact risk_cost _ (by linarith) (by linarith) (by linarith) (by linarith) hδ hδ1
        (successful i.val i.property).1 (successful i.val i.property).2)).trans cap
  simp at hsum
  rw [Real.log_div one_ne_zero hδ.ne', Real.log_one]
  linarith

end
end Multiscale
