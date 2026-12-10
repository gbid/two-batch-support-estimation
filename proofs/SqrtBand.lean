import TestingLower
import MasterTree

/-! Simultaneous disjoint-band testing on one adaptive finite master tree.
Leaves retain all candidate outputs and each scale has its own decoder. A
`read` node draws a fresh bit of the indicated coordinate. -/
namespace SqrtBand
open TestingLower
noncomputable section

inductive Tree (α : Type) where
  | leaf (value : α)
  | coin (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (zero one : Tree α)
  | read (i : ℕ) (zero one : Tree α)

/-- Interpretation under independent coordinate biases. Coin probabilities
are the same under every input law. -/
def mean {α : Type} (p : ℕ → ℝ) (f : α → ℝ) : Tree α → ℝ
  | .leaf a => f a
  | .coin w _ _ z o => mix w (mean p f z) (mean p f o)
  | .read i z o => mix (p i) (mean p f z) (mean p f o)

def charge {α : Type} (price : ℕ → ℝ) : Tree α → ℝ
  | .leaf _ => 0
  | .coin w _ _ z o => mix w (charge price z) (charge price o)
  | .read i z o => price i + mix (1/2) (charge price z) (charge price o)

private theorem mean_pos {α : Type} (t : Tree α) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f : α → ℝ} (hf : ∀ a, 0 < f a) : 0 < mean p f t := by
  induction t with
  | leaf a => exact hf a
  | coin w hw hw1 z o iz io => exact mix_pos hw hw1 iz io
  | read i z o iz io => exact mix_pos (hp i).1 (hp i).2 iz io

/-- Variational inequality against any coordinate-dependent alternative. -/
theorem variational {α : Type} (t : Tree α) {q : ℕ → ℝ} (hq : ∀ i, 0 < q i ∧ q i < 1)
    {f : α → ℝ} (hf : ∀ a, 0 < f a) :
    mean (fun _ => 1/2) (fun a => Real.log (f a)) t ≤
      Real.log (mean q f t) + charge (fun i => binaryKL (1/2) (q i)) t := by
  have hq' (i : ℕ) := And.intro (hq i).1.le (hq i).2.le
  induction t with
  | leaf a => simp [mean,charge]
  | coin w hw hw1 z o iz io =>
    have he := mix_mono hw hw1 iz io
    have hl := log_mix hw hw1 (mean_pos z hq' hf) (mean_pos o hq' hf)
    simp only [mean,charge,mix] at *; linarith
  | read i z o iz io =>
    have he := mix_mono (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2≤1) iz io
    have hl := change_bias (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
      (hq i).1 (hq i).2 (mean_pos z hq' hf) (mean_pos o hq' hf)
    simp only [mean,charge,mix] at *; linarith

private theorem affine {α : Type} (t : Tree α) (p : ℕ → ℝ) (g : α → Bool) (x y : ℝ) :
    mean p (fun a => if g a then x else y) t =
      y + (x-y)*mean p (fun a => if g a then 1 else 0) t := by
  induction t with
  | leaf a => cases ha : g a <;> simp [mean,ha]
  | coin w _ _ z o iz io => simp only [mean,iz,io,mix]; ring
  | read i z o iz io => simp only [mean,iz,io,mix]; ring

/-- The good event can have constant probability under the common law.
Only its probability under the alternative must be as small as `η`. -/
theorem asymmetric_test {α : Type} (t : Tree α) (g : α → Bool) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1/4) {q : ℕ → ℝ} (hq : ∀ i, 0 < q i ∧ q i < 1)
    (lo : 3/4 ≤ mean (fun _ => 1/2) (fun a => if g a then 1 else 0) t)
    (hi : mean q (fun a => if g a then 1 else 0) t ≤ η) :
    Real.log (1/η)/4 ≤ charge (fun i => binaryKL (1/2) (q i)) t := by
  let f := fun a => if g a then 1/η else 1
  have hf (a : α) : 0 < f a := by dsimp [f]; split <;> positivity
  have hv := variational t hq hf
  have hex : (fun a => Real.log (f a)) = fun a => if g a then Real.log (1/η) else 0 := by
    funext a; cases h : g a <;> simp [f,h]
  rw [hex,affine] at hv
  have hη' : 1 ≤ 1/η := (le_div_iff₀ hη).2 (by linarith)
  have he : mean q f t ≤ 2 := by
    rw [show mean q f t = _ from affine t q g (1/η) 1]
    have hh := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hη')
    have hr : (1/η-1)*η = 1-η := by field_simp
    linarith
  have hl := Real.log_le_log (mean_pos t (fun i => ⟨(hq i).1.le,(hq i).2.le⟩) hf) he
  have hlow := mul_le_mul_of_nonneg_left lo (Real.log_nonneg hη')
  have hlog : 2*Real.log 2 ≤ Real.log (1/η) := by
    have hb : (2:ℝ)^2 ≤ 1/η := (le_div_iff₀ hη).2 (by norm_num; linarith)
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) hb
  linarith

private theorem kl_upper {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32) :
    binaryKL (1/2) (1/2+8*ε) ≤ 512*ε^2 := by
  let q : ℝ := 1/2+8*ε
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : 0 < 1-q := by dsimp [q]; linarith
  have a := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1/2) hq)
  have b := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1/2) hq')
  have he : binaryKL (1/2) q ≤ (64*ε^2)/(q*(1-q)) := by
    calc
      _ ≤ (1/2)*((1/2)/(1-q)-1) + (1/2)*((1/2)/q-1) := by
        unfold binaryKL mix; norm_num only at *; linarith
      _ = _ := by field_simp [hq.ne',hq'.ne']; dsimp [q]; ring
  have hd : 1/8 ≤ q*(1-q) := by
    have hl : 1/2 ≤ q := by dsimp [q]; linarith
    have hr : 1/4 ≤ 1-q := by dsimp [q]; linarith
    nlinarith [mul_le_mul hl hr (by norm_num : (0:ℝ)≤1/4) hq.le]
  apply he.trans ((div_le_iff₀ (mul_pos hq hq')).2 ?_)
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg ε)]

private theorem charge_mono {α : Type} (t : Tree α) {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) :
    charge f t ≤ charge g t := by
  induction t with
  | leaf => exact le_rfl
  | coin _ hw hw1 _ _ iz io => exact mix_mono hw hw1 iz io
  | read i _ _ iz io => exact add_le_add (h i) (mix_mono (by norm_num) (by norm_num) iz io)

private theorem charge_scale {α : Type} (t : Tree α) (d : ℝ) (f : ℕ → ℝ) :
    charge (fun i => d*f i) t = d*charge f t := by
  induction t with
  | leaf => simp [charge]
  | coin _ _ _ _ _ iz io => simp only [charge,mix,iz,io]; ring
  | read _ _ _ iz io => simp only [charge,mix,iz,io]; ring

private theorem charge_sum {α β : Type} [Fintype β] (t : Tree α) (f : β → ℕ → ℝ) :
    (∑ j, charge (f j) t) = charge (fun i => ∑ j, f j i) t := by
  induction t with
  | leaf => simp [charge]
  | coin _ _ _ _ _ iz io => simp only [charge,mix,Finset.sum_add_distrib,←Finset.mul_sum,iz,io]
  | read _ _ _ iz io => simp only [charge,mix,Finset.sum_add_distrib,←Finset.mul_sum,iz,io]

/-- Pathwise upper bound on the number of fresh successes in the master.
A hit ends a pool's current scan. -/
def Within {α : Type} : Tree α → ℕ → Prop
  | .leaf _, _ => True
  | .coin _ _ _ z o, B => Within z B ∧ Within o B
  | .read _ z o, B => Within z B ∧ ∃ b, B=b+1 ∧ Within o b

theorem fair_reads {α : Type} (t : Tree α) {B : ℕ} (h : Within t B) :
    charge (fun _ => 1) t ≤ 2*B := by
  induction t generalizing B with
  | leaf => simp [charge]
  | coin w hw hw1 z o iz io =>
    have hh := mix_mono hw hw1 (iz h.1) (io h.2)
    simpa [charge,mix,sub_mul] using hh
  | read i z o iz io =>
    obtain ⟨hz,b,rfl,ho⟩ := h
    have hl := iz hz
    have hr := io ho
    simp only [charge,mix,Nat.cast_add,Nat.cast_one] at *; linarith

def alt {J : ℕ} (band : ℕ → Option (Fin J)) (ε : ℝ) (j : Fin J) (i : ℕ) : ℝ :=
  if band i = some j then 1/2+8*ε else 1/2

/-- Summing the information required by all `J` tests charges each exposed
coordinate to at most one scale even though the entire master is adaptive. -/
theorem joint_bound {α : Type} {J B : ℕ} (t : Tree α) (band : ℕ → Option (Fin J))
    (test : Fin J → α → Bool) {ε η : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1/32)
    (hη : 0 < η) (hη1 : η ≤ 1/4) (bound : Within t B)
    (lo : ∀ j, 3/4 ≤ mean (fun _ => 1/2) (fun a => if test j a then 1 else 0) t)
    (hi : ∀ j, mean (alt band ε j) (fun a => if test j a then 1 else 0) t ≤ η) :
    J*Real.log (1/η) ≤ 4096*ε^2*B := by
  classical
  let price (j : Fin J) (i : ℕ) := binaryKL (1/2) (alt band ε j i)
  have qpos (j : Fin J) (i : ℕ) : 0 < alt band ε j i ∧ alt band ε j i < 1 := by
    unfold alt; split <;> constructor <;> linarith
  have req (j : Fin J) := asymmetric_test t (test j) hη hη1 (qpos j) (lo j) (hi j)
  have hsum : (J:ℝ)*(Real.log (1/η)/4) ≤ charge (fun i => ∑ j, price j i) t := by
    rw [←charge_sum]; simpa [nsmul_eq_mul, price] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => req j)
  have hkl0 : binaryKL (1/2) (1/2) = 0 := by norm_num [binaryKL,mix]
  have hprice (i : ℕ) : (∑ j, price j i) ≤ 512*ε^2*1 := by
    rcases h : band i with _|k
    · have he (j : Fin J) : price j i = 0 := by simpa only [price,alt,h,reduceCtorEq,ite_false] using hkl0
      simp only [he,Finset.sum_const_zero,mul_one]; positivity
    · have he (j : Fin J) : price j i = if j=k then binaryKL (1/2) (1/2+8*ε) else 0 := by
        by_cases hj : j=k
        · subst j; simp only [price,alt,h,ite_true]
        · simp only [price,alt,h,Option.some.injEq,Ne.symm hj,hj,ite_false,hkl0]
      simpa only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one] using kl_upper hε hε1
  have hp := charge_mono t hprice
  rw [charge_scale] at hp
  have cap := mul_le_mul_of_nonneg_left (fair_reads t bound) (show 0 ≤ 512*ε^2 by positivity)
  linarith

private theorem fold_max {u : ℕ} (a : List ℕ) (hu : 1 ≤ u) (ha : ∀ x ∈ a, x ≤ u) :
    a.foldr max 1 ≤ u := by
  induction a with
  | nil => exact hu
  | cons x xs ih => exact max_le (ha x (by simp)) (ih (fun y hy => ha y (by simp [hy])))

/-- The master capacity bounds variable, response-dependent widths under a
pathwise cap, also when node widths are zero. -/
theorem capacity_upper (r t : ℕ) : MasterTree.capacity r t ≤ (3*t+1)^r := by
  induction r generalizing t with
  | zero => simp [MasterTree.capacity]
  | succ r ih =>
    rw [MasterTree.capacity]
    apply fold_max _ (Nat.one_le_pow _ _ (by omega))
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    have hb' : b ≤ t := by simpa using List.mem_range.mp hb
    rw [pow_succ']
    apply Nat.mul_le_mul (by omega)
    exact (ih (t-b)).trans (Nat.pow_le_pow_left (by omega) r)

/-- The two-batch dimension lower bound for a simultaneous master satisfying
the per-band tests and the pathwise success budget of the batch simulator. -/
theorem two_batch_sqrt {α : Type} {J S cap : ℕ} (t : Tree α) (band : ℕ → Option (Fin J))
    (test : Fin J → α → Bool) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/32)
    (hη : 0 < η) (hη1 : η ≤ 1/4) (shape : MasterTree.Realizable 2 cap S) (bound : Within t (3*S))
    (lo : ∀ j, 3/4 ≤ mean (fun _ => 1/2) (fun a => if test j a then 1 else 0) t)
    (hi : ∀ j, mean (alt band ε j) (fun a => if test j a then 1 else 0) t ≤ η) :
    Real.sqrt (J*Real.log (1/η))/(64*ε) ≤ 3*cap+1 := by
  have joint := joint_bound t band test hε.le hε1 hη hη1 bound lo hi
  have hh : 3*S ≤ (3*cap+1)^2 := (Nat.le_succ _).trans ((MasterTree.total_le_capacity shape).trans (capacity_upper 2 cap))
  have hb : ((3*S:ℕ):ℝ) ≤ (3*(cap:ℝ)+1)^2 := by exact_mod_cast hh
  have hh' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4096*ε^2 by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    (J:ℝ)*Real.log (1/η) ≤ _ := joint.trans hh'
    _ = _ := by ring

end
end SqrtBand
