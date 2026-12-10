import SqrtORScan

/-! Independent, coordinate-dependent product experiments for the dyadic
prefix master. Bits are sampled once globally and are reused at all cutoffs. -/
namespace SqrtProduct
open SqrtBand SqrtORScan
open TestingLower (Bits mix)
noncomputable section

def avg (p : ℕ → ℝ) : List ℕ → Bits → (Bits → ℝ) → ℝ
  | [], x, f => f x
  | i::l, x, f => mix (p i) (avg p l (Function.update x i false) f) (avg p l (Function.update x i true) f)

theorem perm (p : ℕ → ℝ) {a b : List ℕ} (h : a.Perm b) (x : Bits) (f : Bits → ℝ) :
    avg p a x f = avg p b x f := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih => simp only [avg,ih]
  | swap i j rest =>
    by_cases hij : i=j
    · subst j; rfl
    · simp only [avg,mix]; simp_rw [Function.update_comm hij]; ring
  | trans _ _ i1 i2 => exact (i1 x).trans (i2 x)

theorem linear (p : ℕ → ℝ) (l : List ℕ) (x : Bits) (f g : Bits → ℝ) (u v : ℝ) :
    avg p l x (fun y => u*f y+v*g y) = u*avg p l x f+v*avg p l x g := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [avg,ih,mix]; ring

theorem scale (p : ℕ → ℝ) (l : List ℕ) (x : Bits) (f : Bits → ℝ) (u : ℝ) :
    avg p l x (fun y => u*f y) = u*avg p l x f := by
  simpa using linear p l x f (fun _ => 0) u 0

theorem const (p : ℕ → ℝ) (l : List ℕ) (x : Bits) (a : ℝ) : avg p l x (fun _ => a) = a := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [avg,ih,mix]; ring

theorem mono (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (l : List ℕ) (x : Bits) (f g : Bits → ℝ)
    (h : ∀ y, f y ≤ g y) : avg p l x f ≤ avg p l x g := by
  induction l generalizing x with
  | nil => exact h x
  | cons i l ih => exact TestingLower.mix_mono (hp i).1 (hp i).2 (ih _) (ih _)

private theorem restrict (p : ℕ → ℝ) (l : List ℕ) (i : ℕ) (b : Bool) (x : Bits)
    (hi : i ∉ l) (hx : x i=b) (f g : Bits → ℝ) (hfg : ∀ y, y i=b → f y=g y) : avg p l x f = avg p l x g := by
  induction l generalizing x with
  | nil => exact hfg x hx
  | cons j l ih =>
    have hij : i ≠ j := by intro he; simp [he] at hi
    have hl : i ∉ l := by simp_all
    simp only [avg]
    rw [ih _ hl (by simpa [Function.update_of_ne hij] using hx),ih _ hl (by simpa [Function.update_of_ne hij] using hx)]

/-- Deferred decisions hold even when only some named coordinates change
bias. A repeated query uses the cached bit. -/
theorem deferred {α : Type} (t : SqrtBand.Tree α) (p : ℕ → ℝ) (f : α → ℝ) (l : List ℕ)
    (hn : l.Nodup) (h : Fresh t l) (x : Bits) : avg p l x (fun y => actual y f t) = mean p f t := by
  induction t generalizing l x with
  | leaf a => exact const ..
  | coin w hw hw1 z o iz io =>
    simp only [mean,actual,mix]; rw [linear,iz _ hn h.1,io _ hn h.2]
  | read i z o iz io =>
    obtain ⟨hi,hz,ho⟩ := h
    rw [perm p (List.perm_cons_erase hi)]
    simp only [avg,mean]
    rw [restrict p (l.erase i) i false _ hn.not_mem_erase (Function.update_self ..) _
          (fun y => actual y f z) (by intro y hy; simp [actual,hy]),
        restrict p (l.erase i) i true _ hn.not_mem_erase (Function.update_self ..) _
          (fun y => actual y f o) (by intro y hy; simp [actual,hy]),iz _ (hn.erase _) hz,io _ (hn.erase _) ho]

/-- Every payoff of the master has the same expectation as applying the
original policy to all prefix restrictions of one product-distributed mask. -/
theorem master_law {m : ℕ} (P : TwoBatchPolicy.Policy (SqrtORPolicy.Pool m) Bool ℝ)
    (p : ℕ → ℝ) (f : (ℕ → ℝ) → ℝ) :
    mean p f (master P) = avg p (List.range m) (fun _ => false) (fun x => f (fun k =>
      TwoBatchPolicy.output P (SqrtORPolicy.reply (prefixSupport x k)) (SqrtORPolicy.reply (prefixSupport x k)))) := by
  rw [←deferred _ p f _ List.nodup_range (master_fresh P) (fun _ => false)]
  simp only [master_correct]

/-- Sum of the marked coordinates below a cutoff, in a list of labels. -/
def count (l : List ℕ) (k : ℕ) (x : Bits) : ℝ :=
  (l.map (fun i => if i<k ∧ x i=true then (1:ℝ) else 0)).sum

def expected (l : List ℕ) (k : ℕ) (p : ℕ → ℝ) : ℝ := (l.map (fun i => if i<k then p i else 0)).sum

private theorem small_moment {q t : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : |t| ≤ 1) :
    mix q (Real.exp (t*(0-q))) (Real.exp (t*(1-q))) ≤ Real.exp (t^2) := by
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x:=t) ht)
  have he : 1+q*(Real.exp t-1) ≤ Real.exp (t*q+t^2) := by
    nlinarith [Real.add_one_le_exp (t*q+t^2),mul_le_mul_of_nonneg_left h hq,
      mul_le_mul_of_nonneg_right hq1 (sq_nonneg t)]
  have e := mul_le_mul_of_nonneg_left he (Real.exp_pos (-(t*q))).le
  rw [←Real.exp_add] at e
  convert e using 1
  · rw [show t*(1-q) = -(t*q)+t by ring,Real.exp_add,show t*(0-q) = -(t*q) by ring]
    unfold mix; ring
  · congr 1; ring

private theorem centered_moment (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (l : List ℕ) (hn : l.Nodup) (k : ℕ) {t : ℝ} (ht : |t| ≤ 1) (x : Bits) :
    avg p l x (fun y => Real.exp (t*(count l k y-expected l k p))) ≤
      Real.exp ((l.countP (fun i => i<k):ℕ)*t^2) := by
  induction l generalizing x with
  | nil => simp [avg,count,expected]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    let v := fun (b : Bool) => (if i<k ∧ b=true then (1:ℝ) else 0) - (if i<k then p i else 0)
    let bound := Real.exp ((l.countP (fun j => j<k):ℕ)*t^2)
    have hb (b : Bool) : avg p l (Function.update x i b)
        (fun y => Real.exp (t*(count (i::l) k y-expected (i::l) k p))) ≤ Real.exp (t*v b)*bound := by
      rw [restrict p l i b _ hi (Function.update_self ..) _
        (fun y => Real.exp (t*v b)*Real.exp (t*(count l k y-expected l k p))) (by
          intro y hy; rw [←Real.exp_add]; congr 1
          simp only [count,expected,List.map_cons,List.sum_cons,hy,v]; ring),scale]
      exact mul_le_mul_of_nonneg_left (ih hl _) (Real.exp_pos _).le
    have h := TestingLower.mix_mono (hp i).1 (hp i).2 (hb false) (hb true)
    simp only [avg]
    apply h.trans
    by_cases hk : i<k
    · have hq := small_moment (hp i).1 (hp i).2 ht
      have hb' := mul_le_mul_of_nonneg_right hq (show 0 ≤ bound from (Real.exp_pos _).le)
      simp only [List.countP_cons,decide_eq_true hk,↓reduceIte,Nat.cast_add,Nat.cast_one]
      rw [add_mul,one_mul,Real.exp_add]
      simpa [v,hk,bound,mix,add_mul,mul_assoc,mul_comm,mul_left_comm] using hb'
    · simp [v,hk,bound,mix,sub_mul]

/-- One-sided concentration for either sign of the deviation. The exponent
uses the prefix length, even when the remaining universe is much larger. -/
theorem signed_tail (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (l : List ℕ) (hn : l.Nodup) (k : ℕ) {t : ℝ} (ht : |t| ≤ 1) (x : Bits) :
    let b : ℝ := (l.countP (fun i => i<k):ℕ)*t^2
    avg p l x (fun y => if 2*b ≤ t*(count l k y-expected l k p) then 1 else 0) ≤ Real.exp (-b) := by
  let b : ℝ := (l.countP (fun i => i<k):ℕ)*t^2
  have hh (y : Bits) : (if 2*b ≤ t*(count l k y-expected l k p) then (1:ℝ) else 0) ≤
      Real.exp (-(2*b))*Real.exp (t*(count l k y-expected l k p)) := by
    rw [←Real.exp_add]; split
    · apply Real.one_le_exp_iff.mpr; linarith
    · exact (Real.exp_pos _).le
  have h := mono p hp l x _ _ hh
  rw [scale] at h
  have he := mul_le_mul_of_nonneg_left (centered_moment p hp l hn k ht x) (Real.exp_pos (-(2*b))).le
  change _ ≤ Real.exp (-(2*b))*Real.exp b at he
  rw [←Real.exp_add,show -(2*b)+b = -b by ring] at he
  exact h.trans he

end
end SqrtProduct
