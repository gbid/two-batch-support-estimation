import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace TestingLower

noncomputable section

abbrev mix (w x y : ℝ) := (1-w)*x + w*y

def binaryKL (p q : ℝ) := mix p (Real.log ((1-p)/(1-q))) (Real.log (p/q))

theorem mix_mono {p x y a b : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : x ≤ a) (hy : y ≤ b) : mix p x y ≤ mix p a b := by
  exact add_le_add (mul_le_mul_of_nonneg_left hx (by linarith)) (mul_le_mul_of_nonneg_left hy hp)

theorem mix_pos {w x y : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < mix w x y := by
  rcases eq_or_lt_of_le hw with hw|hw
  · simp [←hw, mix, hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.le) (mul_pos hw hy)

theorem log_mix {w x y : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    mix w (Real.log x) (Real.log y) ≤ Real.log (mix w x y) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx hy (show 0 ≤ 1-w by linarith) hw (by ring)
  simpa [smul_eq_mul, mix] using h

theorem change_bias {p q x y : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hy : 0 < y) :
    mix p (Real.log x) (Real.log y) ≤ Real.log (mix q x y) + binaryKL p q := by
  have hp' : 0 < 1-p := by linarith
  have hq' : 0 < 1-q := by linarith
  have h := log_mix hp.le hp1.le (mul_pos (div_pos hq' hp') hx) (mul_pos (div_pos hq hp) hy)
  have he : mix p (((1-q)/(1-p))*x) ((q/p)*y) = mix q x y := by
    unfold mix; field_simp
  rw [he, Real.log_mul (ne_of_gt (div_pos hq' hp')) hx.ne',
    Real.log_mul (ne_of_gt (div_pos hq hp)) hy.ne', Real.log_div hq'.ne' hp'.ne',
    Real.log_div hq.ne' hp.ne'] at h
  simp only [binaryKL, mix, Real.log_div hp'.ne' hq'.ne', Real.log_div hp.ne' hq.ne'] at *
  linarith

/-- `coin` is independent public/private randomization. `read` is a fresh
Bernoulli input bit and carries the guessed value paid for by a query. -/
inductive Tree where
  | leaf (low : Bool) (queryCost : Nat)
  | coin (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (zero one : Tree)
  | read (index : Nat) (guess : Bool) (zero one : Tree)

def expect (p : ℝ) (f : Bool → Nat → ℝ) : Tree → ℝ
  | .leaf b k => f b k
  | .coin w _ _ z o => mix w (expect p f z) (expect p f o)
  | .read _ _ z o => mix p (expect p f z) (expect p f o)

def reads (p : ℝ) : Tree → ℝ
  | .leaf _ _ => 0
  | .coin w _ _ z o => mix w (reads p z) (reads p o)
  | .read _ _ z o => 1 + mix p (reads p z) (reads p o)

theorem expect_pos (t : Tree) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {f : Bool → Nat → ℝ}
    (hf : ∀ b k, 0 < f b k) : 0 < expect p f t := by
  induction t with
  | leaf b k => exact hf b k
  | coin w hw hw1 z o iz io => exact mix_pos hw hw1 iz io
  | read _ b z o iz io => exact mix_pos hp hp1 iz io

/-- Adaptive variational information bound with independent random choices. -/
theorem variational (t : Tree) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) {f : Bool → Nat → ℝ} (hf : ∀ b k, 0 < f b k) :
    expect p (fun b k => Real.log (f b k)) t ≤
      Real.log (expect q f t) + reads p t * binaryKL p q := by
  induction t with
  | leaf => simp [expect, reads]
  | coin w hw hw1 z o iz io =>
    have h := mix_mono hw hw1 iz io
    have hl := log_mix hw hw1 (expect_pos z hq.le hq1.le hf) (expect_pos o hq.le hq1.le hf)
    simp only [expect, reads, mix] at *; linarith
  | read _ b z o iz io =>
    have h := mix_mono hp.le hp1.le iz io
    have hl := change_bias hp hp1 hq hq1 (expect_pos z hq.le hq1.le hf) (expect_pos o hq.le hq1.le hf)
    simp only [expect, reads, mix] at *; linarith

/-- The accounting condition uses the actual query count at each leaf. -/
def WithinCost : Tree → Nat → Prop
  | .leaf _ q, k => k ≤ q
  | .coin _ _ _ z o, k => WithinCost z k ∧ WithinCost o k
  | .read _ b z o, k => WithinCost z (k + (if b then 0 else 1)) ∧
      WithinCost o (k + (if b then 1 else 0))

theorem paid_reads (t : Tree) {p c : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : c ≤ 1-p)
    (hc1 : c ≤ p) {k : Nat} (h : WithinCost t k) :
    (k : ℝ) + c * reads p t ≤ expect p (fun _ q => (q : ℝ)) t := by
  induction t generalizing k with
  | leaf b q => exact_mod_cast (show (k : ℝ) + c*0 ≤ (q : ℝ) by simp; exact_mod_cast h)
  | coin w hw hw1 z o iz io =>
    have hh := mix_mono hw hw1 (iz h.1) (io h.2)
    simp only [expect, reads, mix] at *; linarith
  | read _ b z o iz io =>
    have hh := mix_mono hp hp1 (iz h.1) (io h.2)
    cases b <;> simp [expect, reads, mix] at * <;> linarith

def probLow (p : ℝ) (t : Tree) := expect p (fun b _ => if b then 1 else 0) t

private theorem affine_expect (t : Tree) (p a b : ℝ) :
    expect p (fun flag _ => if flag then a else b) t = b + (a-b)*probLow p t := by
  induction t with
  | leaf flag k => cases flag <;> simp [expect, probLow]
  | coin w hw hw1 z o iz io => simp only [probLow, expect, mix] at *; rw [iz, io]; ring
  | read _ fl z o iz io => simp only [probLow, expect, mix] at *; rw [iz, io]; ring

/-- High-confidence testing requires both many fresh reads and sufficient
expected oracle cost. The event marked `low` distinguishes the hypotheses. -/
theorem testing_cost (t : Tree) {p q c b : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hc0 : c ≤ 1-p) (hc1 : c ≤ p)
    (hb : 0 < b) (hb1 : b ≤ 1) (hpaid : WithinCost t 0)
    (hlo : 1-b ≤ probLow p t) (hhi : probLow q t ≤ b) (hkl : 0 ≤ binaryKL p q) :
    c * ((1-b)*Real.log (1/b) - Real.log 2) ≤
      expect p (fun _ k => (k : ℝ)) t * binaryKL p q := by
  let f : Bool → Nat → ℝ := fun flag _ => if flag then 1/b else 1
  have hf : ∀ flag k, 0 < f flag k := by intro flag k; cases flag <;> simp [f, hb]
  have hv := variational t hp hp1 hq hq1 hf
  have he : expect q f t = 1 + (1/b-1)*probLow q t := affine_expect t q _ _
  have hf' : (fun flag k => Real.log (f flag k)) =
      (fun (flag : Bool) (_ : Nat) => if flag then Real.log (1/b) else 0) := by
    funext flag k; cases flag <;> simp [f]
  rw [hf', affine_expect, sub_zero, zero_add] at hv
  have hdiv : 1 ≤ 1/b := (le_div_iff₀ hb).2 (by linarith)
  have hm := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hdiv)
  have hmax : expect q f t ≤ 2 := by rw [he]; calc
    _ ≤ 1 + (1/b-1)*b := by linarith
    _ ≤ 2 := by field_simp; nlinarith
  have hlog := Real.log_le_log (expect_pos t hq.le hq1.le hf) hmax
  have hlow := mul_le_mul_of_nonneg_right hlo (Real.log_nonneg hdiv)
  have hcost := paid_reads t hp.le hp1.le hc0 hc1 hpaid
  simp only [Nat.cast_zero, zero_add] at hcost
  calc
    _ ≤ c * (reads p t * binaryKL p q) := by apply mul_le_mul_of_nonneg_left _ hc.le; linarith
    _ = (c * reads p t) * binaryKL p q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost hkl

/-- A simulator for a single oracle call. At each fresh probe, one outcome
finishes the call. A different outcome may also finish, through `returnValue`.
Previously cached values require no fresh probe in this description. -/
inductive ShortCircuit (α : Type) where
  | returnValue (output : α)
  | choose (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (zero one : ShortCircuit α)
  | probe (index : Nat) (guess : Bool) (ifHit : α) (ifMiss : ShortCircuit α)

def plug {α : Type} (next : α → Tree) : ShortCircuit α → Tree
  | .returnValue a => next a
  | .choose w hw hw1 z o => .coin w hw hw1 (plug next z) (plug next o)
  | .probe i false a rest => .read i false (next a) (plug next rest)
  | .probe i true a rest => .read i true (plug next rest) (next a)

theorem within_mono (t : Tree) {i j : Nat} (hij : i ≤ j) (h : WithinCost t j) : WithinCost t i := by
  induction t generalizing i j with
  | leaf => exact Nat.le_trans hij h
  | coin _ _ _ _ _ iz io => exact ⟨iz hij h.1, io hij h.2⟩
  | read _ _ _ _ iz io => exact ⟨iz (Nat.add_le_add_right hij _) h.1, io (Nat.add_le_add_right hij _) h.2⟩

/-- Every short-circuit simulation costs at most one match, even when its
continuation, future query choices, and stopping time depend on the result. -/
theorem one_query_pays {α : Type} (query : ShortCircuit α) (next : α → Tree) (k : Nat)
    (h : ∀ a, WithinCost (next a) (k+1)) : WithinCost (plug next query) k := by
  induction query with
  | returnValue a => exact within_mono _ (Nat.le_succ k) (h a)
  | choose _ _ _ _ _ iz io => exact ⟨iz, io⟩
  | probe _ flag a s ih => cases flag <;> simp [plug, WithinCost, h a, ih]

private theorem cost_nonneg (t : Tree) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ expect p (fun _ k => (k : ℝ)) t := by
  induction t with
  | leaf => simp [expect]
  | coin w hw hw1 z o iz io => exact add_nonneg (mul_nonneg (by linarith) iz) (mul_nonneg hw io)
  | read _ b z o iz io => exact add_nonneg (mul_nonneg (by linarith) iz) (mul_nonneg hp io)

/-- An explicit precision-sensitive lower bound, including randomized choices
and stopping costs. `b` is each hypothesis-test error probability. -/
theorem precision_cost (t : Tree) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/32)
    (hb : 0 < b) (hb1 : b ≤ 1) (hpaid : WithinCost t 0)
    (hlo : 1-b ≤ probLow (1/2-4*ε) t) (hhi : probLow (1/2+4*ε) t ≤ b) :
    (3/8) * ((1-b)*Real.log (1/b) - Real.log 2) ≤
      expect (1/2-4*ε) (fun _ k => (k : ℝ)) t * (172*ε^2) := by
  let p : ℝ := 1/2-4*ε
  let q : ℝ := 1/2+4*ε
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hsym : 1-p = q := by dsimp [p,q]; ring
  have hsym' : 1-q = p := by dsimp [p,q]; ring
  have hd : q-p = 8*ε := by dsimp [p,q]; ring
  have hdiv : 1 ≤ q/p := (le_div_iff₀ hp).2 (by linarith)
  have he : binaryKL p q = (8*ε)*Real.log (q/p) := by
    simp only [binaryKL, mix, hsym, hsym', Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    rw [←hd]; ring
  have hkl0 : 0 ≤ binaryKL p q := by rw [he]; positivity [Real.log_nonneg hdiv]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hgap : q/p-1 ≤ (64/3)*ε := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp]; dsimp [p,q]; nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hkl1 : binaryKL p q ≤ 172*ε^2 := by
    rw [he]; nlinarith [mul_le_mul_of_nonneg_left (hlog.trans hgap) (show 0 ≤ 8*ε by positivity), sq_nonneg ε]
  have hc := testing_cost t hp hp1 hq hq1 (show (0:ℝ) < 3/8 by norm_num)
    (by dsimp [p]; linarith) (by dsimp [p]; linarith) hb hb1 hpaid hlo hhi hkl0
  exact hc.trans (mul_le_mul_of_nonneg_left hkl1 (cost_nonneg t hp.le hp1.le))

/-- A fully adaptive strategy consisting of short-circuit oracle calls. Query
replies may have arbitrary finite or infinite types and can contain the cached
information used internally by the simulation. -/
inductive Strategy : Type 1 where
  | halt (low : Bool)
  | choose (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (zero one : Strategy)
  | ask {α : Type} (query : ShortCircuit α) (next : α → Strategy)

def compile (s : Strategy) (paid : Nat) : Tree :=
  match s with
  | .halt b => .leaf b paid
  | .choose w hw hw1 z o => .coin w hw hw1 (compile z paid) (compile o paid)
  | .ask query next => plug (fun a => compile (next a) (paid+1)) query

theorem compiled_within (s : Strategy) (paid : Nat) : WithinCost (compile s paid) paid := by
  induction s generalizing paid with
  | halt b => exact Nat.le_refl _
  | choose _ _ _ _ _ iz io => exact ⟨iz _, io _⟩
  | ask query next ih => exact one_query_pays query _ paid (fun a => ih a _)

/-- The expected cost lower bound for any adaptive protocol formed from the
simulators described above. No separate reveal-budget hypothesis is assumed. -/
theorem strategy_precision (s : Strategy) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/32)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hlo : 1-b ≤ probLow (1/2-4*ε) (compile s 0))
    (hhi : probLow (1/2+4*ε) (compile s 0) ≤ b) :
    (3/8) * ((1-b)*Real.log (1/b) - Real.log 2) ≤
      expect (1/2-4*ε) (fun _ k => (k : ℝ)) (compile s 0) * (172*ε^2) :=
  precision_cost _ hε hε1 hb hb1 (compiled_within s 0) hlo hhi

abbrev Bits := Nat → Bool
abbrev Cache := Nat → Option Bool
abbrev Label := Nat × Bool
abbrev Ticket := Nat × Bool
abbrev Reply := Option (Label × Nat)

def update (c : Cache) (i : Nat) (b : Bool) : Cache := fun j => if j = i then some b else c j

def Consistent (x : Bits) (c : Cache) := ∀ j b, c j = some b → x j = b

private theorem consistent_update {x : Bits} {c : Cache} (h : Consistent x c) (i : Nat) :
    Consistent x (update c i (x i)) := by
  intro j b hj
  by_cases he : j = i
  · subst j; simpa [update] using hj
  · exact h j b (by simpa [update, he] using hj)

/-- The extra argument fixes independent choices. The two concrete simulators
below use an externally fixed ticket order and have no `choose` nodes. -/
def fixedRun {α : Type} (x : Bits) (coin : Bool) : ShortCircuit α → α
  | .returnValue a => a
  | .choose _ _ _ z o => if coin then fixedRun x coin o else fixedRun x coin z
  | .probe i g a rest => if x i = g then a else fixedRun x coin rest

def landed (i : Nat) (flex b : Bool) : Label := (i, flex && b)

def record (i : Nat) (flex b : Bool) : Reply := some (landed i flex b, if b then 1 else 2)

/-- The exact fixed-input answer for this particular ticket permutation. -/
def directTickets (x : Bits) (s : Label → Bool) : List Ticket → Reply
  | [] => none
  | (i, flex) :: rest => if s (landed i flex (x i)) then record i flex (x i) else directTickets x s rest

/-- The output carries the updated cache back to the adaptive continuation. -/
def ticketQuery (s : Label → Bool) : List Ticket → Cache → ShortCircuit (Reply × Cache)
  | [], c => .returnValue (none,c)
  | (i,flex)::rest, c =>
    match c i with
    | some b => if s (landed i flex b) then .returnValue (record i flex b,c) else ticketQuery s rest c
    | none =>
      let hit := fun b => (record i flex b, update c i b)
      match s (landed i flex false), s (landed i flex true) with
      | false, false => ticketQuery s rest c
      | true, true => .probe i true (hit true) (.returnValue (hit false))
      | false, true => .probe i true (hit true) (ticketQuery s rest (update c i false))
      | true, false => .probe i false (hit false) (ticketQuery s rest (update c i true))

/-- Correct for arbitrary inputs, query sets, order lists, and consistent caches. -/
theorem ticketQuery_correct (x : Bits) (s : Label → Bool) (order : List Ticket) (c : Cache)
    (hc : Consistent x c) (coin : Bool) :
    (fixedRun x coin (ticketQuery s order c)).1 = directTickets x s order ∧
    Consistent x (fixedRun x coin (ticketQuery s order c)).2 := by
  induction order generalizing c with
  | nil => exact ⟨rfl,hc⟩
  | cons t rest ih =>
    obtain ⟨i,flex⟩ := t
    cases hci : c i with
    | some b =>
      have hx := hc i b hci
      cases hs : s (landed i flex b) <;> simp [ticketQuery,directTickets,fixedRun,hci,hx,hs,hc,ih c hc]
    | none =>
      have hu := consistent_update hc i
      cases hx : x i <;> cases h0 : s (landed i flex false) <;> cases h1 : s (landed i flex true) <;>
        simp [hx] at hu <;>
        simp [ticketQuery,directTickets,fixedRun,hci,hx,h0,h1,hu,ih c hc,ih _ hu]

def directOR (x : Bits) (pool : List Nat) := pool.any x

def orQuery : List Nat → Cache → ShortCircuit (Bool × Cache)
  | [],c => .returnValue (false,c)
  | i::rest,c => match c i with
    | some true => .returnValue (true,c)
    | some false => orQuery rest c
    | none => .probe i true (true,update c i true) (orQuery rest (update c i false))

theorem orQuery_correct (x : Bits) (pool : List Nat) (c : Cache)
    (hc : Consistent x c) (coin : Bool) :
    (fixedRun x coin (orQuery pool c)).1 = directOR x pool ∧
    Consistent x (fixedRun x coin (orQuery pool c)).2 := by
  induction pool generalizing c with
  | nil => exact ⟨rfl,hc⟩
  | cons i rest ih =>
    cases hci : c i with
    | some b =>
      have hx := hc i b hci
      cases b <;> simp [orQuery,directOR,fixedRun,hci,hx,hc,ih c hc] at *
    | none =>
      have hu := consistent_update hc i
      cases hx : x i <;> simp [hx] at hu <;> simp [orQuery,directOR,fixedRun,hci,hx,hu,ih _ hu] at *

/-- Independent fixed bits are chosen once at the start; this evaluates a
payoff under that finite product distribution. -/
def productAverage (p : ℝ) : List Nat → Bits → (Bits → ℝ) → ℝ
  | [], x, f => f x
  | i::rest, x, f => mix p (productAverage p rest (Function.update x i false) f)
      (productAverage p rest (Function.update x i true) f)

private theorem product_perm (p : ℝ) {a b : List Nat} (h : a.Perm b) (x : Bits) (f : Bits → ℝ) :
    productAverage p a x f = productAverage p b x f := by
  induction h generalizing x with
  | nil => rfl
  | cons i _ ih => simp only [productAverage, ih]
  | swap i j rest =>
    by_cases hij : i = j
    · subst j; rfl
    · simp only [productAverage, mix]
      simp_rw [Function.update_comm hij]
      ring
  | trans _ _ i1 i2 => exact (i1 x).trans (i2 x)

private theorem product_mix (p w : ℝ) (l : List Nat) (x : Bits) (f g : Bits → ℝ) :
    productAverage p l x (fun y => mix w (f y) (g y)) =
      mix w (productAverage p l x f) (productAverage p l x g) := by
  induction l generalizing x with
  | nil => rfl
  | cons i rest ih => simp only [productAverage, ih, mix]; ring

private theorem product_const (p : ℝ) (l : List Nat) (x : Bits) (z : ℝ) :
    productAverage p l x (fun _ => z) = z := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [productAverage, ih, mix]; ring

private theorem product_restrict (p : ℝ) (l : List Nat) (i : Nat) (b : Bool) (x : Bits)
    (hi : i ∉ l) (hx : x i = b) (f g : Bits → ℝ) (hfg : ∀ y, y i = b → f y = g y) :
    productAverage p l x f = productAverage p l x g := by
  induction l generalizing x with
  | nil => exact hfg x hx
  | cons j l ih =>
    have hij : i ≠ j := by intro he; simp [he] at hi
    have hil : i ∉ l := by simp_all
    simp only [productAverage]
    rw [ih _ hil (by simpa [Function.update_of_ne hij] using hx),
        ih _ hil (by simpa [Function.update_of_ne hij] using hx)]

/-- Evaluate the actual bit at each named read, leaving only independent
coin choices randomized. -/
def actualExpect (x : Bits) (f : Bool → Nat → ℝ) : Tree → ℝ
  | .leaf b k => f b k
  | .coin w _ _ z o => mix w (actualExpect x f z) (actualExpect x f o)
  | .read i _ z o => if x i then actualExpect x f o else actualExpect x f z

def Fresh : Tree → List Nat → Prop
  | .leaf _ _, _ => True
  | .coin _ _ _ z o, l => Fresh z l ∧ Fresh o l
  | .read i _ z o, l => i ∈ l ∧ Fresh z (l.erase i) ∧ Fresh o (l.erase i)

/-- Deferred decisions for an arbitrary adaptive tree that never reads a bit
twice. Sampling all named bits before execution agrees exactly with generating
a fresh Bernoulli answer on demand at each reached read node. -/
theorem deferred_decisions (t : Tree) (p : ℝ) (f : Bool → Nat → ℝ) (l : List Nat)
    (hl : l.Nodup) (h : Fresh t l) (x : Bits) :
    productAverage p l x (fun y => actualExpect y f t) = expect p f t := by
  induction t generalizing l x with
  | leaf b k => exact product_const p l x _
  | coin w hw hw1 z o iz io =>
    simp only [actualExpect,expect]; rw [product_mix,iz _ hl h.1,io _ hl h.2]
  | read i guess z o iz io =>
    obtain ⟨hi,hz,ho⟩ := h
    have hni : i ∉ l.erase i := hl.not_mem_erase
    have hnd := hl.erase i
    rw [product_perm p (List.perm_cons_erase hi)]
    simp only [productAverage,expect]
    rw [product_restrict p (l.erase i) i false _ hni (Function.update_self ..) _
        (fun y => actualExpect y f z) (by intro y hy; simp [actualExpect,hy]),
        product_restrict p (l.erase i) i true _ hni (Function.update_self ..) _
        (fun y => actualExpect y f o) (by intro y hy; simp [actualExpect,hy]), iz _ hnd hz, io _ hnd ho]

/-- `free` is exactly the as-yet-unread part of the finite input. -/
def Available (m : Nat) (c : Cache) (free : List Nat) := ∀ j, j ∈ free ↔ j < m ∧ c j = none

private theorem available_update {m : Nat} {c : Cache} {free : List Nat} (ha : Available m c free)
    (hn : free.Nodup) (i : Nat) (b : Bool) : Available m (update c i b) (free.erase i) := by
  intro j
  by_cases he : j = i
  · subst j; simp [update, hn.not_mem_erase]
  · simp [List.mem_erase_of_ne he, update,he,ha j]

private theorem or_fresh (m : Nat) (pool : List Nat) (bounded : ∀ i ∈ pool, i < m)
    (next : Bool × Cache → Tree)
    (hnxt : ∀ a l, l.Nodup → Available m a.2 l → Fresh (next a) l)
    (c : Cache) (l : List Nat) (hn : l.Nodup) (ha : Available m c l) :
    Fresh (plug next (orQuery pool c)) l := by
  induction pool generalizing c l with
  | nil => exact hnxt _ _ hn ha
  | cons i rest ih =>
    have hb : ∀ j ∈ rest, j < m := fun j hj => bounded j (by simp [hj])
    cases hc : c i with
    | some b => cases b <;> simp only [orQuery,hc,plug] <;> first | exact hnxt _ _ hn ha | exact ih hb _ _ hn ha
    | none =>
      have hi := (ha i).2 ⟨bounded i (by simp),hc⟩
      simp only [orQuery,hc,plug,Fresh]
      exact ⟨hi, ih hb _ _ (hn.erase i) (available_update ha hn _ _),
              hnxt _ _ (hn.erase i) (available_update ha hn _ _)⟩

private theorem tickets_fresh (m : Nat) (s : Label → Bool) (order : List Ticket)
    (bounded : ∀ t ∈ order, t.1 < m) (next : Reply × Cache → Tree)
    (hnxt : ∀ a l, l.Nodup → Available m a.2 l → Fresh (next a) l)
    (c : Cache) (l : List Nat) (hn : l.Nodup) (ha : Available m c l) :
    Fresh (plug next (ticketQuery s order c)) l := by
  induction order generalizing c l with
  | nil => exact hnxt _ _ hn ha
  | cons t rest ih =>
    obtain ⟨i,flex⟩ := t
    have hb : ∀ j ∈ rest, j.1 < m := fun j hj => bounded j (by simp [hj])
    cases hc : c i with
    | some b =>
      cases hs : s (landed i flex b) <;> simp only [ticketQuery,hc,hs,Bool.false_eq_true,↓reduceIte,plug] <;>
        first | exact hnxt _ _ hn ha | exact ih hb _ _ hn ha
    | none =>
      have hi := (ha i).2 ⟨bounded (i,flex) (by simp),hc⟩
      cases h0 : s (landed i flex false) <;> cases h1 : s (landed i flex true) <;>
        simp only [ticketQuery,hc,h0,h1,plug,Fresh,hi,true_and] <;>
        first | exact ih hb _ _ hn ha | constructor <;>
          first | exact hnxt _ _ (hn.erase i) (available_update ha hn _ _)
                | exact ih hb _ _ (hn.erase i) (available_update ha hn _ _)

def NoCoins {α : Type} : ShortCircuit α → Prop
  | .returnValue _ => True
  | .choose .. => False
  | .probe _ _ _ rest => NoCoins rest

private theorem actual_plug {α : Type} (q : ShortCircuit α) (next : α → Tree) (x : Bits)
    (f : Bool → Nat → ℝ) (h : NoCoins q) :
    actualExpect x f (plug next q) = actualExpect x f (next (fixedRun x false q)) := by
  induction q with
  | returnValue a => rfl
  | choose => exact False.elim h
  | probe i g a r ih => cases g <;> cases hx : x i <;> simp [plug,actualExpect,fixedRun,hx,ih h]

private theorem or_noCoins (pool : List Nat) (c : Cache) : NoCoins (orQuery pool c) := by
  induction pool generalizing c with
  | nil => trivial
  | cons i rest ih =>
    cases hc : c i with
    | none => exact (by simpa [orQuery,hc,NoCoins] using ih (update c i false))
    | some b => cases b <;> simp [orQuery,hc,NoCoins,ih]

private theorem tickets_noCoins (order : List Ticket) (c : Cache) (s : Label → Bool) :
    NoCoins (ticketQuery s order c) := by
  induction order generalizing c with
  | nil => trivial
  | cons t rest ih =>
    obtain ⟨i,flex⟩ := t
    cases hc : c i with
    | some b => cases hs : s (landed i flex b) <;> simp [ticketQuery,hc,hs,NoCoins,ih]
    | none => cases h0 : s (landed i flex false) <;> cases h1 : s (landed i flex true) <;>
                simp [ticketQuery,hc,h0,h1,NoCoins,ih]

/-- Oracle programs operate on m unknown blocks. A fresh uniform ticket
order is a particular mixture of the fixed orders permitted here. -/
inductive Oracle (m : Nat) where
  | halt (low : Bool)
  | choose (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (zero one : Oracle m)
  | pool (items : List Nat) (bounded : ∀ i ∈ items, i < m) (next : Bool → Oracle m)
  | tickets (order : List Ticket) (bounded : ∀ t ∈ order, t.1 < m) (s : Label → Bool)
      (next : Reply → Oracle m)

def simulate {m : Nat} (a : Oracle m) (c : Cache) (paid : Nat) : Tree :=
  match a with
  | .halt b => .leaf b paid
  | .choose w hw hw1 z o => .coin w hw hw1 (simulate z c paid) (simulate o c paid)
  | .pool pool _ next => plug (fun r => simulate (next r.1) r.2 (paid+1)) (orQuery pool c)
  | .tickets order _ s next => plug (fun r => simulate (next r.1) r.2 (paid+1)) (ticketQuery s order c)

def oracleExpect {m : Nat} (a : Oracle m) (x : Bits) (f : Bool → Nat → ℝ) (paid : Nat) : ℝ :=
  match a with
  | .halt b => f b paid
  | .choose w _ _ z o => mix w (oracleExpect z x f paid) (oracleExpect o x f paid)
  | .pool pool _ next => oracleExpect (next (directOR x pool)) x f (paid+1)
  | .tickets order _ s next => oracleExpect (next (directTickets x s order)) x f (paid+1)

theorem simulate_correct {m : Nat} (a : Oracle m) (x : Bits) (c : Cache) (hc : Consistent x c)
    (f : Bool → Nat → ℝ) (paid : Nat) :
    actualExpect x f (simulate a c paid) = oracleExpect a x f paid := by
  induction a generalizing c paid with
  | halt b => rfl
  | choose w hw hw1 z o iz io => simp [simulate,actualExpect,oracleExpect,iz _ hc,io _ hc]
  | pool pool hb next ih =>
    rw [simulate,actual_plug _ _ _ _ (or_noCoins ..)]
    obtain ⟨hr,hh⟩ := orQuery_correct x pool c hc false
    rw [ih _ _ hh,hr,oracleExpect]
  | tickets order hb s next ih =>
    rw [simulate,actual_plug _ _ _ _ (tickets_noCoins ..)]
    obtain ⟨hr,hh⟩ := ticketQuery_correct x s order c hc false
    rw [ih _ _ hh,hr,oracleExpect]

theorem simulate_fresh {m : Nat} (a : Oracle m) (c : Cache) (l : List Nat) (hn : l.Nodup)
    (ha : Available m c l) (paid : Nat) : Fresh (simulate a c paid) l := by
  induction a generalizing c l paid with
  | halt => trivial
  | choose _ _ _ _ _ iz io => exact ⟨iz _ _ hn ha _, io _ _ hn ha _⟩
  | pool pool hb next ih => exact or_fresh _ _ hb _ (fun r l' hn' ha' => ih _ _ _ hn' ha' _) _ _ hn ha
  | tickets order hb s next ih => exact tickets_fresh _ _ _ hb _ (fun r l' hn' ha' => ih _ _ _ hn' ha' _) _ _ hn ha

theorem simulate_paid {m : Nat} (a : Oracle m) (c : Cache) (paid : Nat) : WithinCost (simulate a c paid) paid := by
  induction a generalizing c paid with
  | halt => exact Nat.le_refl _
  | choose _ _ _ _ _ iz io => exact ⟨iz _ _, io _ _⟩
  | pool pool hb next ih => exact one_query_pays _ _ _ (fun r => ih _ _ _)
  | tickets order hb s next ih => exact one_query_pays _ _ _ (fun r => ih _ _ _)

/-- The probability and cost semantics are now relative to a genuine product
prior on fixed input bits, with the direct (uncached) oracle semantics. -/
def priorExpect {m : Nat} (a : Oracle m) (p : ℝ) (f : Bool → Nat → ℝ) :=
  productAverage p (List.range m) (fun _ => false) (fun x => oracleExpect a x f 0)

private theorem prior_eq {m : Nat} (a : Oracle m) (p : ℝ) (f : Bool → Nat → ℝ) :
    priorExpect a p f = expect p f (simulate a (fun _ => none) 0) := by
  have h := deferred_decisions (simulate a (fun _ => none) 0) p f (List.range m)
    List.nodup_range (simulate_fresh a _ _ List.nodup_range (by intro j; simp) _) (fun _ => false)
  have he (y : Bits) : actualExpect y f (simulate a (fun _ => none) 0) = oracleExpect a y f 0 :=
    simulate_correct a y (fun _ => none) (by intro j b hj; cases hj) f 0
  simpa only [priorExpect,he] using h

/-- Verified lower bound for adaptive OR/ticket-query protocols on the
explicit independent-bit input families, assuming their two testing errors. -/
theorem oracle_precision {m : Nat} (a : Oracle m) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/32)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hlo : 1-b ≤ priorExpect a (1/2-4*ε) (fun flag _ => if flag then 1 else 0))
    (hhi : priorExpect a (1/2+4*ε) (fun flag _ => if flag then 1 else 0) ≤ b) :
    (3/8) * ((1-b)*Real.log (1/b) - Real.log 2) ≤
      priorExpect a (1/2-4*ε) (fun _ k => (k : ℝ)) * (172*ε^2) := by
  rw [prior_eq] at hlo hhi ⊢
  exact precision_cost _ hε hε1 hb hb1 (simulate_paid ..) hlo hhi

def countBits (w : Bool) : List Nat → Bits → Nat
  | [],_ => 0
  | i::l,x => (if x i = w then 1 else 0) + countBits w l x

private theorem countBits_le (w : Bool) (l : List Nat) (x : Bits) : countBits w l x ≤ l.length := by
  induction l with
  | nil => simp [countBits]
  | cons i l ih => simp only [countBits,List.length_cons]; split <;> omega

private theorem countBits_sum (l : List Nat) (x : Bits) :
    countBits false l x + countBits true l x = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : x i <;> simp [countBits,h] <;> omega

private theorem product_scale (p w : ℝ) (l : List Nat) (x : Bits) (f : Bits → ℝ) :
    productAverage p l x (fun y => w*f y) = w * productAverage p l x f := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [productAverage, ih, mix]; ring

private theorem product_le (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (l : List Nat) (x : Bits)
    (f g : Bits → ℝ) (hfg : ∀ y, f y ≤ g y) :
    productAverage p l x f ≤ productAverage p l x g := by
  induction l generalizing x with
  | nil => exact hfg x
  | cons i l ih => exact mix_mono hp hp1 (ih _) (ih _)

private theorem exp_moment (w : Bool) (p t : ℝ) (l : List Nat) (hn : l.Nodup) (x : Bits) :
    productAverage p l x (fun y => Real.exp (t*(countBits w l y : ℝ))) =
      (1 + (if w then p else 1-p)*(Real.exp t-1))^l.length := by
  induction l generalizing x with
  | nil => simp [productAverage,countBits]
  | cons i l ih =>
    have hni := (List.nodup_cons.mp hn).1
    have hl := (List.nodup_cons.mp hn).2
    have he (b : Bool) : productAverage p l (Function.update x i b)
        (fun y => Real.exp (t*(countBits w (i::l) y : ℝ))) =
        (if b = w then Real.exp t else 1)*(1 + (if w then p else 1-p)*(Real.exp t-1))^l.length := by
      rw [product_restrict p l i b _ hni (Function.update_self ..) _
        (fun y => (if b = w then Real.exp t else 1)*Real.exp (t*(countBits w l y : ℝ)))
        (by intro y hy; by_cases h : b = w <;> simp [countBits,hy,h,mul_add,Real.exp_add]), product_scale,ih hl]
    rw [productAverage, he, he, List.length_cons, pow_succ]
    cases w <;> simp [mix] <;> ring

/-- A Chernoff bound derived directly for the finite product prior over
fixed bits, so it uses the same semantics as `oracle_precision`. -/
theorem product_tail (w : Bool) {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (ht1 : t ≤ 1) (l : List Nat) (hn : l.Nodup) (x : Bits) :
    productAverage p l x (fun y => if ((if w then p else 1-p) + 2*t)*l.length ≤ countBits w l y then 1 else 0) ≤
      Real.exp (-(l.length:ℝ)*t^2) := by
  let r := if w then p else 1-p
  have hr : 0 ≤ r := by cases w <;> simp [r] <;> linarith
  have hr1 : r ≤ 1 := by cases w <;> simp [r] <;> linarith
  let cutoff := (r+2*t)*(l.length:ℝ)
  change productAverage p l x (fun y => if cutoff ≤ countBits w l y then 1 else 0) ≤ _
  have he (y : Bits) : (if cutoff ≤ (countBits w l y : ℝ) then (1:ℝ) else 0) ≤
      Real.exp (-t*cutoff)*Real.exp (t*(countBits w l y : ℝ)) := by
    rw [←Real.exp_add]; split
    · apply Real.one_le_exp_iff.mpr; nlinarith [mul_le_mul_of_nonneg_left ‹_› ht.le]
    · exact (Real.exp_pos _).le
  have h := product_le p hp hp1 l x _ _ he
  rw [product_scale,exp_moment w p t l hn] at h
  have hx := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := t) (by simpa [abs_of_pos ht] using ht1))
  have hbase : 1 + r*(Real.exp t-1) ≤ Real.exp (r*t+t^2) := by
    have hh := Real.add_one_le_exp (r*t+t^2)
    nlinarith [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_right hr1 (sq_nonneg t)]
  have hnon : 0 ≤ 1 + r*(Real.exp t-1) := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))]
  change _ ≤ Real.exp (-t*cutoff)*(1+r*(Real.exp t-1))^l.length at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hbase l.length) (Real.exp_pos _).le).trans ?_)
  rw [←Real.exp_nat_mul,←Real.exp_add]; apply le_of_eq; congr 1; dsimp [cutoff]; ring

inductive Estimator (m : Nat) where
  | halt (estimate : ℝ)
  | choose (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (zero one : Estimator m)
  | pool (items : List Nat) (bounded : ∀ i ∈ items, i < m) (next : Bool → Estimator m)
  | tickets (order : List Ticket) (bounded : ∀ t ∈ order, t.1 < m) (s : Label → Bool)
      (next : Reply → Estimator m)

def decision {m : Nat} (a : Estimator m) (threshold : ℝ) : Oracle m :=
  match a with
  | .halt z => .halt (decide (z ≤ threshold))
  | .choose w hw hw1 z o => .choose w hw hw1 (decision z threshold) (decision o threshold)
  | .pool pool h next => .pool pool h (fun r => decision (next r) threshold)
  | .tickets order h s next => .tickets order h s (fun r => decision (next r) threshold)

def estimatorExpect {m : Nat} (a : Estimator m) (x : Bits) (f : ℝ → Nat → ℝ) (k : Nat) : ℝ :=
  match a with
  | .halt z => f z k
  | .choose w _ _ z o => mix w (estimatorExpect z x f k) (estimatorExpect o x f k)
  | .pool pool _ next => estimatorExpect (next (directOR x pool)) x f (k+1)
  | .tickets order _ s next => estimatorExpect (next (directTickets x s order)) x f (k+1)

private theorem decision_eval {m : Nat} (a : Estimator m) (threshold : ℝ) (x : Bits)
    (f : Bool → Nat → ℝ) (k : Nat) : oracleExpect (decision a threshold) x f k =
    estimatorExpect a x (fun z k => f (decide (z ≤ threshold)) k) k := by
  induction a generalizing k with
  | halt => rfl
  | choose _ _ _ _ _ iz io => simp [decision,oracleExpect,estimatorExpect,iz,io]
  | pool _ _ _ ih => simp [decision,oracleExpect,estimatorExpect,ih]
  | tickets _ _ _ _ ih => simp [decision,oracleExpect,estimatorExpect,ih]

private theorem estimator_mono {m : Nat} (a : Estimator m) (x : Bits) (f g : ℝ → Nat → ℝ)
    (hfg : ∀ z k, f z k ≤ g z k) (k : Nat) : estimatorExpect a x f k ≤ estimatorExpect a x g k := by
  induction a generalizing k with
  | halt z => exact hfg z k
  | choose _ hw hw1 _ _ iz io => exact mix_mono hw hw1 (iz _) (io _)
  | pool _ _ _ ih => exact ih _ _
  | tickets _ _ _ _ ih => exact ih _ _

private theorem estimator_const {m : Nat} (a : Estimator m) (x : Bits) (val : ℝ) (k : Nat) :
    estimatorExpect a x (fun _ _ => val) k = val := by
  induction a generalizing k with
  | halt => rfl
  | choose _ _ _ _ _ iz io => simp only [estimatorExpect,iz,io,mix]; ring
  | pool _ _ _ ih => exact ih _ _
  | tickets _ _ _ _ ih => exact ih _ _

private theorem product_shift (p w : ℝ) (l : List Nat) (x : Bits) (f : Bits → ℝ) :
    productAverage p l x (fun y => w+f y) = w + productAverage p l x f := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [productAverage, ih, mix]; ring

def shiftedCount (m : Nat) (shift : ℝ) (x : Bits) := shift + countBits true (List.range m) x

def errorIndicator (ε d z : ℝ) : ℝ := if |z-d| ≤ ε*d then 0 else 1

/-- `w = true` denotes the low-bias case (too many ones is the bad event).
`w = false` denotes the high-bias case (too many zeroes is the bad event). -/
private theorem bias_error {m : Nat} (a : Estimator m) (w : Bool) {ε δ shift : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1/32) (hδ : 0 ≤ δ) (hs : shift ≤ m)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m shift x) z) 0 ≤ δ) :
    priorExpect (decision a (shift+m/2)) (if w then 1/2-4*ε else 1/2+4*ε)
      (fun flag _ => if flag = w then 0 else 1) ≤ δ + Real.exp (-(m:ℝ)*ε^2) := by
  let p : ℝ := if w then 1/2-4*ε else 1/2+4*ε
  let cutoff : ℝ := (1/2-2*ε)*m
  have hp : 0 ≤ p := by cases w <;> simp [p] <;> linarith
  have hp1 : p ≤ 1 := by cases w <;> simp [p] <;> linarith
  have hpoint (x : Bits) :
      oracleExpect (decision a (shift+m/2)) x (fun flag _ => if flag = w then 0 else 1) 0 ≤
        δ + (if cutoff ≤ (countBits w (List.range m) x : ℝ) then 1 else 0) := by
    rw [decision_eval]
    by_cases hbad : cutoff ≤ (countBits w (List.range m) x : ℝ)
    · rw [ite_eq_left hbad]
      have hu := estimator_mono a x (fun z _ => (if decide (z ≤ shift+m/2) = w then 0 else 1 : ℝ))
        (fun _ _ => 1) (by intro z k; split <;> norm_num) 0
      rw [estimator_const] at hu; linarith
    · rw [ite_eq_right hbad, add_zero]
      refine (estimator_mono a x _ _ ?_ _).trans (accurate x)
      intro z k
      have hc : (countBits true (List.range m) x : ℝ) ≤ m := by exact_mod_cast (by simpa using countBits_le true (List.range m) x : _ ≤ m)
      have hh : (countBits false (List.range m) x : ℝ) + (countBits true (List.range m) x : ℝ) = m := by
        exact_mod_cast (by simpa using countBits_sum (List.range m) x : _ = m)
      have hdev : ε * shiftedCount m shift x ≤ ε * (2*m) := by
        apply mul_le_mul_of_nonneg_left _ hε.le; unfold shiftedCount; linarith
      by_cases good : |z-shiftedCount m shift x| ≤ ε * shiftedCount m shift x
      · have hab := abs_le.mp good
        have correct : decide (z ≤ shift + (m:ℝ)/2) = w := by
          cases w <;> simp only [cutoff] at hbad <;> simp only [shiftedCount] at hab hdev <;>
            simp <;> linarith
        simp [errorIndicator,good,correct]
      · simp only [errorIndicator,ite_eq_right good]; split <;> norm_num
  have hav := product_le p hp hp1 (List.range m) (fun _ => false) _ _ hpoint
  have htail := product_tail w hp hp1 (t:=ε) hε (by linarith) (List.range m) List.nodup_range (fun _ => false)
  have he : (if w then p else 1-p)+2*ε = 1/2-2*ε := by cases w <;> simp [p] <;> ring
  rw [he,List.length_range] at htail
  rw [product_shift] at hav
  exact hav.trans (by dsimp [cutoff]; linarith only [htail])

/-- Explicit lower bound stated in terms of accuracy of a numeric estimator
on every fixed input and the actual number of direct oracle calls it uses.
Choose shift=1 for nonempty OR counting, or shift=m for support size of the
two-ticket family. The allowed domain includes any mixture of fully adaptive
OR and ticket queries. External uniform ticket-order randomization is a
particular allowed mixture. -/
theorem estimation_precision_relaxed {m : Nat} (a : Estimator m) {ε δ shift : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/32) (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hs : shift ≤ m)
    (size : Real.exp (-(m:ℝ)*ε^2) ≤ δ)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m shift x) z) 0 ≤ δ) :
    (3/8) * ((1-2*δ)*Real.log (1/(2*δ)) - Real.log 2) ≤
      productAverage (1/2-4*ε) (List.range m) (fun _ => false)
        (fun x => estimatorExpect a x (fun _ k => (k : ℝ)) 0) * (172*ε^2) := by
  let test := decision a (shift+m/2)
  have hl := bias_error a true hε hε1 hδ.le hs accurate
  have hh := bias_error a false hε hε1 hδ.le hs accurate
  have hlow : 1-2*δ ≤ priorExpect test (1/2-4*ε) (fun flag _ => if flag then 1 else 0) := by
    have he := affine_expect (simulate test (fun _ => none) 0) (1/2-4*ε) 0 1
    rw [prior_eq] at hl ⊢
    change expect (1/2-4*ε) (fun flag _ => if flag then 0 else 1) (simulate test _ 0) ≤ _ at hl
    rw [he] at hl; unfold probLow at hl; linarith
  have hhigh : priorExpect test (1/2+4*ε) (fun flag _ => if flag then 1 else 0) ≤ 2*δ := by
    have hg : (fun (flag:Bool) (_:Nat) => (if flag = false then 0 else 1 : ℝ)) =
      (fun flag _ => if flag then 1 else 0) := by funext flag k; cases flag <;> rfl
    simp only [Bool.false_eq_true,↓reduceIte,hg] at hh
    exact hh.trans (by linarith)
  have hc := oracle_precision test hε hε1 (by positivity : 0 < 2*δ) (by linarith) hlow hhigh
  simpa only [test,priorExpect,decision_eval] using hc

theorem estimation_precision {m : Nat} (a : Estimator m) {ε δ shift : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/32) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (hs : shift ≤ m)
    (size : Real.exp (-(m:ℝ)*ε^2) ≤ δ)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m shift x) z) 0 ≤ δ) :
    (3/8) * ((1-2*δ)*Real.log (1/(2*δ)) - Real.log 2) ≤
      productAverage (1/2-4*ε) (List.range m) (fun _ => false)
        (fun x => estimatorExpect a x (fun _ k => (k : ℝ)) 0) * (172*ε^2) :=
  estimation_precision_relaxed a hε hε1 hδ (by linarith) hs size accurate

/-- High-confidence form with a single absolute numerical constant. -/
theorem logarithmic_precision {m : Nat} (a : Estimator m) {ε δ shift : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/32) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (hs : shift ≤ m)
    (size : Real.exp (-(m:ℝ)*ε^2) ≤ δ)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m shift x) z) 0 ≤ δ) :
    Real.log (1/δ) / 1200 ≤ ε^2 * productAverage (1/2-4*ε) (List.range m) (fun _ => false)
        (fun x => estimatorExpect a x (fun _ k => (k : ℝ)) 0) := by
  have h := estimation_precision a hε hε1 hδ hδ1 hs size accurate
  have hlog : 4 * Real.log 2 ≤ Real.log (1/δ) := by
    have hb : (2:ℝ)^4 ≤ 1/δ := (le_div_iff₀ hδ).2 (by norm_num; linarith)
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) hb
  have he : Real.log (1/(2*δ)) = Real.log (1/δ) - Real.log 2 := by
    simp only [one_div,Real.log_inv,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hδ.ne']; ring
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp := mul_le_mul_of_nonneg_right (show (7:ℝ)/8 ≤ 1-2*δ by linarith)
    (show 0 ≤ Real.log (1/δ)-Real.log 2 by linarith)
  rw [he] at h
  nlinarith only [h,hlog,hp,h2]

private theorem product_lt (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (l : List Nat) (x : Bits)
    (f : Bits → ℝ) (c : ℝ) (hf : ∀ y, f y < c) : productAverage p l x f < c := by
  induction l generalizing x with
  | nil => exact hf x
  | cons i l ih =>
    have h0 := mul_lt_mul_of_pos_left (ih (Function.update x i false)) (show 0<1-p by linarith)
    have h1 := mul_lt_mul_of_pos_left (ih (Function.update x i true)) hp
    simp only [productAverage,mix]; linarith

/-- Worst-input expected query lower bound with all constants explicit. -/
theorem worst_input {m : Nat} (a : Estimator m) {ε δ shift : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/32) (hδ : 0 < δ) (hδ1 : δ ≤ 1/16) (hs : shift ≤ m)
    (size : Real.exp (-(m:ℝ)*ε^2) ≤ δ)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m shift x) z) 0 ≤ δ) :
    ∃ x : Bits, Real.log (1/δ) / (1200*ε^2) ≤ estimatorExpect a x (fun _ k => (k : ℝ)) 0 := by
  by_contra! h
  have hw := logarithmic_precision a hε hε1 hδ hδ1 hs size accurate
  have hp : (0:ℝ) < 1/2-4*ε := by linarith
  have hpt := product_lt _ hp (by linarith : 1/2-4*ε < 1) (List.range m) (fun _ => false) _ _ h
  rw [lt_div_iff₀ (by positivity)] at hpt
  linarith

/-- Allows simulation loss at the endpoint of the requested confidence range. -/
theorem worst_input_eighth {m : Nat} (a : Estimator m) {ε δ shift : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1/32) (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hs : shift ≤ m)
    (size : Real.exp (-(m:ℝ)*ε^2) ≤ δ)
    (accurate : ∀ x, estimatorExpect a x (fun z _ => errorIndicator ε (shiftedCount m shift x) z) 0 ≤ δ) :
    ∃ x : Bits, Real.log (1/δ) / (3000*ε^2) ≤ estimatorExpect a x (fun _ k => (k : ℝ)) 0 := by
  have hw := estimation_precision_relaxed a hε hε1 hδ hδ1 hs size accurate
  have hlog : 3 * Real.log 2 ≤ Real.log (1/δ) := by
    have hb : (2:ℝ)^3 ≤ 1/δ := (le_div_iff₀ hδ).2 (by norm_num; linarith)
    simpa [Real.log_pow] using Real.log_le_log (by norm_num) hb
  have he : Real.log (1/(2*δ)) = Real.log (1/δ) - Real.log 2 := by
    simp only [one_div,Real.log_inv,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hδ.ne']; ring
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp := mul_le_mul_of_nonneg_right (show (3:ℝ)/4 ≤ 1-2*δ by linarith)
    (show 0 ≤ Real.log (1/δ)-Real.log 2 by linarith)
  rw [he] at hw
  by_contra! h
  have hb : (0:ℝ) < 1/2-4*ε := by linarith
  have hpt := product_lt _ hb (by linarith : 1/2-4*ε<1) (List.range m) (fun _ => false) _ _ h
  rw [lt_div_iff₀ (by positivity)] at hpt
  nlinarith only [hw,hlog,hp,h2,hpt]

end
end TestingLower
