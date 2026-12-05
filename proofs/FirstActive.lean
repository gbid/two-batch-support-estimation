import ConditionalTransfer

namespace FirstActive
open PivotReplay ConditionalMass ConditionalCompile
noncomputable section

abbrev Pool (m : ℕ) := Finset (Fin m)
abbrev Oracle (m : ℕ) := Pool m → Option (Fin m)

def oracle {m : ℕ} (x : Fin m → Bool) (s : Pool m) : Option (Fin m) := (available x s).min

def name {m : ℕ} (q : Query m) (a : Option (Fin m)) : Sample m :=
  if q.includeAnchor then .anchorPoint else a.elim .failure .label

private theorem actual_name {m : ℕ} (x : Fin m → Bool) (q : Query m) :
    name q (oracle x q.pool)=trueCanonicalName x q := by
  cases h : q.includeAnchor <;> simp [name,trueCanonicalName,h,oracle]
  cases (available x q.pool).min <;> rfl

def pivotPool {m : ℕ} (r : Vec m) : Pool m := Finset.univ.filter (fun i => r i≠0)

private theorem actual_pivot {m : ℕ} (x : Fin m → Bool) (r : Vec m) :
    oracle x (pivotPool r)=first r x := by
  have he : available x (pivotPool r)=Finset.univ.filter (fun i => x i=true ∧ r i≠0) := by
    ext i; simp [available,pivotPool,and_comm]
  unfold oracle first
  apply congrArg Finset.min
  ext i; simp [available,pivotPool,and_comm]

def update {m : ℕ} (v : Vec m) (l : List (Pivot m)) (red : Vec m × ℝ) :
    Option (Fin m) → List (Pivot m) × ℝ
  | none => (l,red.2)
  | some j => (l++[addPivot red.1 j (v j)],red.2+red.1 j*v j)

private theorem observed_step {m : ℕ} (x : Fin m → Bool) (v q : Vec m) (s : State m) :
    let red := reduce q s.pivots
    let answer := update v s.pivots red (oracle x (pivotPool red.1))
    (step (some v) x 0 q s).pivots=answer.1 ∧
      (step (some v) x 0 q s).replies=answer.2 :: s.replies := by
  simp only [actual_pivot,step]
  cases first (reduce q s.pivots).1 x <;> simp [update]

abbrev Visible (m : ℕ) := List (Pivot m) × List (Reply m)

def advanceVisible {m : ℕ} (query : Oracle m) (v : Vec m) (policy : Policy m) (s : Visible m) : Visible m :=
  let q := policy s.2
  let n := name q (query q.pool)
  let r := reduce (raw q) s.1
  let z := update v s.1 r (query (pivotPool r.1))
  let a := reduce (raw (asPoint n)) z.1
  let b := update v z.1 a (query (pivotPool a.1))
  (b.1,makeReply q n z.2 b.2::s.2)

private theorem run_len {m : ℕ} (x : Fin m → Bool) (v : Vec m) (p : List ℝ → Vec m) (t : ℕ) :
    (run (some v) x 0 p t).replies.length=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,(observed_step _ _ _ _).2,List.length_cons,ih]

/-- The state used by an actual first-active algorithm contains just the
known pivot rows, previous mock numeric values, and decoded oracle replies. -/
theorem realized {m : ℕ} (x : Fin m → Bool) (v : Vec m) (policy : Policy m) (t : ℕ) :
    (advanceVisible (oracle x) v policy)^[t] ([],[]) =
      ((run (some v) x 0 (numericPolicy x policy) (2*t)).pivots,mockTrace x v policy t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let p := numericPolicy x policy
    let s := run (some v) x 0 p (2*t)
    let hist := decode x policy s.replies
    let q := policy hist
    let n := trueCanonicalName x q
    let r := reduce (raw q) s.pivots
    let z := update v s.pivots r (oracle x (pivotPool r.1))
    let a := reduce (raw (asPoint n)) z.1
    let b := update v z.1 a (oracle x (pivotPool a.1))
    let s₁ := step (some v) x 0 (raw q) s
    let s₂ := step (some v) x 0 (raw (asPoint n)) s₁
    have hl : s.replies.length=2*t := run_len _ _ _ _
    have hp : p s.replies=raw q := by simp [p,numericPolicy,hl,q,hist]
    have h₁ : s₁.pivots=z.1 ∧ s₁.replies=z.2::s.replies := observed_step x v (raw q) s
    have hp₁ : p s₁.replies=raw (asPoint n) := by simp [p,numericPolicy,h₁.2,hl,q,hist,n]
    have h₂ : s₂.pivots=b.1 ∧ s₂.replies=b.2::s₁.replies := by
      have hh := observed_step x v (raw (asPoint n)) s₁
      dsimp only at hh
      rw [h₁.1] at hh
      exact hh
    have hout : run (some v) x 0 p (2*(t+1))=s₂ := by
      have hone : run (some v) x 0 p (2*t+1)=s₁ := by
        change step (some v) x 0 (p s.replies) s=s₁; rw [hp]
      rw [show 2*(t+1)=2*t+1+1 by omega,run,hone,hp₁]
    rw [Function.iterate_succ_apply',ih]
    change advanceVisible (oracle x) v policy (s.pivots,hist) =
      ((run (some v) x 0 p (2*(t+1))).pivots,decode x policy (run (some v) x 0 p (2*(t+1))).replies)
    rw [hout,h₂.1,h₂.2,h₁.2,decode]
    simp [advanceVisible,actual_name,b,a,z,r,n,q,hist]

/-- A statically counted first-active decision tree. -/
inductive Tree (m : ℕ) (α : Type) : ℕ → Type where
  | done (a : α) : Tree m α 0
  | read {d : ℕ} (s : Pool m) (next : Option (Fin m) → Tree m α d) : Tree m α (d+1)

def runTree {m d : ℕ} {α : Type} (o : Oracle m) : Tree m α d → α
  | .done a => a
  | .read s next => runTree o (next (o s))

def rounds : ℕ → ℕ
  | 0 => 0
  | t+1 => rounds t+1+1+1

private theorem rounds_eq (t : ℕ) : rounds t=3*t := by induction t with
  | zero => rfl
  | succ t ih => simp [rounds,ih]; omega

def compile {m : ℕ} (v : Vec m) (policy : Policy m) (s : Visible m) : (t : ℕ) → Tree m (List (Reply m)) (rounds t)
  | 0 => .done s.2
  | t+1 =>
    let q := policy s.2
    .read q.pool fun ans =>
      let n := name q ans
      let r := reduce (raw q) s.1
      .read (pivotPool r.1) fun pivot =>
        let z := update v s.1 r pivot
        let a := reduce (raw (asPoint n)) z.1
        .read (pivotPool a.1) fun pivot' =>
          let b := update v z.1 a pivot'
          compile v policy (b.1,makeReply q n z.2 b.2::s.2) t

private theorem compiled_run {m : ℕ} (o : Oracle m) (v : Vec m) (p : Policy m) (s : Visible m) (t : ℕ) :
    runTree o (compile v p s t)=((advanceVisible o v p)^[t] s).2 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (advanceVisible o v p s)

/-- A single tree depending only on the sampled simulator tape and protocol
works simultaneously on every support and uses exactly three calls per round. -/
theorem first_active_tree {m : ℕ} (v : Vec m) (p : Policy m) (t : ℕ) :
    ∃ tr : Tree m (List (Reply m)) (3*t), ∀ x,runTree (oracle x) tr=mockTrace x v p t := by
  have h : ∃ tr : Tree m (List (Reply m)) (rounds t), ∀ x,runTree (oracle x) tr=mockTrace x v p t := by
    refine ⟨compile v p ([],[]) t,?_⟩
    intro x
    rw [compiled_run,realized]
  rwa [rounds_eq] at h

end
end FirstActive
