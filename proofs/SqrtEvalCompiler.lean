import SqrtEvalPolicy
import FirstActivePrecision

/-! Simulate the scalar numerical mock with actual ordered first-active
queries. Trailing padding within each batch is executed without probing any
bit. The number of simulated calls is three times the true submitted width. -/
namespace SqrtEvalCompiler
open ConditionalMass ConditionalCompile PivotReplay FirstActive SqrtEvalPolicy
open FirstActivePrecision (orderTickets readIndex restrict)
open TestingLower (Bits Estimator estimatorExpect)
noncomputable section

abbrev tick {m : ℕ} (o : Oracle m) (v : Vec m) (q : Query m) (s : Visible m) :=
  advanceVisible o v (fun _ => q) s

def sweep {m : ℕ} (o : Oracle m) (v : Vec m) (qs : List (Query m)) (s : Visible m) := qs.foldl (fun st q => tick o v q st) s

theorem sweep_history {m : ℕ} (o : Oracle m) (v : Vec m) (qs : List (Query m)) (s : Visible m) :
    ∃ rs : List (Reply m), rs.length=qs.length ∧ (sweep o v qs s).2=rs.reverse++s.2 := by
  induction qs generalizing s with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨rs,hr,he⟩ := ih (tick o v q s)
    have ht : ∃ r, (tick o v q s).2=r::s.2 := ⟨_,rfl⟩
    obtain ⟨r,ht⟩ := ht
    exact ⟨r::rs,by simp [hr], by simpa [sweep,List.append_assoc,ht] using he⟩

/-- Freezing the queries on a phase preserves the exact numerical mock state. -/
theorem sweep_iter {m : ℕ} (o : Oracle m) (v : Vec m) (policy : ConditionalCompile.Policy m)
    (qs : List (Query m)) (s : Visible m) (fixed : Follows policy s.2 qs) :
    (advanceVisible o v policy)^[qs.length] s = sweep o v qs s := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    have hq : policy s.2=q := by simpa using fixed [] (by simp)
    have hs : advanceVisible o v policy s = tick o v q s := by simp [advanceVisible,hq]
    rw [List.length_cons,Function.iterate_succ_apply,hs]
    apply ih
    intro seen hn
    obtain ⟨r,hr⟩ : ∃ r, (tick o v q s).2=r::s.2 := ⟨_,rfl⟩
    have hh := fixed (r::seen) (by simpa using hn)
    simpa [hr,List.append_assoc] using hh

private theorem reduce_zero {m : ℕ} (piv : List (Pivot m)) : reduce (0:Vec m) piv=(0,0) := by
  induction piv with
  | nil => rfl
  | cons e l ih =>
    have hz : subRow (0:Vec m) e.row (0:ℝ)=0 := by ext i; simp [subRow]
    simp [reduce,hz,ih]

private theorem tick_dummy {m : ℕ} (x : Fin m→Bool) (v : Vec m) (s : Visible m) :
    tick (oracle x) v (dummy m) s = tick (fun _ => none) v (dummy m) s := by
  have hz : raw (dummy m)=0 := by ext i; simp [raw,row,dummy]
  have he : oracle x ∅ = none := by simp [oracle,available]; rfl
  have hp : pivotPool (0:Vec m)=∅ := by ext i; simp [pivotPool]
  have hn : name (dummy m) none = .failure := rfl
  have hpt : raw (asPoint (.failure : Sample m))=0 := hz
  simp only [tick,advanceVisible,show (dummy m).pool=∅ from rfl,he,hn,hz,hpt,reduce_zero,hp,update]

private theorem idle_eq {m : ℕ} (x : Fin m→Bool) (v : Vec m) (b : ℕ) (s : Visible m) :
    sweep (oracle x) v (List.replicate b (dummy m)) s = sweep (fun _ => none) v (List.replicate b (dummy m)) s := by
  induction b generalizing s with
  | zero => rfl
  | succ b ih => simp only [List.replicate_succ,sweep,List.foldl_cons,tick_dummy]; exact ih _

private def read {m : ℕ} (s : FirstActive.Pool m) (next : Option (Fin m) → Estimator m) : Estimator m :=
  .tickets (orderTickets s) (FirstActivePrecision.bounded s) Prod.snd (fun reply => next (readIndex reply))

private theorem read_eval {m : ℕ} (x : Bits) (s : FirstActive.Pool m) (next : Option (Fin m) → Estimator m)
    (f : ℝ→ℕ→ℝ) (k : ℕ) : estimatorExpect (read s next) x f k =
      estimatorExpect (next (oracle (restrict x) s)) x f (k+1) := by simp [read,estimatorExpect,FirstActivePrecision.tickets_eq]

private def one {m : ℕ} (v : Vec m) (q : Query m) (s : Visible m) (next : Visible m → Estimator m) :=
  read q.pool fun a =>
    let n := name q a
    let r := reduce (raw q) s.1
    read (pivotPool r.1) fun c =>
      let z := update v s.1 r c
      let a := reduce (raw (asPoint n)) z.1
      read (pivotPool a.1) fun d =>
        let t := update v z.1 a d
        next (t.1,makeReply q n z.2 t.2::s.2)

private def emit {m : ℕ} (v : Vec m) : List (Query m) → Visible m → (Visible m → Estimator m) → Estimator m
  | [],s,next => next s
  | q::qs,s,next => one v q s (fun st => emit v qs st next)

private theorem emit_eval {m : ℕ} (x : Bits) (v : Vec m) (qs : List (Query m)) (s : Visible m)
    (next : Visible m → Estimator m) (f : ℝ→ℕ→ℝ) (k : ℕ) : estimatorExpect (emit v qs s next) x f k =
    estimatorExpect (next (sweep (oracle (restrict x)) v qs s)) x f (k+3*qs.length) := by
  induction qs generalizing s k with
  | nil => simp [emit,sweep]
  | cons q qs ih =>
    simp only [emit,one,read_eval,ih,List.length_cons,sweep,List.foldl_cons,tick,advanceVisible]
    congr 1; omega

private def filled {m : ℕ} (v : Vec m) (b : ℕ) (qs : List (Query m)) (s : Visible m) (next : Visible m → Estimator m) :=
  emit v qs s fun st => next (sweep (fun _ => none) v (List.replicate (b-qs.length) (dummy m)) st)

private theorem filled_eval {m : ℕ} (x : Bits) (v : Vec m) (b : ℕ) (qs : List (Query m)) (h : qs.length ≤ b)
    (s : Visible m) (next : Visible m → Estimator m) (f : ℝ→ℕ→ℝ) (k : ℕ) :
    estimatorExpect (filled v b qs s next) x f k =
      estimatorExpect (next (sweep (oracle (restrict x)) v (pad b qs) s)) x f (k+3*qs.length) := by
  simp only [filled,emit_eval,pad,List.take_of_length_le h,sweep,List.foldl_append]
  have hh := idle_eq (restrict x) v (b-qs.length) (sweep (oracle (restrict x)) v qs s)
  exact congrArg (fun st => estimatorExpect (next st) x f (k+3*qs.length)) hh.symm

/-- Simulated estimator for a full two-batch policy. Its actual paid width can
be read from the same scalar mock transcript as its output. -/
def compiler {m : ℕ} (v : Vec m) (b : ℕ) (p : SqrtEvalPolicy.Policy m ℝ) : Estimator m :=
  filled v b p.first ([],[]) fun st =>
    filled v b (p.second (firstHistory p st.2)) st fun final => .halt (observe b p final.2).1

theorem compiler_correct {m : ℕ} (x : Bits) (v : Vec m) (b : ℕ) (p : SqrtEvalPolicy.Policy m ℝ)
    (h1 : p.first.length≤b) (h2 : ∀ h,(p.second h).length≤b) (f : ℝ→ℕ→ℝ) (k : ℕ) :
    let raw := mockTrace (restrict x) v (encode b p) (2*b)
    let result := observe b p raw
    estimatorExpect (compiler v b p) x f k = f result.1 (k+3*result.2) := by
  let o : Oracle m := oracle (restrict x)
  let first := sweep o v (pad b p.first) ([],[])
  let second := sweep o v (pad b (p.second (firstHistory p first.2))) first
  obtain ⟨rs,hr,hf⟩ := sweep_history o v (pad b p.first) ([],[])
  have hfirst : first.2=rs.reverse := by simpa [first] using hf
  have hl : rs.length=b := by simpa using hr
  have hseen : firstHistory p first.2=rs.take p.first.length := by simp [hfirst,firstHistory]
  have hp1 : (advanceVisible o v (encode b p))^[b] ([],[])=first := by
    simpa [first] using sweep_iter o v (encode b p) _ ([],[]) (first_follows b p)
  have hp2 : (advanceVisible o v (encode b p))^[b] first=second := by
    have H := second_follows p h1 rs hl
    rw [←hfirst,←hseen] at H
    simpa [second] using sweep_iter o v (encode b p) _ first H
  have trace : mockTrace (restrict x) v (encode b p) (2*b)=second.2 := by
    have hh := congrArg Prod.snd (realized (restrict x) v (encode b p) (2*b))
    change ((advanceVisible o v (encode b p))^[2*b] ([],[])).2=_ at hh
    rw [two_mul,Function.iterate_add_apply,hp1,hp2] at hh
    simpa only [two_mul] using hh.symm
  obtain ⟨us,_,hu⟩ := sweep_history o v (pad b (p.second (firstHistory p first.2))) first
  have hsecond : second.2=us.reverse++rs.reverse := by simpa [second,hfirst] using hu
  have hc : (observe b p second.2).2 = p.first.length+(p.second (firstHistory p first.2)).length := by
    rw [hsecond,observe_split p h1 rs us hl,hseen]
  simp only [compiler,filled_eval _ _ _ _ h1,filled_eval _ _ _ _ (h2 _),estimatorExpect,trace]
  change f (observe b p second.2).1 _ = f (observe b p second.2).1 _
  rw [hc]; congr 1
  change k+3*p.first.length+3*(p.second (firstHistory p first.2)).length = _
  omega

end
end SqrtEvalCompiler
