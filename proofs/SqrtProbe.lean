import SqrtORScan

/-! Compile a deterministic adaptive coordinate procedure to fresh independent
reads, sharing a cache across all binds. A cached positive answer consumes no
additional success in the compiled tree. -/
namespace SqrtProbe
open TestingLower (Bits Cache Consistent Available update)
open SqrtBand (Within)
open SqrtORScan (Fresh actual)

inductive Probe (m : ℕ) (α : Type) where
  | pure (value : α)
  | read (i : Fin m) (zero one : Probe m α)

variable {m : ℕ} {α β : Type}

def run : Probe m α → (Fin m → Bool) → α
  | .pure a, _ => a
  | .read i zero one, x => if x i then run one x else run zero x

def hits : Probe m α → (Fin m → Bool) → ℕ
  | .pure _, _ => 0
  | .read i zero one, x => if x i then 1+hits one x else hits zero x

def bind : Probe m α → (α → Probe m β) → Probe m β
  | .pure a, f => f a
  | .read i z o, f => .read i (bind z f) (bind o f)

@[simp] theorem bind_run (t : Probe m α) (f : α → Probe m β) (x : Fin m → Bool) :
    run (bind t f) x = run (f (run t x)) x := by
  induction t with
  | pure a => rfl
  | read i z o iz io => cases h : x i <;> simp [bind,run,h,iz,io]

@[simp] theorem bind_hits (t : Probe m α) (f : α → Probe m β) (x : Fin m → Bool) :
    hits (bind t f) x = hits t x + hits (f (run t x)) x := by
  induction t with
  | pure a => simp [bind,run,hits]
  | read i z o iz io => cases h : x i <;> simp [bind,run,hits,h,iz,io,Nat.add_assoc]

noncomputable def cached : Probe m α → Cache → SqrtBand.Tree α
  | .pure a, _ => .leaf a
  | .read i z o, c =>
    match c i.val with
    | some true => cached o c
    | some false => cached z c
    | none => .read i.val (cached z (update c i.val false)) (cached o (update c i.val true))

noncomputable def compile (t : Probe m α) : SqrtBand.Tree α := cached t (fun _ => none)

private theorem update_agree {c : Cache} {x : Bits} (hx : Consistent x c) (i : ℕ) :
    Consistent x (update c i (x i)) := by
  intro j b hj
  by_cases h : j=i
  · subst j; simpa [update] using hj
  · exact hx _ _ (by simpa [update,h] using hj)

private theorem cached_actual (t : Probe m α) (c : Cache) (x : Bits) (f : α → ℝ)
    (hx : Consistent x c) : actual x f (cached t c) = f (run t (fun i => x i.val)) := by
  induction t generalizing c with
  | pure => rfl
  | read i z o iz io =>
    cases h : c i.val with
    | none =>
      have hc := update_agree hx i.val
      cases hi : x i.val
      · simpa [cached,h,actual,run,hi] using iz _ (hi ▸ hc)
      · simpa [cached,h,actual,run,hi] using io _ (hi ▸ hc)
    | some b =>
      have he := hx i.val b h
      cases b
      · simpa [cached,h,run,he] using iz c hx
      · simpa [cached,h,run,he] using io c hx

theorem compile_actual (t : Probe m α) (x : Bits) (f : α → ℝ) :
    actual x f (compile t) = f (run t (fun i => x i.val)) :=
  cached_actual t (fun _ => none) x f (by intro i b h; contradiction)

private theorem update_available {c : Cache} {l : List ℕ} (h : Available m c l)
    (hn : l.Nodup) (i : ℕ) (b : Bool) : Available m (update c i b) (l.erase i) := by
  intro j
  by_cases e : j=i
  · subst j; simp [update,hn.not_mem_erase]
  · simp [List.mem_erase_of_ne e,update,e,h j]

private theorem cached_fresh (t : Probe m α) (c : Cache) (l : List ℕ) (hn : l.Nodup)
    (ha : Available m c l) : Fresh (cached t c) l := by
  induction t generalizing c l with
  | pure => trivial
  | read i z o iz io =>
    cases h : c i.val with
    | none =>
      exact (by simp only [cached,h,Fresh]; exact ⟨(ha _).mpr ⟨i.isLt,h⟩,
        iz _ _ (hn.erase _) (update_available ha hn _ _),
        io _ _ (hn.erase _) (update_available ha hn _ _)⟩)
    | some b => cases b <;> simp only [cached,h] <;> first | exact iz _ _ hn ha | exact io _ _ hn ha

theorem compile_fresh (t : Probe m α) : Fresh (compile t) (List.range m) :=
  cached_fresh t (fun _ => none) _ List.nodup_range (by intro i; simp)

private theorem forget_update {x : Bits} {c : Cache} {i : ℕ} {b : Bool} (hi : c i = none)
    (hx : Consistent x (update c i b)) : Consistent x c := by
  intro j v hj
  by_cases eq : j=i
  · subst j; simp [hi] at hj
  · exact hx _ _ (by simpa [update,eq] using hj)

private theorem default_agrees (c : Cache) : Consistent (fun j => (c j).getD false) c := by
  intro j b h
  simp [h]

private theorem cached_within (t : Probe m α) (c : Cache) (B : ℕ)
    (bound : ∀ x : Bits, Consistent x c → hits t (fun i => x i.val) ≤ B) :
    Within (cached t c) B := by
  induction t generalizing c B with
  | pure => trivial
  | read i z o iz io =>
    cases h : c i.val with
    | some b =>
      cases b with
      | false =>
        simp only [cached,h]
        exact iz c B (fun x hx => by simpa [hits,hx _ _ h] using bound x hx)
      | true =>
        simp only [cached,h]
        apply io c B
        intro x hx
        have H := bound x hx
        simp only [hits,hx _ _ h,↓reduceIte] at H
        omega
    | none =>
      have new (b : Bool) (x : Bits) (hx : Consistent x (update c i.val b)) : x i.val = b :=
        hx _ _ (by simp [update])
      have pos : 1 ≤ B := by
        let c' := update c i.val true
        let x : Bits := fun j => (c' j).getD false
        have C : Consistent x c' := default_agrees c'
        have H := bound x (forget_update h C)
        simp only [hits,new true x C,↓reduceIte] at H
        omega
      simp only [cached,h,Within]
      refine ⟨iz _ B ?_,B-1,by omega,io _ (B-1) ?_⟩
      · intro x hx
        simpa [hits,new false x hx] using bound x (forget_update h hx)
      · intro x hx
        have H := bound x (forget_update h hx)
        simp only [hits,new true x hx,↓reduceIte] at H
        omega

theorem compile_within (t : Probe m α) {B : ℕ} (bound : ∀ x, hits t x ≤ B) :
    Within (compile t) B := cached_within t (fun _ => none) B (fun x _ => bound (fun i => x i.val))

end SqrtProbe
