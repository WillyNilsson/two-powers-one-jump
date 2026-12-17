import Extensions.Clock

/-! Composition of definable numerical operations, retaining the graph
interpretation under additional quantifiers. -/
namespace Extensions.Terms

open FixedQuery Formula Substitution Clock Pooling

variable {X Y : Type} {E : X → ℕ} {D : Y → ℕ} {u v w : X → ℕ} {S : Signature}

def Extends (E : X → ℕ) (D : Y → ℕ) (f : Y → X) :=
  ∀ a, Var E a → Var D (fun y => a (f y))

def Term (S : Signature) (E : X → ℕ) (v : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃D : Y → ℕ⦄ (f : Y → X), Extends E D f →
    ∀ {w}, Var D w → Form S D (fun _ y => w y = v (f y))

theorem arg (S : Signature) (h : Var E v) : Term S E v :=
  fun _ _ _ e _ k => k.eq (e _ h)

theorem num (S : Signature) (E : X → ℕ) (n : ℕ) : Term S E (fun _ => n) :=
  fun _ _ _ _ _ h => literal S h n

theorem Term.eqVar (t : Term S E v) (a : Var E w) : Form S E (fun _ x => w x = v x) :=
  t id (fun _ h => h) a

theorem Term.up (t : Term S E v) : Term S (push E) (fun p => v p.1) :=
  fun _ _ f e => t (fun p => (f p).1) (fun _ h => e _ h.up)

theorem Term.eq (s : Term S E u) (t : Term S E v) :
    Form S E (fun _ x => u x = v x) := by
  suffices q : Form S E (fun _ x => ∃ a, a = u x ∧ a = v x) from q.change (fun _ _ => by simp)
  apply Form.ex
  exact (s.up.eqVar top).and (t.up.eqVar top)

theorem Term.lt (s : Term S E u) (t : Term S E v) :
    Form S E (fun _ x => u x < v x) := by
  suffices q : Form S E (fun _ x => ∃ a b, a = u x ∧ b = v x ∧ a < b) from
    q.change (fun _ _ => by simp)
  apply Form.ex
  apply Form.ex
  exact (s.up.up.eqVar top.up).and ((t.up.up.eqVar top).and (top.up.lt top))

def Graph (S : Signature) (op : ℕ → ℕ → ℕ) :=
  ∀ {X : Type} {E u v w : X → ℕ}, Var E u → Var E v → Var E w →
    Form S E (fun _ x => w x = op (u x) (v x))

theorem Term.comp {op : ℕ → ℕ → ℕ} (s : Term S E u) (t : Term S E v) (g : Graph S op) :
    Term S E (fun x => op (u x) (v x)) := by
  intro Y D f e w a
  suffices q : Form S D (fun _ y => ∃ i j, i = u (f y) ∧ j = v (f y) ∧ w y = op i j) from
    q.change (fun _ _ => by simp)
  apply Form.ex
  apply Form.ex
  have E' : Extends E (push (push D)) (fun p => f p.1.1) := fun _ h => (e _ h).up.up
  exact (s _ E' top.up).and ((t _ E' top).and (g top.up top a.up.up))

theorem Term.add (s : Term S E u) (t : Term S E v) : Term S E (fun x => u x + v x) :=
  s.comp (op := Nat.add) t (fun a b c => c.sumEq a b)

theorem Term.scale (s : Term S E u) (n : ℕ) : Term S E (fun x => u x*n) :=
  by
    intro Y D f e w hw
    suffices q : Form S D (fun _ y => ∃ v, v = u (f y) ∧ w y = v*n) from q.change (fun _ _ => by simp)
    apply Form.ex
    exact (s (fun y => f y.1) (fun _ h => (e _ h).up) top).and
      (hw.up.scale top (Computable.const n))

theorem Term.member (t : Term S E v) (tag : ℕ) (h : tag = 3 ∨ tag = 7) :
    Form S E (fun _ x => S tag (v x)) := by
  suffices q : Form S E (fun _ x => ∃ a, a = v x ∧ S tag a) from q.change (fun _ _ => by simp)
  apply Form.ex
  apply (t.up.eqVar top).and
  obtain rfl|rfl := h
  · exact ⟨_,Computable.const (mem 3 0),fun _ _ => (mem3 _ _ _).trans
      (by simp [push,Tarski.lookup_pair_zero])⟩
  · exact ⟨_,Computable.const (mem 7 0),fun _ _ => (mem7 _ _ _).trans
      (by simp [push,Tarski.lookup_pair_zero])⟩

def Adjacent (f : ℕ → ℕ) (x y : ℕ) :=
  (∃ i, x = f i) ∧ (∃ i, y = f i) ∧ x < y ∧
    ∀ z, (∃ i, z = f i) → x < z → y ≤ z

theorem adjacent {f : ℕ → ℕ} (mono : StrictMono f) (x y : ℕ) :
    Adjacent f x y ↔ ∃ i, x = f i ∧ y = f (i+1) := by
  constructor
  · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,lt,least⟩
    refine ⟨i,rfl,le_antisymm (least _ ⟨_,rfl⟩ (mono (Nat.lt_succ_self _))) ?_⟩
    exact mono.monotone (mono.lt_iff_lt.mp lt)
  · rintro ⟨i,rfl,rfl⟩
    refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,mono (Nat.lt_succ_self _),?_⟩
    rintro z ⟨j,rfl⟩ h
    exact mono.monotone (mono.lt_iff_lt.mp h)

theorem adjacentF {f : ℕ → ℕ} (p : ∀ {Y : Type} {F v : Y → ℕ}, Var F v →
    Form S F (fun _ y => ∃ i, v y = f i)) (a : Var E u) (b : Var E v) :
    Form S E (fun _ x => Adjacent f (u x) (v x)) := by
  apply (p a).and
  apply (p b).and
  apply (a.lt b).and
  apply Form.all
  exact (p top).imp ((a.up.lt top).imp (b.up.le top))

end Extensions.Terms
