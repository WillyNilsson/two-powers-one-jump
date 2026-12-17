import Std

/-!
# Projection of point quantifiers to word quantifiers (Lemma 2.2)

The input to projection is a formula over points in finite blocks. An atom
comes with a list of free variables, a radius and an exceptional prefix.
The data of each block and each atom have to agree at aligned positions
beyond that prefix. No growth or recurrence properties are needed here.

We keep the block-order part of each disjunct separate from the signed
point tests. Inside a binder, `none` denotes the new variable. The
construction below uses only order and unary colors on the word side.
-/

namespace FixedQuery.Local

universe u v
variable {I V C D : Type}

/-- The input includes the chosen start stage. Each entry is an index in
the original sequence. The raw blocks are available even at stage zero. -/
structure Blocks (I : Type) where
  start : I → Nat
  cells : I → Nat → List Nat
  base : I
  base_zero : start base = 0
  align : ∀ i j k l, 1 ≤ k → 1 ≤ l → start i + k = start j + l →
    cells i k = cells j l

variable {B : Blocks I}

structure Point where
  block : Nat
  index : Nat

def push {A : Type} (x : A) (ρ : V → A) : Option V → A
  | none => x
  | some a => ρ a

def pos (ρ : V → Point) (a : V) : Nat := (ρ a).block

theorem pos_push (x : Point) (ρ : V → Point) :
    pos (push x ρ) = push x.block (pos ρ) := by
  funext a
  cases a <;> rfl

def Near (r k l : Nat) : Prop := k ≤ l + r ∧ l ≤ k + r

instance (r k l : Nat) : Decidable (Near r k l) := by
  unfold Near
  infer_instance

/-- Agreement on actual indices and on absolute block labels. -/
def Aligned (B : Blocks I) (h : Nat) (i j : I) (x y : Point) : Prop :=
  h ≤ x.block ∧ h ≤ y.block ∧ B.start i + x.block = B.start j + y.block ∧
  x.index = y.index

structure Atom (B : Blocks I) (V : Type) where
  vars : List V
  used : ∃ a, a ∈ vars
  rad : Nat
  height : Nat
  test : I → (V → Point) → Bool
  depends : ∀ i ρ σ, (∀ a ∈ vars, ρ a = σ a) → test i ρ = test i σ
  narrow : ∀ i ρ, test i ρ = true → ∀ a ∈ vars, ∀ b ∈ vars,
    Near rad (pos ρ a) (pos ρ b)
  stable : ∀ i j ρ σ, (∀ a ∈ vars, Aligned B height i j (ρ a) (σ a)) →
    test i ρ = test j σ

structure Color (B : Blocks I) where
  height : Nat
  bit : I → Nat → Bool
  stable : ∀ i j k l, height ≤ k → height ≤ l → B.start i + k = B.start j + l →
    bit i k = bit j l

/-- A word formula with free position variables in V and unary colors in C. -/
inductive Word (C : Type) : Type → Type 1 where
  | top {V : Type} : Word C V
  | le {V : Type} (a b : V) : Word C V
  | bit {V : Type} (c : C) (a : V) : Word C V
  | neg {V : Type} (p : Word C V) : Word C V
  | conj {V : Type} (p q : Word C V) : Word C V
  | ex {V : Type} (p : Word C (Option V)) : Word C V

namespace Word

def sat {V : Type} (w : Nat → C → Bool) : Word C V → (V → Nat) → Prop
  | .top, _ => True
  | .le a b, ρ => ρ a ≤ ρ b
  | .bit c a, ρ => w (ρ a) c = true
  | .neg p, ρ => ¬ p.sat w ρ
  | .conj p q, ρ => p.sat w ρ ∧ q.sat w ρ
  | .ex p, ρ => ∃ k, p.sat w (push k ρ)

/-- Bounded differences are definable in pure order. -/
def leAdd {V : Type} (a b : V) : Nat → Word C V
  | 0 => .le a b
  | r+1 => .neg (.ex (.conj (.neg (.le (some a) none)) (.neg (leAdd none (some b) r))))

theorem sat_leAdd (w : Nat → C → Bool) (ρ : V → Nat) (a b : V) (r : Nat) :
    (leAdd a b r).sat w ρ ↔ ρ a ≤ ρ b + r := by
  induction r generalizing V with
  | zero => simp [leAdd, sat]
  | succ r ih =>
    simp only [leAdd, sat, ih, push]
    constructor
    · intro h
      apply Classical.byContradiction
      intro ht
      exact h ⟨ρ b + r + 1, by omega, by omega⟩
    · rintro h ⟨k, hk, hk'⟩
      omega

def exactAdd (a b : V) : Nat → Word C V
  | 0 => .conj (.le a b) (.le b a)
  | r+1 => .conj (leAdd a b (r+1)) (.neg (leAdd a b r))

theorem sat_exactAdd (w : Nat → C → Bool) (ρ : V → Nat) (a b : V) (r : Nat) :
    (exactAdd a b r).sat w ρ ↔ ρ a = ρ b + r := by
  cases r <;> simp only [exactAdd, sat, sat_leAdd] <;> omega

def close (r : Nat) : List V → Word C (Option V)
  | [] => .top
  | a :: t => .conj (.conj (leAdd none (some a) r) (leAdd (some a) none r)) (close r t)

theorem sat_close (w : Nat → C → Bool) (k : Nat) (ρ : V → Nat) (r : Nat) (l : List V) :
    (close r l).sat w (push k ρ) ↔ ∀ a ∈ l, Near r k (ρ a) := by
  induction l with
  | nil => simp [close, sat]
  | cons a t ih => simp [close, sat, sat_leAdd, ih, push, Near]

end Word

def letters (B : Blocks I) (i : I) (k : Nat) (c : Color B) : Bool := c.bit i k

abbrev Test (B : Blocks I) (V : Type) := Word (Color B) V

structure Lit (B : Blocks I) (V : Type) where
  atom : Atom B V
  want : Bool

def Lit.ok (a : Lit B V) (i : I) (ρ : V → Point) : Prop := a.atom.test i ρ = a.want

/-- An empty list of literals is allowed. -/
def All (L : List (Lit B V)) (i : I) (ρ : V → Point) : Prop :=
  ∀ a ∈ L, a.ok i ρ

@[simp] theorem all_cons (a : Lit B V) (L : List (Lit B V)) (i : I) (ρ : V → Point) :
    All (a :: L) i ρ ↔ a.ok i ρ ∧ All L i ρ := by simp [All]

@[simp] theorem all_append (L M : List (Lit B V)) (i : I) (ρ : V → Point) :
    All (L ++ M) i ρ ↔ All L i ρ ∧ All M i ρ := by
  simp only [All, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun ⟨h, g⟩ a ha => ha.elim (h a) (g a)⟩

structure Clause (B : Blocks I) (V : Type) where
  word : Test B V
  lits : List (Lit B V)

def Clause.sat (c : Clause B V) (i : I) (ρ : V → Point) : Prop :=
  c.word.sat (letters B i) (pos ρ) ∧ All c.lits i ρ

abbrev DNF (B : Blocks I) (V : Type) := List (Clause B V)

private theorem some_cons {X : Type u} (a : X) (xs : List X) (p : X → Prop) :
    (∃ x ∈ a :: xs, p x) ↔ p a ∨ ∃ x ∈ xs, p x := by simp

private theorem some_map {X : Type u} {Y : Type v} (xs : List X) (f : X → Y) (p : Y → Prop) :
    (∃ y ∈ xs.map f, p y) ↔ ∃ x ∈ xs, p (f x) := by
  simp only [List.mem_map]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, h⟩ => ⟨x, hx, e ▸ h⟩,
    fun ⟨x, hx, h⟩ => ⟨_, ⟨x, hx, rfl⟩, h⟩⟩

private theorem some_flat {X : Type u} {Y : Type v} (xs : List X) (f : X → List Y) (p : Y → Prop) :
    (∃ y ∈ xs.flatMap f, p y) ↔ ∃ x ∈ xs, ∃ y ∈ f x, p y := by
  simp only [List.mem_flatMap]
  exact ⟨fun ⟨y, ⟨x, hx, hy⟩, h⟩ => ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ => ⟨y, ⟨x, hx, hy⟩, h⟩⟩

namespace DNF

def sat (d : DNF B V) (i : I) (ρ : V → Point) : Prop := ∃ c ∈ d, c.sat i ρ

def conj (d e : DNF B V) : DNF B V :=
  d.flatMap fun c => e.map fun f => ⟨.conj c.word f.word, c.lits ++ f.lits⟩

theorem sat_conj (d e : DNF B V) (i : I) (ρ : V → Point) :
    sat (conj d e) i ρ ↔ sat d i ρ ∧ sat e i ρ := by
  simp only [sat, conj, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, f, hf, rfl⟩, ⟨hw, hv⟩, h⟩
    exact ⟨⟨c, hc, hw, (all_append _ _ _ _).mp h |>.1⟩,
      ⟨f, hf, hv, (all_append _ _ _ _).mp h |>.2⟩⟩
  · rintro ⟨⟨c, hc, hw, h⟩, ⟨f, hf, hv, g⟩⟩
    exact ⟨_, ⟨c, hc, f, hf, rfl⟩, ⟨hw, hv⟩, (all_append _ _ _ _).mpr ⟨h, g⟩⟩

def reject (c : Clause B V) : DNF B V :=
  ⟨.neg c.word, []⟩ :: c.lits.map (fun a => ⟨.top, [⟨a.atom, !a.want⟩]⟩)

theorem sat_reject (c : Clause B V) (i : I) (ρ : V → Point) :
    sat (reject c) i ρ ↔ ¬c.sat i ρ := by
  unfold sat reject
  rw [some_cons, some_map]
  simp [Clause.sat, Word.sat, All, Lit.ok, Bool.eq_not]
  rw [Classical.or_iff_not_imp_left]
  simp

def neg : DNF B V → DNF B V
  | [] => [⟨.top, []⟩]
  | c :: t => conj (reject c) (neg t)

theorem sat_neg (d : DNF B V) (i : I) (ρ : V → Point) :
    sat (neg d) i ρ ↔ ¬sat d i ρ := by
  induction d with
  | nil => simp [sat, neg, Clause.sat, Word.sat, All]
  | cons c t ih =>
    rw [neg, sat_conj, sat_reject, ih]
    simp [sat]

end DNF

/-! ## Splitting at one binder

A literal without the new variable moves outside. For each of the others
we split according to whether *all* its remaining variables are near. This
avoids recording differences for variables which are never used together.
-/

namespace Lit

def free (a : Lit B (Option V)) : List V := a.atom.vars.filterMap id

@[simp] theorem mem_free (a : Lit B (Option V)) (b : V) :
    b ∈ a.free ↔ some b ∈ a.atom.vars := by
  simp [free]

def dummy : Point := ⟨0, 0⟩

def lower (a : Lit B (Option V)) (h : none ∉ a.atom.vars) : Lit B V where
  want := a.want
  atom := {
    vars := a.free
    used := by
      obtain ⟨_ | b, hb⟩ := a.atom.used
      · exact False.elim (h hb)
      · exact ⟨b, (a.mem_free b).mpr hb⟩
    rad := a.atom.rad
    height := a.atom.height
    test := fun i ρ => a.atom.test i (push dummy ρ)
    depends := by
      intro i ρ σ he
      apply a.atom.depends
      rintro (_ | b) hb
      · rfl
      · exact he b ((a.mem_free b).mpr hb)
    narrow := by
      intro i ρ ht b hb c hc
      exact a.atom.narrow i _ ht (some b) ((a.mem_free b).mp hb)
        (some c) ((a.mem_free c).mp hc)
    stable := by
      intro i j ρ σ he
      apply a.atom.stable
      rintro (_ | b) hb
      · exact False.elim (h hb)
      · exact he b ((a.mem_free b).mpr hb)
  }

theorem lower_ok (a : Lit B (Option V)) (h : none ∉ a.atom.vars)
    (i : I) (x : Point) (ρ : V → Point) :
    (a.lower h).ok i ρ ↔ a.ok i (push x ρ) := by
  change a.atom.test i (push dummy ρ) = a.want ↔ _
  rw [a.atom.depends i (push dummy ρ) (push x ρ) (by
    rintro (_ | b) hb
    · exact False.elim (h hb)
    · rfl)]
  rfl

theorem near_or_false (a : Lit B (Option V)) (hx : none ∈ a.atom.vars)
    (i : I) (x : Point) (ρ : V → Point) (r : Nat) (hr : a.atom.rad ≤ r)
    (h : ¬∀ b ∈ a.free, Near r x.block (pos ρ b)) :
    a.ok i (push x ρ) ↔ a.want = false := by
  have ht : a.atom.test i (push x ρ) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    apply h
    intro b hb
    have hn : Near a.atom.rad x.block (pos ρ b) :=
      a.atom.narrow _ _ ht none hx (some b) ((a.mem_free b).mp hb)
    unfold Near at *
    omega
  unfold ok
  rw [ht, eq_comm]

end Lit

def bound {X : Type} (f : X → Nat) : List X → Nat
  | [] => 1
  | a :: t => max (f a) (bound f t)

theorem bound_ge {X : Type} (f : X → Nat) (s : List X) (x : X) (hx : x ∈ s) :
    f x ≤ bound f s := by
  induction s with
  | nil => simp at hx
  | cons a t ih =>
    rw [bound]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

theorem bound_pos {X : Type} (f : X → Nat) (s : List X) : 1 ≤ bound f s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

abbrev Inner (B : Blocks I) (V : Type) := List (Lit B (Option V))

def support (L : Inner B V) : List V := L.flatMap Lit.free

def Close (r : Nat) (s : List V) (k : Nat) (ρ : V → Point) : Prop :=
  ∀ a ∈ s, Near r k (pos ρ a)

theorem close_cons (r : Nat) (a : Lit B (Option V)) (L : Inner B V) (k : Nat) (ρ : V → Point) :
    Close r (support (a :: L)) k ρ ↔ Close r a.free k ρ ∧ Close r (support L) k ρ := by
  simp only [Close, support, List.flatMap_cons, List.mem_append]
  exact ⟨fun h => ⟨fun b hb => h b (.inl hb), fun b hb => h b (.inr hb)⟩,
    fun ⟨h, g⟩ b hb => hb.elim (h b) (g b)⟩

structure Branch (B : Blocks I) (V : Type) where
  word : Test B (Option V)
  outside : List (Lit B V)
  inside : Inner B V

namespace Branch

def sat (d : Branch B V) (r : Nat) (i : I) (x : Point) (ρ : V → Point) : Prop :=
  d.word.sat (letters B i) (push x.block (pos ρ)) ∧ All d.outside i ρ ∧
  Close r (support d.inside) x.block ρ ∧ All d.inside i (push x ρ)

/-- True for an active literal only on its near branch. On the far
branch its unsigned test is false, fixing the required polarity. -/
def extend (d : Branch B V) (r : Nat) (a : Lit B (Option V)) :
    List (Branch B V) :=
  letI : Decidable (none ∈ a.atom.vars) :=
    decidable_of_iff (a.atom.vars.any Option.isNone = true) (by simp [List.any_eq_true])
  if h : none ∈ a.atom.vars then
    let near := { d with inside := a :: d.inside }
    if a.want then [near] else
      [near, { d with word := .conj (.neg (.close r a.free)) d.word }]
  else
    [{ d with outside := a.lower h :: d.outside }]

theorem sat_extend (d : Branch B V) (a : Lit B (Option V))
    (r : Nat) (hr : a.atom.rad ≤ r) (i : I) (x : Point) (ρ : V → Point) :
    (∃ e ∈ d.extend r a, e.sat r i x ρ) ↔ a.ok i (push x ρ) ∧ d.sat r i x ρ := by
  unfold extend
  split
  next h =>
    have hg : (Word.close r a.free).sat (letters B i) (push x.block (pos ρ)) ↔
        Close r a.free x.block ρ := Word.sat_close _ _ _ _ _
    by_cases hn : Close r a.free x.block ρ
    · cases a.want <;> simp [sat, Word.sat, hg, close_cons, hn] <;> grind
    · have hp := a.near_or_false h i x ρ r hr hn
      cases he : a.want <;> simp [sat, Word.sat, hg, close_cons, hn, hp, he]
  next h =>
    simp [sat, a.lower_ok h i x ρ]
    grind

def splitAll (w : Test B (Option V)) (r : Nat) :
    Inner B V → List (Branch B V)
  | [] => [⟨w, [], []⟩]
  | a :: t => (splitAll w r t).flatMap (fun d => d.extend r a)

theorem sat_splitAll (w : Test B (Option V)) (r : Nat) (L : Inner B V)
    (h : ∀ a ∈ L, a.atom.rad ≤ r) (i : I) (x : Point) (ρ : V → Point) :
    (∃ d ∈ splitAll w r L, d.sat r i x ρ) ↔
      w.sat (letters B i) (push x.block (pos ρ)) ∧ All L i (push x ρ) := by
  induction L with
  | nil => simp [splitAll, sat, All, Close, support]
  | cons a t ih =>
    rw [splitAll, some_flat, all_cons]
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [sat_extend _ a r ha]
    constructor
    · rintro ⟨d, hd, hl, hs⟩
      obtain ⟨hw, hall⟩ := ht.mp ⟨d, hd, hs⟩
      exact ⟨hw, hl, hall⟩
    · rintro ⟨hw, hl, hall⟩
      obtain ⟨d, hd, hs⟩ := ht.mpr ⟨hw, hall⟩
      exact ⟨d, hd, hl, hs⟩

end Branch

/-! ## The simultaneous search in one finite block -/

namespace Inner

def height (L : Inner B V) := bound (fun a => a.atom.height) L

def search (L : Inner B V) (r : Nat) (i : I) (k : Nat) (ρ : V → Point) : Bool :=
  (support L).all (fun a => decide (Near r k (pos ρ a))) &&
  (B.cells i k).any fun n =>
    L.all fun a => decide (a.atom.test i (push ⟨k, n⟩ ρ) = a.want)

theorem search_iff (L : Inner B V) (r : Nat) (i : I) (k : Nat) (ρ : V → Point) :
    L.search r i k ρ = true ↔ Close r (support L) k ρ ∧
      ∃ n ∈ B.cells i k, All L i (push ⟨k, n⟩ ρ) := by
  simp [search, Close, List.all_eq_true, List.any_eq_true, All, Lit.ok]

theorem search_congr (L : Inner B V) (r : Nat) (i j : I) (k l : Nat) (ρ σ : V → Point)
    (hc : B.cells i k = B.cells j l)
    (hn : ∀ a ∈ support L, Near r k (pos ρ a) ↔ Near r l (pos σ a))
    (ht : ∀ n, ∀ a ∈ L, a.atom.test i (push ⟨k, n⟩ ρ) = a.atom.test j (push ⟨l, n⟩ σ)) :
    L.search r i k ρ = L.search r j l σ := by
  rw [Bool.eq_iff_iff, search_iff, search_iff, hc]
  apply and_congr
  · exact ⟨fun h a ha => (hn a ha).mp (h a ha), fun h a ha => (hn a ha).mpr (h a ha)⟩
  · apply exists_congr
    intro n
    apply and_congr_right
    intro _
    unfold All Lit.ok
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    rw [ht n a ha]

theorem active (L : Inner B V) (a : Lit B (Option V)) (ha : a ∈ L)
    (v : V) (hv : some v ∈ a.atom.vars) : v ∈ support L :=
  List.mem_flatMap.mpr ⟨a, ha, (a.mem_free v).mpr hv⟩

theorem search_depends (L : Inner B V) (r : Nat) (i : I) (k : Nat) (ρ σ : V → Point)
    (h : ∀ a ∈ support L, ρ a = σ a) : L.search r i k ρ = L.search r i k σ := by
  apply search_congr _ _ _ _ _ _ _ _ rfl
  · intro a ha
    simp [pos, h a ha]
  · intro n a ha
    apply a.atom.depends
    rintro (_ | b) hb
    · rfl
    · exact h b (L.active a ha b hb)

/-- Translation to a different input preserves the whole search, including
the answer when the block has no entries or there are no active tests. -/
theorem search_stable (L : Inner B V) (r : Nat) (i j : I) (k l : Nat) (ρ σ : V → Point)
    (hk : L.height ≤ k) (hl : L.height ≤ l) (he : B.start i + k = B.start j + l)
    (h : ∀ a ∈ support L, Aligned B L.height i j (ρ a) (σ a)) :
    L.search r i k ρ = L.search r j l σ := by
  have hh : 1 ≤ L.height := bound_pos _ _
  apply search_congr _ _ _ _ _ _ _ _ (B.align i j k l (by omega) (by omega) he)
  · intro a ha
    have := (h a ha).2.2.1
    unfold Near pos
    omega
  · intro n a ha
    have hb : a.atom.height ≤ L.height := bound_ge (fun z => z.atom.height) L a ha
    apply a.atom.stable
    rintro (_ | b) hb'
    · exact ⟨Nat.le_trans hb hk, Nat.le_trans hb hl, he, rfl⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h b (L.active a ha b hb')
      exact ⟨Nat.le_trans hb h₁, Nat.le_trans hb h₂, h₃, h₄⟩

/-- With no remaining active variables, a single unary color suffices. -/
def color (L : Inner B V) (r : Nat) (h : support L = []) : Color B where
  height := L.height
  bit := fun i k => L.search r i k (fun _ => Lit.dummy)
  stable := by
    intro i j k l hk hl he
    exact L.search_stable r i j k l _ _ hk hl he (by simp [h])

theorem color_eq (L : Inner B V) (r : Nat) (h : support L = []) (i : I) (k : Nat)
    (ρ : V → Point) : (L.color r h).bit i k = L.search r i k ρ :=
  L.search_depends r i k _ ρ (by simp [h])

end Inner

/-- A signed displacement with absolute value at most r. -/
structure Offset (r : Nat) where
  forward : Bool
  steps : Fin (r + 1)

namespace Offset

variable {r : Nat}

def choices (r : Nat) : List (Offset r) :=
  [false, true].flatMap fun b => (List.finRange (r+1)).map fun n => ⟨b, n⟩

theorem mem_choices (o : Offset r) : o ∈ choices r := by
  exact List.mem_flatMap.mpr ⟨o.forward, by cases o.forward <;> simp,
    List.mem_map.mpr ⟨o.steps, List.mem_finRange _, rfl⟩⟩

def target (o : Offset r) (k : Nat) : Nat :=
  if o.forward then k + o.steps.val else k - o.steps.val

/-- In a backward step the word test excludes underflow at zero. -/
def guard (o : Offset r) (a : V) : Word C (Option V) :=
  if o.forward then .exactAdd none (some a) o.steps.val
  else .exactAdd (some a) none o.steps.val

theorem forced (o : Offset r) (a : V) (w : Nat → C → Bool) (ρ : V → Nat) (k : Nat)
    (h : (o.guard a).sat w (push k ρ)) : o.target (ρ a) = k := by
  unfold guard at h
  unfold target
  split <;> rename_i ht <;> simp [ht, Word.sat_exactAdd, push] at h <;> omega

theorem cover (a : V) (w : Nat → C → Bool) (ρ : V → Nat) (k : Nat)
    (h : Near r k (ρ a)) : ∃ o : Offset r, (o.guard a).sat w (push k ρ) := by
  unfold Near at h
  by_cases hk : ρ a ≤ k
  · refine ⟨⟨true, ⟨k - ρ a, by omega⟩⟩, ?_⟩
    simp [guard, Word.sat_exactAdd, push, hk]
  · refine ⟨⟨false, ⟨ρ a - k, by omega⟩⟩, ?_⟩
    simp [guard, Word.sat_exactAdd, push, Nat.le_of_not_ge hk]

/-- An exceptional prefix enlarged by r covers every predecessor read. -/
theorem aligned (o : Offset r) {s t k l h : Nat} (hk : h + r ≤ k)
    (hl : h + r ≤ l) (he : s + k = t + l) :
    h ≤ o.target k ∧ h ≤ o.target l ∧ s + o.target k = t + o.target l := by
  have := o.steps.isLt
  unfold target
  split <;> omega

end Offset

/-- A finite search anchored at a retained point is a new local atom.
All active variables lie within r of the same block, giving diameter 2r. -/
def Inner.project (L : Inner B V) (r : Nat) (a : V) (ha : a ∈ support L)
    (o : Offset r) : Atom B V where
  vars := support L
  used := ⟨a, ha⟩
  rad := 2 * r
  height := L.height + r
  test := fun i ρ => L.search r i (o.target (pos ρ a)) ρ
  depends := by
    intro i ρ σ h
    have he : pos ρ a = pos σ a := congrArg Point.block (h a ha)
    rw [he]
    exact L.search_depends _ _ _ _ _ h
  narrow := by
    intro i ρ ht b hb c hc
    have hn := (L.search_iff _ _ _ _).mp ht |>.1
    have h₁ := hn b hb
    have h₂ := hn c hc
    unfold Near at *
    omega
  stable := by
    intro i j ρ σ h
    obtain ⟨hk, hl, he, _⟩ := h a ha
    obtain ⟨hk', hl', he'⟩ := o.aligned hk hl he
    apply L.search_stable r i j _ _ _ _ hk' hl' he'
    intro b hb
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h b hb
    exact ⟨by omega, by omega, h₃, h₄⟩

/-! ## Agreement of the two projections

The word witness fixes the block at which the joint search must succeed.
No atom gets to choose an independent point in that block.
-/

def ExistsPoint (B : Blocks I) (i : I) (p : Point → Prop) : Prop :=
  ∃ k, ∃ n ∈ B.cells i k, p ⟨k, n⟩

namespace Branch

def anchored (d : Branch B V) (r : Nat) (a : V) (ha : a ∈ support d.inside)
    (o : Offset r) : Clause B V where
  word := .ex (.conj d.word (o.guard a))
  lits := ⟨d.inside.project r a ha o, true⟩ :: d.outside

def isolated (d : Branch B V) (r : Nat) (h : support d.inside = []) : Clause B V where
  word := .ex (.conj d.word (.bit (d.inside.color r h) none))
  lits := d.outside

theorem sat_anchored (d : Branch B V) (r : Nat) (a : V) (ha : a ∈ support d.inside)
    (i : I) (ρ : V → Point) :
    (∃ o : Offset r, (d.anchored r a ha o).sat i ρ) ↔
      ExistsPoint B i (fun x => d.sat r i x ρ) := by
  simp only [anchored, Clause.sat, Word.sat, all_cons, Lit.ok, Inner.project]
  constructor
  · rintro ⟨o, ⟨k, hw, hg⟩, hs, hout⟩
    rw [o.forced _ _ _ _ hg, Inner.search_iff] at hs
    obtain ⟨hn, n, hm, hall⟩ := hs
    exact ⟨k, n, hm, hw, hout, hn, hall⟩
  · rintro ⟨k, n, hm, hw, hout, hn, hall⟩
    obtain ⟨o, hg⟩ := Offset.cover a (letters B i) (pos ρ) k (hn a ha)
    refine ⟨o, ⟨k, hw, hg⟩, ?_, hout⟩
    rw [o.forced _ _ _ _ hg, Inner.search_iff]
    exact ⟨hn, n, hm, hall⟩

theorem sat_isolated (d : Branch B V) (r : Nat) (h : support d.inside = [])
    (i : I) (ρ : V → Point) :
    (d.isolated r h).sat i ρ ↔ ExistsPoint B i (fun x => d.sat r i x ρ) := by
  simp only [isolated, Clause.sat, Word.sat]
  constructor
  · rintro ⟨⟨k, hw, hs⟩, hout⟩
    change (d.inside.color r h).bit i k = true at hs
    rw [d.inside.color_eq _ _ _ _ ρ, Inner.search_iff] at hs
    obtain ⟨hn, n, hm, hall⟩ := hs
    exact ⟨k, n, hm, hw, hout, hn, hall⟩
  · rintro ⟨k, n, hm, hw, hout, hn, hall⟩
    refine ⟨⟨k, hw, ?_⟩, hout⟩
    change (d.inside.color r h).bit i k = true
    rw [d.inside.color_eq _ _ _ _ ρ, Inner.search_iff]
    exact ⟨hn, n, hm, hall⟩

def project (d : Branch B V) (r : Nat) : DNF B V :=
  match h : support d.inside with
  | [] => [d.isolated r h]
  | a :: _ => (Offset.choices r).map (d.anchored r a (by simp [h]))

theorem sat_project (d : Branch B V) (r : Nat) (i : I) (ρ : V → Point) :
    DNF.sat (d.project r) i ρ ↔ ExistsPoint B i (fun x => d.sat r i x ρ) := by
  unfold DNF.sat project
  split
  next h => simp [d.sat_isolated r h]
  next a _ h =>
    rw [some_map, ← d.sat_anchored r a (by simp [h])]
    simp [Offset.mem_choices]

end Branch

def Clause.project (c : Clause B (Option V)) : DNF B V :=
  let r := bound (fun a => a.atom.rad) c.lits
  (Branch.splitAll c.word r c.lits).flatMap (fun d => d.project r)

theorem Clause.sat_project (c : Clause B (Option V)) (i : I) (ρ : V → Point) :
    DNF.sat c.project i ρ ↔ ExistsPoint B i (fun x => c.sat i (push x ρ)) := by
  let r := bound (fun a => a.atom.rad) c.lits
  have hr : ∀ a ∈ c.lits, a.atom.rad ≤ r := bound_ge (fun a => a.atom.rad) c.lits
  have he (x : Point) := Branch.sat_splitAll c.word r c.lits hr i x ρ
  unfold DNF.sat project
  rw [some_flat]
  constructor
  · rintro ⟨d, hd, hs⟩
    obtain ⟨k, n, hm, hb⟩ := (d.sat_project _ _ _).mp hs
    refine ⟨k, n, hm, ?_⟩
    simp only [Clause.sat, pos_push]
    exact (he _).mp ⟨d, hd, hb⟩
  · rintro ⟨k, n, hm, hc⟩
    unfold Clause.sat at hc
    rw [pos_push] at hc
    obtain ⟨d, hd, hb⟩ := (he ⟨k, n⟩).mpr hc
    exact ⟨d, hd, (d.sat_project _ _ _).mpr ⟨k, n, hm, hb⟩⟩

def DNF.project (d : DNF B (Option V)) : DNF B V := d.flatMap Clause.project

theorem DNF.sat_project (d : DNF B (Option V)) (i : I) (ρ : V → Point) :
    DNF.sat (DNF.project d) i ρ ↔ ExistsPoint B i (fun x => DNF.sat d i (push x ρ)) := by
  unfold DNF.sat DNF.project
  rw [some_flat]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨k, n, hn, hs⟩ := (c.sat_project _ _).mp h
    exact ⟨k, n, hn, c, hc, hs⟩
  · rintro ⟨k, n, hn, c, hc, hs⟩
    exact ⟨c, hc, (c.sat_project _ _).mpr ⟨k, n, hn, hs⟩⟩

/-! ## Arbitrary quantifier alternations -/

/-- `ex` binds a point (block and index), in contrast to `Word.ex`
which binds just a position. Disjunction and universality are derived. -/
inductive Formula (B : Blocks I) : Type → Type 1 where
  | word {V : Type} (p : Test B V) : Formula B V
  | atom {V : Type} (a : Atom B V) : Formula B V
  | neg {V : Type} (p : Formula B V) : Formula B V
  | conj {V : Type} (p q : Formula B V) : Formula B V
  | ex {V : Type} (p : Formula B (Option V)) : Formula B V

namespace Formula

def sat {V : Type} (i : I) : Formula B V → (V → Point) → Prop
  | .word p, ρ => p.sat (letters B i) (pos ρ)
  | .atom a, ρ => a.test i ρ = true
  | .neg p, ρ => ¬ p.sat i ρ
  | .conj p q, ρ => p.sat i ρ ∧ q.sat i ρ
  | .ex p, ρ => ExistsPoint B i (fun x => p.sat i (push x ρ))

def disj (p q : Formula B V) : Formula B V := .neg (.conj (.neg p) (.neg q))

def univ (p : Formula B (Option V)) : Formula B V := .neg (.ex (.neg p))

theorem sat_disj (p q : Formula B V) (i : I) (ρ : V → Point) :
    (p.disj q).sat i ρ ↔ p.sat i ρ ∨ q.sat i ρ := by
  simp [disj, sat, Classical.or_iff_not_imp_left]

theorem sat_univ (p : Formula B (Option V)) (i : I) (ρ : V → Point) :
    p.univ.sat i ρ ↔ ∀ k, ∀ n ∈ B.cells i k, p.sat i (push ⟨k, n⟩ ρ) := by
  simp [univ, sat, ExistsPoint]

def normalize {V : Type} : Formula B V → DNF B V
  | .word p => [⟨p, []⟩]
  | .atom a => [⟨.top, [⟨a, true⟩]⟩]
  | .neg p => DNF.neg p.normalize
  | .conj p q => DNF.conj p.normalize q.normalize
  | .ex p => DNF.project p.normalize

/-- Uniform in the input, the number of binders and their polarities. -/
theorem sat_normalize (p : Formula B V) (i : I) (ρ : V → Point) :
    DNF.sat p.normalize i ρ ↔ p.sat i ρ := by
  induction p with
  | word p => simp [normalize, DNF.sat, Clause.sat, All, sat]
  | atom a => simp [normalize, DNF.sat, Clause.sat, All, Lit.ok, Word.sat, sat]
  | neg p ih => rw [normalize, DNF.sat_neg, sat, ih]
  | conj p q ih jh => rw [normalize, DNF.sat_conj, sat, ih, jh]
  | ex p ih =>
    rw [normalize, DNF.sat_project, sat]
    simp only [ExistsPoint, ih]

end Formula

/-! ## Finite alphabet and common suffix -/

theorem all_empty (L : List (Lit B Empty)) (i : I) (ρ : Empty → Point) : All L i ρ := by
  intro a _
  obtain ⟨v, _⟩ := a.atom.used
  exact Empty.elim v

def DNF.sentence : DNF B Empty → Test B Empty
  | [] => .neg .top
  | c :: t => .neg (.conj (.neg c.word) (.neg (DNF.sentence t)))

theorem DNF.sat_sentence (d : DNF B Empty) (i : I) (ρ : Empty → Point) :
    (DNF.sentence d).sat (letters B i) (pos ρ) ↔ DNF.sat d i ρ := by
  induction d with
  | nil => simp [sentence, Word.sat, DNF.sat]
  | cons c t ih =>
    rw [sentence, Word.sat, Word.sat, Word.sat, Word.sat, ih]
    unfold DNF.sat
    rw [some_cons]
    simp [Clause.sat, all_empty, Classical.or_iff_not_imp_left]

namespace Word

def relabel {V : Type} (f : C → D) : Word C V → Word D V
  | .top => .top
  | .le a b => .le a b
  | .bit c a => .bit (f c) a
  | .neg p => .neg (p.relabel f)
  | .conj p q => .conj (p.relabel f) (q.relabel f)
  | .ex p => .ex (p.relabel f)

theorem sat_relabel (f : C → D) (p : Word C V) (w : Nat → D → Bool)
    (u : Nat → C → Bool) (ρ : V → Nat) (h : ∀ k c, w k (f c) = u k c) :
    (p.relabel f).sat w ρ ↔ p.sat u ρ := by
  induction p with
  | top => rfl
  | le a b => rfl
  | bit c a => simp [relabel, sat, h]
  | neg _ ih => simp only [relabel, sat, ih]
  | conj _ _ ih jh => simp only [relabel, sat, ih, jh]
  | ex _ ih => simp only [relabel, sat, ih]

end Word

/-- Each occurrence gets its own finite color index. This needs no
equality test on color procedures. -/
structure Code (B : Blocks I) (V : Type) where
  size : Nat
  colors : Fin size → Color B
  formula : Word (Fin size) V

namespace Code

def word (c : Code B V) (i : I) (k : Nat) (a : Fin c.size) : Bool :=
  (c.colors a).bit i k

def combine (c d : Code B V) : Code B V where
  size := c.size + d.size
  colors := Fin.addCases c.colors d.colors
  formula := .conj (c.formula.relabel (Fin.castAdd d.size))
    (d.formula.relabel (Fin.natAdd c.size))

theorem sat_combine (c d : Code B V) (i : I) (ρ : V → Nat) :
    (c.combine d).formula.sat ((c.combine d).word i) ρ ↔
      c.formula.sat (c.word i) ρ ∧ d.formula.sat (d.word i) ρ := by
  unfold combine
  rw [Word.sat]
  apply and_congr
  · apply Word.sat_relabel
    intro k a
    simp [word, Fin.addCases_left]
  · apply Word.sat_relabel
    intro k a
    simp [word, Fin.addCases_right]

def number {V : Type} : Test B V → Code B V
  | .top => ⟨0, Fin.elim0, .top⟩
  | .le a b => ⟨0, Fin.elim0, .le a b⟩
  | .bit c a => ⟨1, fun _ => c, .bit 0 a⟩
  | .neg p =>
    let d := number p
    ⟨d.size, d.colors, .neg d.formula⟩
  | .conj p q => combine (number p) (number q)
  | .ex p =>
    let d := number p
    ⟨d.size, d.colors, .ex d.formula⟩

theorem sat_number (p : Test B V) (i : I) (ρ : V → Nat) :
    (number p).formula.sat ((number p).word i) ρ ↔ p.sat (letters B i) ρ := by
  induction p with
  | top => rfl
  | le _ _ => rfl
  | bit _ _ => rfl
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih jh => rw [number, sat_combine, Word.sat, ih, jh]
  | ex p ih => exact exists_congr fun k => ih (push k ρ)

def height (c : Code B V) := bound (fun a => (c.colors a).height) (List.finRange c.size)

theorem one_le_height (c : Code B V) : 1 ≤ c.height := bound_pos _ _

def offset (c : Code B V) (i : I) := B.start i + (c.height - 1)

/-- The reference word starts at block one of the raw stage-zero input. -/
def common (c : Code B V) (k : Nat) : Fin c.size → Bool := c.word B.base (k + 1)

theorem tail (c : Code B V) (i : I) (k : Nat) :
    c.word i (c.height + k) = c.common (c.offset i + k) := by
  funext a
  have ha : (c.colors a).height ≤ c.height :=
    bound_ge (fun z => (c.colors z).height) _ a (List.mem_finRange a)
  have := c.one_le_height
  unfold common word offset
  apply (c.colors a).stable
  · omega
  · omega
  · rw [B.base_zero]
    omega

end Code

/-- The compiler does not inspect the input or consult an oracle. -/
def compile (p : Formula B Empty) : Code B Empty := Code.number (DNF.sentence p.normalize)

theorem compile_correct (p : Formula B Empty) (i : I) :
    p.sat i Empty.elim ↔ (compile p).formula.sat ((compile p).word i) Empty.elim := by
  have he : pos (Empty.elim : Empty → Point) = Empty.elim := by
    funext a
    exact Empty.elim a
  unfold compile
  rw [Code.sat_number, ← he, DNF.sat_sentence, p.sat_normalize]

/-- Every closed point formula has one fixed first-order sentence over
a finite alphabet. Its word has a bounded exceptional prefix, followed by
a suffix of a single input-independent word. -/
theorem projection (p : Formula B Empty) :
    ∃ (n H : Nat) (q : Word (Fin n) Empty)
      (w : I → Nat → Fin n → Bool) (u : Nat → Fin n → Bool),
      1 ≤ H ∧ (∀ i, p.sat i Empty.elim ↔ q.sat (w i) Empty.elim) ∧
        ∀ i k, w i (H + k) = u (B.start i + (H - 1) + k) :=
  ⟨_, _, (compile p).formula, (compile p).word, (compile p).common,
    (compile p).one_le_height, compile_correct p, (compile p).tail⟩

end FixedQuery.Local
