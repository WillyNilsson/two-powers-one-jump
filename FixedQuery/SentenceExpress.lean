import FixedQuery.Sentence

/-!
# Effective positive existential code constructors

All variables are de Bruijn indices. Products by the input parameter
are built from successive additions. The recursively inserted code always
uses the same two argument slots, so code generation is primitive recursive
without any substitution operation on codes.
-/

namespace FixedQuery.Tarski

namespace Emit

def add (i j k : ℕ) := Nat.pair 0 (Nat.pair i (Nat.pair j k)) + 1
def le (i j : ℕ) := Nat.pair 1 (Nat.pair i (Nat.pair j 0)) + 1
def const (i k : ℕ) := Nat.pair 2 (Nat.pair i k) + 1
def range (i : ℕ) := Nat.pair 3 (Nat.pair i 0) + 1
def conj (p q : ℕ) := Nat.pair 5 (Nat.pair p q) + 1
def ex (p : ℕ) := Nat.pair 6 p + 1
def eq (i j : ℕ) := conj (le i j) (le j i)

theorem conj_comp : Primrec₂ conj :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 5) Primrec₂.natPair)

theorem ex_comp : Primrec ex :=
  Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 6) .id)

variable (B x : ℕ)

theorem sat_add (i j k : ℕ) : sat B (add i j k) x ↔ lookup x i + lookup x j = lookup x k := by
  simp [add,sat_succ,atom]

theorem sat_le (i j : ℕ) : sat B (le i j) x ↔ lookup x i ≤ lookup x j := by
  simp [le,sat_succ,atom]

theorem sat_const (i k : ℕ) : sat B (const i k) x ↔ lookup x i = k := by
  simp [const,sat_succ,atom]

theorem sat_range (i : ℕ) : sat B (range i) x ↔ Numerical.rangeB B (lookup x i) := by
  simp [range,sat_succ,atom]

theorem sat_conj (p q : ℕ) : sat B (conj p q) x ↔ sat B p x ∧ sat B q x := by
  simp [conj,sat_succ]

theorem sat_ex (p : ℕ) : sat B (ex p) x ↔ ∃ y, sat B p (Nat.pair y x) := by
  simp [ex,sat_succ]

theorem sat_eq (i j : ℕ) : sat B (eq i j) x ↔ lookup x i = lookup x j := by
  rw [eq,sat_conj,sat_le,sat_le]
  exact le_antisymm_iff.symm

end Emit

/-- Only atoms, conjunction, and existential binding are admitted. -/
inductive Positive : ℕ → Prop
  | add (i j k : ℕ) : Positive (Emit.add i j k)
  | le (i j : ℕ) : Positive (Emit.le i j)
  | const (i k : ℕ) : Positive (Emit.const i k)
  | range (i : ℕ) : Positive (Emit.range i)
  | conj {p q : ℕ} (a : Positive p) (b : Positive q) : Positive (Emit.conj p q)
  | ex {p : ℕ} (a : Positive p) : Positive (Emit.ex p)

theorem Positive.eq (i j : ℕ) : Positive (Emit.eq i j) :=
  .conj (.le i j) (.le j i)

/-- Every value of the parameter gives a positive code. There is one
ordinary computable map producing the code from the parameter. -/
def Express (B : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ (∀ z, Positive (g z)) ∧ ∀ z x, sat B (g z) x ↔ P z x

namespace Express

variable {B : ℕ} {P Q : ℕ → ℕ → Prop}

theorem of_iff (hp : Express B P) (he : ∀ z x, P z x ↔ Q z x) : Express B Q := by
  obtain ⟨g,c,h,s⟩ := hp
  exact ⟨g,c,h,fun z x => (s z x).trans (he z x)⟩

theorem and (hp : Express B P) (hq : Express B Q) :
    Express B (fun z x => P z x ∧ Q z x) := by
  obtain ⟨p,c,h,s⟩ := hp
  obtain ⟨q,d,k,t⟩ := hq
  exact ⟨_,Emit.conj_comp.to_comp.comp c d,fun z => .conj (h z) (k z),
    fun z x => (Emit.sat_conj B x (p z) (q z)).trans (and_congr (s z x) (t z x))⟩

theorem ex (hp : Express B P) : Express B (fun z x => ∃ y, P z (Nat.pair y x)) := by
  obtain ⟨p,c,h,s⟩ := hp
  exact ⟨_,Emit.ex_comp.to_comp.comp c,fun z => .ex (h z),
    fun z x => (Emit.sat_ex B x (p z)).trans (exists_congr fun y => s _ _)⟩

theorem add (i j k : ℕ) : Express B (fun _ x => lookup x i + lookup x j = lookup x k) :=
  ⟨_,Computable.const _,fun _ => .add i j k,fun _ x => Emit.sat_add B x i j k⟩

theorem le (i j : ℕ) : Express B (fun _ x => lookup x i ≤ lookup x j) :=
  ⟨_,Computable.const _,fun _ => .le i j,fun _ x => Emit.sat_le B x i j⟩

theorem eq (i j : ℕ) : Express B (fun _ x => lookup x i = lookup x j) :=
  ⟨_,Computable.const _,fun _ => .eq i j,fun _ x => Emit.sat_eq B x i j⟩

theorem const (i k : ℕ) : Express B (fun _ x => lookup x i = k) :=
  ⟨_,Computable.const _,fun _ => .const i k,fun _ x => Emit.sat_const B x i k⟩

theorem range (i : ℕ) : Express B (fun _ x => Numerical.rangeB B (lookup x i)) :=
  ⟨_,Computable.const _,fun _ => .range i,fun _ x => Emit.sat_range B x i⟩

theorem lt (i j : ℕ) : Express B (fun _ x => lookup x i < lookup x j) := by
  refine (((const 0 1).and ((add (i+2) 1 0).and (le 0 (j+2))).ex).ex).of_iff ?_
  intro z x
  simp only [lookup_pair_zero,lookup_pair_succ]
  constructor
  · rintro ⟨_,rfl,u,hu,hl⟩
    omega
  · exact fun h => ⟨1,rfl,_,rfl,h⟩

theorem all {n : ℕ} {R : Fin n → ℕ → ℕ → Prop} (h : ∀ i, Express B (R i)) :
    Express B (fun z x => ∀ i, R i z x) := by
  induction n with
  | zero => exact (eq 0 0).of_iff (fun _ _ => by simp)
  | succ n ih =>
    have tail := ih (R := fun i => R i.succ) (fun i => h i.succ)
    exact ((h 0).and tail).of_iff
      (fun z x => (Fin.forall_fin_succ (P := fun i => R i z x)).symm)

end Express

namespace Emit

/-- After two pushes the old multiplicand is in slot 2 and the old
result in slot 3. Slot 0 copies the multiplicand and slot 1 contains
the smaller product. These are precisely the recursive argument slots. -/
def next (p : ℕ) : ℕ :=
  ex (ex (conj (eq 0 2) (conj (add 1 0 3) p)))

def product : ℕ → ℕ
  | 0 => const 1 0
  | z+1 => next (product z)

theorem product_positive (z : ℕ) : Positive (product z) := by
  induction z with
  | zero => exact .const 1 0
  | succ z ih => exact .ex (.ex (.conj (.eq 0 2) (.conj (.add 1 0 3) ih)))

theorem product_primrec : Primrec product := by
  have hn : Primrec next :=
    ex_comp.comp (ex_comp.comp (conj_comp.comp (Primrec.const (eq 0 2))
      (conj_comp.comp (Primrec.const (add 1 0 3)) Primrec.id)))
  refine (Primrec.nat_rec₁ (f := fun _ p => next p) (const 1 0)
    (hn.comp Primrec.snd)).of_eq ?_
  intro z
  induction z with
  | zero => rfl
  | succ z ih => exact congrArg next ih

theorem product_spec (B z x : ℕ) :
    sat B (product z) x ↔ lookup x 1 = z * lookup x 0 := by
  induction z generalizing x with
  | zero => simp [product,sat_const]
  | succ z ih =>
    rw [product,next,sat_ex,Nat.succ_mul]
    simp only [sat_ex,sat_conj,sat_eq,sat_add,ih,lookup_pair_zero,lookup_pair_succ]
    constructor
    · rintro ⟨_,_,rfl,h,rfl⟩
      exact h.symm
    · exact fun h => ⟨_,_,rfl,h.symm,rfl⟩

end Emit

namespace Express
variable {B : ℕ}

/-- The two marked slots can be any indices, including the same index. -/
theorem mul (i j : ℕ) : Express B (fun z x => lookup x i = z * lookup x j) := by
  have hp : Express B (fun z x => lookup x 1 = z * lookup x 0) :=
    ⟨_,Emit.product_primrec.to_comp,Emit.product_positive,Emit.product_spec B⟩
  refine (((eq 1 (i+2)).and ((eq 0 (j+2)).and hp)).ex.ex).of_iff ?_
  intro z x
  simp only [lookup_pair_zero,lookup_pair_succ]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem comp {P : ℕ → ℕ → Prop} (hp : Express B P) {f : ℕ → ℕ} (hf : Computable f) :
    Express B (fun z x => P (f z) x) := by
  obtain ⟨g,c,h,s⟩ := hp
  exact ⟨_,c.comp hf,fun z => h (f z),fun z x => s (f z) x⟩

theorem mul_comp (i j : ℕ) {f : ℕ → ℕ} (hf : Computable f) :
    Express B (fun z x => lookup x i = f z * lookup x j) :=
  (mul i j).comp hf

theorem scale (i j k : ℕ) : Express B (fun _ x => lookup x i = k * lookup x j) :=
  mul_comp i j (Computable.const k)

end Express

end FixedQuery.Tarski
