import FixedQuery.Anchor

/-! A finite natural-number network and a language for its linear observations. -/
namespace FixedQuery.Wiring

inductive Atom (I : Type) where
  | const (x : I) (k : ℕ)
  | add (x y z : I)
  | eq (x y : I)
  | sq (x y : I)

variable {I J X : Type}

def Atom.Holds (v : I → ℕ) : Atom I → Prop
  | .const x k => v x = k
  | .add x y z => v x + v y = v z
  | .eq x y => v x = v y
  | .sq x y => 3 ≤ v x ∧ v y = 2 * v x ^ 2

def Atom.reindex (f : I → J) : Atom I → Atom J
  | .const x k => .const (f x) k
  | .add x y z => .add (f x) (f y) (f z)
  | .eq x y => .eq (f x) (f y)
  | .sq x y => .sq (f x) (f y)

theorem Atom.holds_reindex (f : I → J) (v : J → ℕ) (g : Atom I) :
    (g.reindex f).Holds v ↔ g.Holds (v ∘ f) := by cases g <;> rfl

/-- Homogeneous expressions over a set of observations. -/
inductive Span (S : Set (X → ℕ)) : (X → ℕ) → Prop
  | base {f} (h : f ∈ S) : Span S f
  | zero : Span S (fun _ => 0)
  | add {f g} (a : Span S f) (b : Span S g) : Span S (fun x => f x + g x)
  | scale (n : ℕ) {f} (a : Span S f) : Span S (fun x => n * f x)
  | sum {k : ℕ} {f : Fin k → X → ℕ} (a : ∀ i, Span S (f i)) :
      Span S (fun x => ∑ i, f i x)

/-- A finite conjunction of homogeneous equations and strict inequalities. -/
inductive Checks (S : Set (X → ℕ)) : (X → Prop) → Prop
  | eq {f g} (a : Span S f) (b : Span S g) : Checks S (fun x => f x = g x)
  | lt {f g} (a : Span S f) (b : Span S g) : Checks S (fun x => f x < g x)
  | both {P Q} (a : Checks S P) (b : Checks S Q) : Checks S (fun x => P x ∧ Q x)
  | all {k : ℕ} {P : Fin k → X → Prop} (a : ∀ i, Checks S (P i)) :
      Checks S (fun x => ∀ i, P i x)
  | iff {P Q} (a : Checks S P) (h : ∀ x, P x ↔ Q x) : Checks S Q

open Anchor
variable {h : ℕ}

/-- The two observable functions for each index of a working block. -/
structure Seen (S : Set (X → ℕ)) (B : ℕ) (u : X → Stop h) : Prop where
  main : Span S (fun x => term B (u x).1)
  power : Span S (fun x => B ^ (u x).1)
  digit : ∀ i, Span S (fun x => B ^ (u x).2 i)

/-- Once the block has passed the reading tests the remainder is a signed sum. -/
structure Readable (S : Set (X → ℕ)) (B : ℕ) (u : X → Stop h) : Prop extends Seen S B u where
  rem : Span S (fun x => remainder B (u x).1 (u x).2)

end FixedQuery.Wiring

namespace FixedQuery.Wiring
open Anchor
variable {X J : Type}

/-- Basic observations available after the adjacent-pair guards. -/
def Basic (B : ℕ) (r : X → J → ℕ) : Set (X → ℕ) :=
  {f | ∃ i, f = (fun x => term B (r x i)) ∨ f = (fun x => B ^ r x i)}

/-- Natural-valued signed sums, under guards whose rows have already been imposed. -/
def Extra (S : Set (X → ℕ)) (P : X → Prop) : Set (X → ℕ) :=
  {f | ∃ l m, Span S l ∧ Span S m ∧ ∀ x, P x → f x + l x = m x}

def packed (B : ℕ) (r : X → J → ℕ) (x : X) (i : J × Bool) :=
  if i.2 then term B (r x i.1) else term B (r x i.1 - 1)

end FixedQuery.Wiring
