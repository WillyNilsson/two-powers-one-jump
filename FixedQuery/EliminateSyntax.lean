import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Two sorts of variables for quantifier elimination

The parameters S and U name sequences and unary index predicates.
A names ordinary values and I names indices. Free ordinary values may
even be signed. Bound ordinary values range over the naturals.
-/

namespace FixedQuery.Eliminate

def push {A X : Type} (x : X) (ρ : A → X) : Option A → X
  | none => x
  | some a => ρ a

inductive Term (S A I : Type) where
  | lit (z : ℤ)
  | var (a : A)
  | seq (s : S) (i : I)
  | add (t u : Term S A I)
  | scale (z : ℤ) (t : Term S A I)

inductive Form (S U A : Type) : Type → Type 1 where
  | pos {I : Type} (t : Term S A I) : Form S U A I
  | dvd {I : Type} (d : ℕ) (hd : 0 < d) (t : Term S A I) : Form S U A I
  | test {I : Type} (u : U) (i : I) : Form S U A I
  | neg {I : Type} (p : Form S U A I) : Form S U A I
  | conj {I : Type} (p q : Form S U A I) : Form S U A I
  | ex {I : Type} (p : Form S U A (Option I)) : Form S U A I

inductive Query (S U : Type) : Type → Type → Type 1 where
  | pos {A I : Type} (t : Term S A I) : Query S U A I
  | dvd {A I : Type} (d : ℕ) (hd : 0 < d) (t : Term S A I) : Query S U A I
  | test {A I : Type} (u : U) (i : I) : Query S U A I
  | range {A I : Type} (s : S) (t : Term S A I) : Query S U A I
  | neg {A I : Type} (p : Query S U A I) : Query S U A I
  | conj {A I : Type} (p q : Query S U A I) : Query S U A I
  | ex {A I : Type} (p : Query S U A (Option I)) : Query S U A I
  | value {A I : Type} (p : Query S U (Option A) I) : Query S U A I

variable {S U A I : Type} (f : S → ℕ → ℤ) (g : U → ℕ → Prop)

def Term.eval (ρ : A → ℤ) (ν : I → ℕ) : Term S A I → ℤ
  | .lit z => z
  | .var a => ρ a
  | .seq s i => f s (ν i)
  | .add t u => t.eval ρ ν + u.eval ρ ν
  | .scale z t => z * t.eval ρ ν

def Form.sat (ρ : A → ℤ) {I : Type} (ν : I → ℕ) : Form S U A I → Prop
  | .pos t => 0 ≤ t.eval f ρ ν
  | .dvd d _ t => (d : ℤ) ∣ t.eval f ρ ν
  | .test u i => g u (ν i)
  | .neg p => ¬ p.sat ρ ν
  | .conj p q => p.sat ρ ν ∧ q.sat ρ ν
  | .ex p => ∃ i : ℕ, p.sat ρ (push i ν)

def Query.sat {A I : Type} (ρ : A → ℤ) (ν : I → ℕ) : Query S U A I → Prop
  | .pos t => 0 ≤ t.eval f ρ ν
  | .dvd d _ t => (d : ℤ) ∣ t.eval f ρ ν
  | .test u i => g u (ν i)
  | .range s t => 0 ≤ t.eval f ρ ν ∧ ∃ i : ℕ, t.eval f ρ ν = f s i
  | .neg p => ¬ p.sat ρ ν
  | .conj p q => p.sat ρ ν ∧ q.sat ρ ν
  | .ex p => ∃ i : ℕ, p.sat ρ (push i ν)
  | .value p => ∃ y : ℕ, p.sat (push (y : ℤ) ρ) ν

end FixedQuery.Eliminate
