import FixedQuery.LocalComputable

/-!
For a fixed infinite word a finite-state prefix reader only needs an
effective answer on suffixes of that word. This allows quantification
over positions without translating to a deterministic Muller automaton.
-/
namespace FixedQuery.Suffix
open Local

abbrev Letter (C V : Type) := (C → Bool) × (V → Bool)

variable {C V : Type}

def marks (w : ℕ → C → Bool) (ρ : V → ℕ) (i : ℕ) : Letter C V :=
  (w i, fun v => decide (ρ v = i))

def Reads (u : ℕ → C → Bool) (p : Word C V) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : Primcodable Q) (q : Q)
    (step : Letter C V → Q → Q) (out : ℕ → Q → Bool),
    Computable₂ out ∧
    ∀ (w : ℕ → C → Bool) (ρ : V → ℕ) (n t : ℕ), (∀ v, ρ v < n) →
      (∀ k, w (n+k) = u (t+k)) →
      (p.sat w ρ ↔ out t (Runs.state step q (marks w ρ) n) = true)

end FixedQuery.Suffix
