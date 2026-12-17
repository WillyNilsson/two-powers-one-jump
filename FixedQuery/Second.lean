import FixedQuery.SecondUpper
import FixedQuery.SecondLower

/-!
# The infinitude oracle computes exactly the second jump

FIN, the complement of INF, is the domain of one machine relative to
ordinary halting. Every such domain reduces to FIN by an ordinary
computable many-one map. This characterizes the degree without committing
to an extra numbering of oracle programs.
-/

namespace FixedQuery.Jump
open Computable
open scoped Classical

variable {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ}

/-- The domain formulation of the second level of the arithmetical hierarchy. -/
theorem relative_domain_iff (P : ℕ → Prop) :
    (∃ g : ℕ →. ℕ, Nat.RecursiveIn {haltOracle} g ∧ ∀ x, (g x).Dom ↔ P x) ↔
    ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧
      ∀ x, P x ↔ ¬ (∀ i, ∃ t, R (x,i) t = true) := by
  constructor
  · rintro ⟨g,hg,h⟩
    obtain ⟨R,hr,he⟩ := relative_domain_piTwo hg
    refine ⟨R,hr,fun x => ?_⟩
    rw [he x, not_not, h x]
  · rintro ⟨R,hr,h⟩
    obtain ⟨g,hg,he⟩ := not_piTwo_relative hr
    exact ⟨g,hg,fun x => (he x).trans (h x).symm⟩

/-- FIN is complete under ordinary computable many-one reductions. -/
theorem finite_manyOne (hf : Nat.RecursiveIn {haltOracle} f) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, (f x).Dom ↔ ¬ Runs.InfDomain (decodeCode (g x)) := by
  obtain ⟨R,hr,h⟩ := relative_domain_piTwo hf
  obtain ⟨g,hg,he⟩ := Runs.piTwo_to_inf hr
  refine ⟨fun x => Encodable.encode (g x), Computable.encode.comp hg, fun x => ?_⟩
  rw [decodeCode_encode, ← he x, h x, not_not]

private theorem invert {P : ℕ → Prop}
    (h : Nat.RecursiveIn O (fun x => Part.some (if ¬ P x then 0 else 1))) :
    Nat.RecursiveIn O (fun x => Part.some (if P x then 0 else 1)) := by
  have hc : Computable (fun y : ℕ => 1 - y) :=
    Primrec.nat_sub.to_comp.comp (const 1) Computable.id
  have flip : Nat.RecursiveIn O (fun y : ℕ => Part.some (1-y)) :=
    RecursiveIn.iff_nat.mp hc.computableIn
  apply (flip.comp h).of_eq
  intro x
  by_cases hx : P x <;> simp [hx]

/-- Every oracle set computes INF exactly when it decides the domains
of all partial functions recursive in the ordinary halting oracle.
Zero is the positive answer for the domain test and for INF. -/
theorem second_jump :
    Nat.RecursiveIn O infOracle ↔
      ∀ g : ℕ →. ℕ, Nat.RecursiveIn {haltOracle} g →
        Nat.RecursiveIn O (fun x => Part.some (if (g x).Dom then 0 else 1)) := by
  constructor
  · intro h g hg
    have d := recursiveIn_of_piTwo (relative_domain_piTwo hg)
    apply invert (P := fun x => (g x).Dom)
    apply (d.subst (O' := O) (fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ h)).of_eq
    intro x
    by_cases hx : (g x).Dom <;> simp [hx]
  · intro h
    obtain ⟨g,hg,he⟩ := finite_relative
    apply invert (P := fun x => Runs.InfDomain (decodeCode x))
    apply (h g hg).of_eq
    intro x
    by_cases hx : Runs.InfDomain (decodeCode x) <;> simp [he x,hx]

end FixedQuery.Jump
