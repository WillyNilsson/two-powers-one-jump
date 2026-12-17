import FixedQuery.JumpNormal
import FixedQuery.JumpHalting

/-!
# Searching for a failed row with the halting oracle

For a computable Boolean matrix, one ordinary program searches each row.
The halting oracle decides whether that row has any witness. Searching for
the first negative answer therefore terminates exactly on the complement
of the universal-existential predicate.
-/

namespace FixedQuery.Jump
open Computable
open scoped Classical

private theorem failed_row {R : ℕ × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    Nat.RecursiveIn {haltOracle} (fun p =>
      Part.some (if ∃ t, R p.unpair t = true then 1 else 0)) := by
  obtain ⟨g, hg, he⟩ :=
    Runs.specialize_domain (f := fun x i => Runs.witness R (x,i)) (Runs.witness_partrec hr)
  let key := fun p : ℕ => Nat.pair (Encodable.encode (g p.unpair.1)) p.unpair.2
  have hk : Computable key :=
    Computable.encode.comp ((hg.comp (fst.comp unpair)).pair (snd.comp unpair))
  have hk' : Nat.RecursiveIn {haltOracle} (fun p => Part.some (key p)) :=
    RecursiveIn.iff_nat.mp hk.computableIn
  have ask : Nat.RecursiveIn {haltOracle} haltOracle :=
    .oracle haltOracle (Set.mem_singleton _)
  have hc : Computable (fun y : ℕ => 1 - y) :=
    Primrec.nat_sub.to_comp.comp (const 1) Computable.id
  have flip : Nat.RecursiveIn {haltOracle} (fun y : ℕ => Part.some (1-y)) :=
    RecursiveIn.iff_nat.mp hc.computableIn
  apply (flip.comp (ask.comp hk')).of_eq
  intro p
  have h : halts (key p) ↔ ∃ t, R p.unpair t = true := by
    simp only [key, halts, machine, Nat.unpair_pair]
    simpa using (he p.unpair.1 p.unpair.2).trans (Runs.witness_dom R p.unpair)
  by_cases right : ∃ t, R p.unpair t = true <;> simp [haltOracle, h, right]

/-- Every negated computable Π₂ test is the domain of one partial function
relative to the ordinary halting oracle. -/
theorem not_piTwo_relative {R : ℕ × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn {haltOracle} f ∧
      ∀ x, (f x).Dom ↔ ¬ (∀ i, ∃ t, R (x,i) t = true) := by
  refine ⟨_, (failed_row hr).rfind, fun x => ?_⟩
  refine Nat.rfind_dom.trans ?_
  rw [not_forall]
  apply exists_congr
  intro i
  by_cases h : ∃ t, R (x,i) t = true <;> simp [h]

/-- A single search, independent of the program index. At bound i the
ordinary program looks for a halting input at least i. -/
theorem finite_relative :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn {haltOracle} f ∧
      ∀ x, (f x).Dom ↔ ¬ Runs.InfDomain (decodeCode x) := by
  obtain ⟨R, hr, he⟩ := infOracle_piTwo
  obtain ⟨f, hf, hh⟩ := not_piTwo_relative hr
  exact ⟨f, hf, fun x => (hh x).trans (not_congr ((he x).trans (infOracle_iff x)))⟩

end FixedQuery.Jump
