import FixedQuery.Runs
import Mathlib.Computability.RecursiveIn

/-!
# Infinitude of halting domains as a total oracle

Zero denotes a positive answer. The upper direction uses a bounded simulation
of the decoded program. In the converse direction a single computable query
to the oracle decides the whole universal-existential matrix.
-/

namespace FixedQuery.Jump

open Nat.Partrec
open scoped Classical

/-- Interpret every natural input as a program, using the zero program
as the default for an unsuccessful decode. -/
def decodeCode (x : ℕ) : Code := (Encodable.decode (α := Code) x).getD .zero

@[simp] theorem decodeCode_encode (e : Code) : decodeCode (Encodable.encode e) = e := by
  simp [decodeCode]

theorem decodeCode_computable : Computable decodeCode :=
  Computable.decode.option_getD (Computable.const Code.zero)

/-- The oracle always answers, with 0 for an infinite domain and 1 otherwise. -/
noncomputable def infOracle : ℕ →. ℕ :=
  fun x => Part.some (if Runs.InfDomain (decodeCode x) then 0 else 1)

theorem infOracle_total (x : ℕ) : (infOracle x).Dom := by
  unfold infOracle
  exact trivial

theorem infOracle_iff (x : ℕ) :
    0 ∈ infOracle x ↔ Runs.InfDomain (decodeCode x) := by
  by_cases h : Runs.InfDomain (decodeCode x) <;> simp [infOracle, h]

theorem infOracle_one_iff (x : ℕ) :
    1 ∈ infOracle x ↔ ¬ Runs.InfDomain (decodeCode x) := by
  by_cases h : Runs.InfDomain (decodeCode x) <;> simp [infOracle, h]

theorem infOracle_encode_iff (e : Code) :
    0 ∈ infOracle (Encodable.encode e) ↔ Runs.InfDomain e := by
  rw [infOracle_iff, decodeCode_encode]

/-- Every input has an ordinary computable Π₂ test with precisely the
oracle's positive semantics. -/
theorem infOracle_piTwo :
    ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧
      ∀ x, (∀ i, ∃ t, R (x, i) t = true) ↔ 0 ∈ infOracle x := by
  let R (p : ℕ × ℕ) := Runs.haltTest (decodeCode p.1, p.2)
  have hc : Computable₂ R :=
    Runs.haltTest_computable.comp
      ((decodeCode_computable.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)) Computable.snd
  exact ⟨R, hc, fun x => (Runs.inf_iff_piTwo (decodeCode x)).symm.trans
    (infOracle_iff x).symm⟩

/-- The transformation is a many-one reduction, with the same output
convention on both sides. -/
theorem piTwo_manyOne {R : ℕ × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ x, infOracle (g x) =
      Part.some (if ∀ i, ∃ t, R (x, i) t = true then 0 else 1) := by
  obtain ⟨f, hf, he⟩ := Runs.piTwo_to_inf hr
  refine ⟨fun x => Encodable.encode (f x), Primrec.encode.to_comp.comp hf, fun x => ?_⟩
  rw [infOracle, decodeCode_encode, ← he x]

/-- A direct use of the oracle constructor, following the computable
specialization map proved above. -/
theorem piTwo_recursiveIn {R : ℕ × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    Nat.RecursiveIn {infOracle}
      (fun x => Part.some (if ∀ i, ∃ t, R (x, i) t = true then 0 else 1)) := by
  obtain ⟨g, hg, he⟩ := piTwo_manyOne hr
  have query : Nat.RecursiveIn {infOracle} infOracle :=
    .oracle infOracle (Set.mem_singleton _)
  have index : Nat.RecursiveIn {infOracle} (fun x => Part.some (g x)) :=
    (Partrec.nat_iff.mp hg.partrec).recursiveIn
  apply (query.comp index).of_eq
  intro x
  exact (Part.bind_some (g x) infOracle).trans (he x)

/-- A predicate supplied through a Π₂ normal form has a total decision
function recursive in the infinitude oracle. -/
theorem recursiveIn_of_piTwo {P : ℕ → Prop}
    (h : ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧
      ∀ x, (∀ i, ∃ t, R (x, i) t = true) ↔ P x) :
    Nat.RecursiveIn {infOracle} (fun x => Part.some (if P x then 0 else 1)) := by
  obtain ⟨R, hr, he⟩ := h
  apply (piTwo_recursiveIn hr).of_eq
  intro x
  rw [he x]

end FixedQuery.Jump
