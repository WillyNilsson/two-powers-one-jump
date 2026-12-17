import FixedQuery.Numerical
import Mathlib.Computability.RecursiveIn

/-!
# An oracle that produces ordinary deciders decides every computable Π₂ instance

Two calls are made to the compiler for the same numerical family. Between
the calls the ordinary program returned by the first call is turned into
a rejection search. After the second call an ordinary evaluator runs the
compiled program at zero. Its totality follows from the compiler contract.
-/

namespace FixedQuery.Jump

open Nat.Partrec (Code)
open Encodable (encode)
open Interface.Representation

variable {O : Set (ℕ →. ℕ)}

/-- Once the oracle computation has returned an encoded argument, apply
an ordinary partial recursive function to that argument. -/
private theorem postprocess {α : Type} [Primcodable α] {g : ℕ → α} {f : α →. ℕ}
    (hf : Partrec f) (hg : Nat.RecursiveIn O (fun x => Part.some (encode (g x)))) :
    Nat.RecursiveIn O (fun x => f (g x)) := by
  unfold Partrec at hf
  apply (hf.recursiveIn.comp hg).of_eq
  intro x
  simp [Part.map_id']

/-- Query the compiler on a coefficient computed using the same oracles. -/
private theorem call {compiler : ℕ → Code} {z : ℕ → ℕ}
    (h : Nat.RecursiveIn O (fun t => Part.some (encode (compiler t))))
    (hz : Nat.RecursiveIn O (fun x => Part.some (z x))) :
    Nat.RecursiveIn O (fun x => Part.some (encode (compiler (z x)))) := by
  apply (h.comp hz).of_eq
  intro x
  simp

variable {B n m : ℕ}

/-- A many-one reduction to infinitude becomes an oracle computation
whose output is zero exactly on the target predicate. Both requests are
at positive-only specializations, so correctness just there suffices. -/
theorem marked_of_inf {α : Type} (key : Code → ℕ) (hk : Computable key)
    (F : Code → First.System α) (marks : ∀ c, Compiler.Marked c (F c))
    (compiler : ℕ → Code)
    (ok : ∀ c, Compiler.Decides (compiler (key c))
      (Compiler.Line (F c)))
    (h : Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))))
    {R : ℕ → Prop} (g : ℕ → Code) (hg : Computable g)
    (hR : ∀ x, R x ↔ Runs.InfDomain (g x)) :
    ∃ d : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (d x)) ∧ ∀ x, d x = 0 ↔ R x := by
  let z₁ := fun x => key (g x)
  let search := fun x => Compiler.reject (compiler (z₁ x))
  let z₂ := fun x => key (search x)
  have hz₁ : Nat.RecursiveIn O (fun x => Part.some (z₁ x)) :=
    RecursiveIn.iff_nat.mp (hk.comp hg).computableIn
  have hc : Computable (fun c => key (Compiler.reject c)) :=
    hk.comp Compiler.primitive_reject.to_comp
  have hz₂ : Nat.RecursiveIn O (fun x => Part.some (z₂ x)) :=
    postprocess (f := fun c : Code => Part.some (key (Compiler.reject c)))
      hc.partrec (call h hz₁)
  have he : Partrec (fun c : Code => c.eval 0) :=
    Code.eval_part.comp Computable.id (Computable.const 0)
  have hd : Nat.RecursiveIn O (fun x => (compiler (z₂ x)).eval 0) :=
    postprocess he (call h hz₂)
  let d := fun x => ((compiler (z₂ x)).eval 0).get ((ok (search x)).total 0)
  have result (x : ℕ) : (compiler (z₂ x)).eval 0 = Part.some (d x) :=
    Part.eq_some_iff.mpr (Part.get_mem ((ok (search x)).total 0))
  refine ⟨d, hd.of_eq result, fun x => ?_⟩
  have hh : 0 ∈ (compiler (z₂ x)).eval 0 ↔ Runs.InfDomain (g x) :=
    Compiler.two_calls F marks
      (fun c => compiler (key c)) ok (g x)
  rw [hR, ← hh, result x, Part.mem_some_iff, eq_comm]

theorem positive_of_inf (M : Numerical.Realization B n m) (compiler : ℕ → Code)
    (ok : ∀ c, Compiler.Decides (compiler (specialize B c))
      (Compiler.Line (M.F (specialize B c))))
    (h : Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))))
    {R : ℕ → Prop} (g : ℕ → Code) (hg : Computable g)
    (hR : ∀ x, R x ↔ Runs.InfDomain (g x)) :
    ∃ d : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (d x)) ∧ ∀ x, d x = 0 ↔ R x :=
  marked_of_inf (specialize B) (specialize_computable B)
    (fun c => M.F (specialize B c)) (M.marked standard) compiler ok h g hg hR

/-- Every compiler for the full initial-segment family works on the
positive-only specializations. -/
theorem line_of_inf (M : Numerical.Realization B n m) (compiler : ℕ → Code)
    (ok : ∀ z, Compiler.Decides (compiler z) (Compiler.Line (M.F z)))
    (h : Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))))
    {R : ℕ → Prop} (g : ℕ → Code) (hg : Computable g)
    (hR : ∀ x, R x ↔ Runs.InfDomain (g x)) :
    ∃ d : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (d x)) ∧ ∀ x, d x = 0 ↔ R x :=
  positive_of_inf M compiler (fun c => ok (specialize B c)) h g hg hR

/-- On positive-only specializations the two-record query agrees with
the initial-segment predicate. -/
theorem compiler_of_inf (M : Numerical.Realization B n m) (compiler : ℕ → Code)
    (ok : ∀ z, Compiler.Decides (compiler z) (M.yes z))
    (h : Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))))
    {R : ℕ → Prop} (g : ℕ → Code) (hg : Computable g)
    (hR : ∀ x, R x ↔ Runs.InfDomain (g x)) :
    ∃ d : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (d x)) ∧ ∀ x, d x = 0 ↔ R x := by
  refine positive_of_inf M compiler (fun c => ?_) h g hg hR
  refine ⟨(ok _).total, fun b => ?_⟩
  rw [(ok _).spec, M.agrees, M.line]

/-- Every computable Π₂ matrix reduces to the compiler oracle, allowing
arbitrary oracle sets and requiring no oracle during execution of the
ordinary programs returned by the compiler. -/
theorem compiler_reduces (M : Numerical.Realization B n m) (compiler : ℕ → Code)
    (ok : ∀ z, Compiler.Decides (compiler z) (M.yes z))
    (h : Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))))
    {R : ℕ × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    ∃ d : ℕ → ℕ, Nat.RecursiveIn O (fun x => Part.some (d x)) ∧
      ∀ x, d x = 0 ↔ ∀ i, ∃ t, R (x, i) t = true := by
  obtain ⟨g, hg, hR⟩ := Runs.piTwo_to_inf hr
  exact compiler_of_inf M compiler ok h g hg hR

end FixedQuery.Jump
