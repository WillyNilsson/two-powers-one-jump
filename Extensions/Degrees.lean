import Mathlib.Computability.Halting
import Extensions.Arithmetic
import Extensions.Content

/-! Effective interdefinitions with true arithmetic and an explicit
noncomputable fixed query under the exponent graph criterion. -/
namespace Extensions.Degrees

open FixedQuery Jump Substitution Clock Pooling Arithmetic Recurrences
open Nat.Partrec (Code)
open Computable

variable {S : Signature} {P : ℕ → Prop} {r : ℕ} {u : ℕ → ℤ} {c : Fin r → ℤ}

theorem range_re {f : ℕ → ℕ} (h : Computable f) : REPred (fun x => ∃ i, x = f i) := by
  let test (x : ℕ) : ℕ →. Bool := fun i => Part.some (decide (x = f i))
  have p : Partrec₂ test := (Primrec.eq.decide.to_comp.comp fst (h.comp snd)).partrec.to₂
  apply (Partrec.rfind p).dom_re.of_eq
  intro x
  rw [Nat.rfind_dom]
  simp [test]

theorem arithmetic_in (e : Exposes S) : Translates arithmetic S :=
  single_tr (universal e (range_re (Primrec.nat_mul.to_comp.comp Computable.id Computable.id)))

/-- The arithmetic presentation uses the unary predicate of squares.
Arithmetic.multiplication supplies its usual ternary product graph. -/
def Complete (S : Signature) :=
  Translates arithmetic S ∧ Translates S arithmetic ∧
  (∀ O : Set (ℕ →. ℕ), Nat.RecursiveIn O (truth S) ↔ Nat.RecursiveIn O (truth arithmetic)) ∧
  ∃ k, ∀ d, ¬ Compiler.Decides d (holds S k)

theorem no_decider (e : Exposes S) : ∃ k, ∀ d, ¬ Compiler.Decides d (holds S k) := by
  let H (z : ℕ) := (Code.eval (Denumerable.ofNat Code z) 0).Dom
  have re : REPred H := (Code.eval_part.comp (Primrec.ofNat Code).to_comp (const 0)).dom_re
  obtain ⟨k,ok⟩ := universal e re
  refine ⟨k,?_⟩
  intro d hd
  let env (c : Code) := Nat.pair (Encodable.encode c) 0
  have hc : Computable env := Primrec₂.natPair.to_comp.comp Computable.encode (const 0)
  let v (c : Code) := (d.eval (env c)).get (hd.total _)
  have hv : Computable v := (Code.eval_part.comp (const d) hc).of_eq_tot fun _ => Part.get_mem _
  apply ComputablePred.halting_problem 0
  apply (Primrec.eq.decide.to_comp.comp (const 0) hv).computablePred.not.of_eq
  intro c
  have he : d.eval (env c) = Part.some (v c) := Part.eq_some_iff.mpr (Part.get_mem _)
  have h := hd.spec (env c)
  rw [he,Part.mem_some_iff,ok] at h
  simp only [h,not_not]
  simp [H,env,Tarski.lookup_pair_zero]

theorem complete (e : Exposes S) (upper : Translates S arithmetic) : Complete S := by
  have lower := arithmetic_in e
  exact ⟨lower,upper,fun _ => ⟨lower.decide,upper.decide⟩,no_decider e⟩

theorem enumerable (e : Exposes (single P)) (hp : REPred P) : Complete (single P) :=
  complete e (Arithmetic.enumerable hp)

/-- Upper bound for every signed integer recurrence, with no restriction
on its roots. A variable recurrence is not an input to the translator. -/
theorem recurrence_upper (eq : Equation c u) : Translates (Clipping.observed u) arithmetic := by
  obtain ⟨f,hf,a⟩ := Clipping.filter_negative u
  obtain ⟨g,hg,b⟩ := Arithmetic.enumerable (range_re (clip_comp eq))
  exact ⟨_,hg.comp hf,fun z x => (b (f z) x).trans (a z x)⟩

theorem recurrence (eq : Equation c u) (e : Exposes (Clipping.observed u)) :
    Complete (Clipping.observed u) ∧ ¬Content r u := by
  obtain ⟨k,no⟩ := no_decider e
  exact ⟨complete e (recurrence_upper eq),fun h => by
    obtain ⟨d,hd⟩ := (Clipping.upper eq h).1 k
    exact no d hd⟩

end Extensions.Degrees
