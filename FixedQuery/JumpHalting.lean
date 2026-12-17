import FixedQuery.Limit
import Mathlib.Computability.RecursiveIn

/-!
Ordinary halting on a coded program and input. We use zero for a yes.
Only eventual agreement matters. A computation which halts may take
arbitrarily long to change the guess.
-/

namespace FixedQuery.Jump

open Nat.Partrec (Code)
open Computable

def machine (x : ℕ) := Denumerable.ofNat Code x.unpair.1

def halts (x : ℕ) := ((machine x).eval x.unpair.2).Dom

open scoped Classical in
noncomputable def haltOracle (x : ℕ) : Part ℕ :=
  Part.some (if halts x then 0 else 1)

theorem haltOracle_spec (c : Code) (i : ℕ) :
    0 ∈ haltOracle (Nat.pair (Encodable.encode c) i) ↔ (c.eval i).Dom := by
  by_cases h : (c.eval i).Dom <;> simp [haltOracle, halts, machine, Nat.unpair_pair, h]

def guessHalt (x s : ℕ) : ℕ :=
  (Code.evaln s (machine x) x.unpair.2).isSome.toNat

theorem computable_guessHalt : Computable₂ guessHalt := by
  apply Computable₂.mk
  have hc : Computable fun t : ℕ × ℕ => machine t.1 :=
    (Primrec.ofNat Code).to_comp.comp (fst.comp (unpair.comp fst))
  have hi : Computable fun t : ℕ × ℕ => t.1.unpair.2 :=
    snd.comp (unpair.comp fst)
  exact (Primrec.dom_finite Bool.toNat).to_comp.comp
    (Primrec.option_isSome.to_comp.comp
      (Code.primrec_evaln.to_comp.comp ((snd.pair hc).pair hi)))

theorem guessHalt_spec (x y : ℕ) (h : y ∈ haltOracle x) :
    ∃ N, ∀ s ≥ N, 1 - guessHalt x s = y := by
  simp only [haltOracle, Part.mem_some_iff] at h
  subst y
  by_cases hv : halts x
  · rw [if_pos hv]
    obtain ⟨v, h⟩ := Part.dom_iff_mem.mp hv
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp h
    refine ⟨k, fun s hs => ?_⟩
    have eq : Code.evaln s (machine x) x.unpair.2 = some v := Code.evaln_mono hs hk
    simp [guessHalt, eq]
  · rw [if_neg hv]
    refine ⟨0, fun s _ => ?_⟩
    cases he : Code.evaln s (machine x) x.unpair.2 with
    | none => simp [guessHalt, he]
    | some v => exact (hv (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound he⟩)).elim

theorem haltOracle_limit :
    ∃ a : ℕ → ℕ → ℕ, Computable₂ a ∧
      ∀ x y, y ∈ haltOracle x → ∃ N, ∀ s ≥ N, a x s = y := by
  exact ⟨fun x s => 1 - guessHalt x s,
    Primrec.nat_sub.to_comp.comp (const 1) computable_guessHalt, guessHalt_spec⟩

end FixedQuery.Jump
