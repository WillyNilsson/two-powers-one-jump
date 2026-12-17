import Mathlib.Computability.RE

/-!
# A finite table of pointwise computable predicates

The choice of program may depend on the bound. The hypotheses do not
supply a uniform evaluation algorithm for the whole family.
-/
namespace FixedQuery.Tarski

open Computable
open Nat.Partrec (Code)

private theorem tests (P : ℕ → ℕ → Prop) (h : ∀ i, ComputablePred (P i)) (z : ℕ) :
    ∃ d : ℕ → Bool, Computable d ∧ ∀ x, d x = true ↔ x.unpair.1 ≤ z ∧ P x.unpair.1 x.unpair.2 := by
  classical
  have one (i : ℕ) : Computable (fun x : ℕ =>
      decide (x.unpair.1 = i) && decide (P i x.unpair.2)) :=
    Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp (fst.comp unpair) (const i))
      ((h i).decide.comp (snd.comp unpair))
  induction z with
  | zero =>
    refine ⟨_,one 0,fun x => ?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_iff,Nat.le_zero]
    exact and_congr_right (fun he => by rw [he])
  | succ z ih =>
    obtain ⟨d,hd,he⟩ := ih
    refine ⟨_,Primrec.or.to_comp.comp hd (one (z+1)),fun x => ?_⟩
    simp only [Bool.or_eq_true,he,Bool.and_eq_true,decide_eq_true_iff]
    by_cases hz : x.unpair.1 = z+1
    · simp [hz]
    · have eq : x.unpair.1 ≤ z+1 ↔ x.unpair.1 ≤ z := by omega
      simp [hz,eq]

/-- On paired input (i,y), zero means i is in the table and P i y holds.
All other inputs are rejected by a nonzero output. -/
theorem table (P : ℕ → ℕ → Prop) (h : ∀ i, ComputablePred (P i)) (z : ℕ) :
    ∃ c : Code, (∀ x, (c.eval x).Dom) ∧
      ∀ x, 0 ∈ c.eval x ↔ x.unpair.1 ≤ z ∧ P x.unpair.1 x.unpair.2 := by
  obtain ⟨d,hd,he⟩ := tests P h z
  have hc : Computable (fun x => cond (d x) 0 1 : ℕ → ℕ) := hd.cond (const 0) (const 1)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hc.partrec)
  refine ⟨c,fun x => by rw [hc]; exact trivial,fun x => ?_⟩
  rw [hc,← he x]
  change 0 ∈ Part.some (cond (d x) 0 1) ↔ _
  cases d x <;> simp

end FixedQuery.Tarski
