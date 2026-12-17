import FixedQuery.Compiler

/-!
# Compiling a downward closed line from its first stopping index

Stopping index zero describes an everywhere true line. For a finite line,
the first stopping index is one more than the first rejected input. The
ordinary program specializes a single arithmetic expression to this index.
-/

namespace FixedQuery.Jump

open Nat.Partrec (Code)
open Computable

/-- A stopping test can hold at several positive indices. The first
successful test determines the whole line when the line is downward closed. -/
def Stop (P : ℕ → ℕ → Prop) (x k : ℕ) : Prop :=
  if k = 0 then ∀ i, P x i else ¬ P x (k - 1)

theorem stop_exists (P : ℕ → ℕ → Prop) (x : ℕ) : ∃ k, Stop P x k := by
  by_cases hall : ∀ i, P x i
  · exact ⟨0, by simpa [Stop] using hall⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    exact ⟨i + 1, by simpa [Stop] using hi⟩

/-- The first summand accepts the everywhere true line. Otherwise the
second summand is positive exactly below the first rejected input. -/
private def answer (k n : ℕ) : ℕ := (1 - k) + (k - (n + 1))

private theorem answer_primrec : Primrec₂ answer :=
  Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.const 1) Primrec.fst)
    (Primrec.nat_sub.comp Primrec.fst (Primrec.succ.comp Primrec.snd))

private theorem answer_zero {P : ℕ → ℕ → Prop}
    (down : ∀ x i j, i ≤ j → P x j → P x i) {x k : ℕ}
    (stop : Stop P x k) (first : ∀ j < k, ¬ Stop P x j) (n : ℕ) :
    answer k n = 0 ↔ ¬ P x n := by
  cases k with
  | zero =>
    have hall : ∀ i, P x i := by simpa [Stop] using stop
    simp [answer, hall n]
  | succ k =>
    have hk : ¬ P x k := by simpa [Stop] using stop
    unfold answer
    constructor
    · intro heq hn
      exact hk (down x k n (by omega) hn)
    · intro hn
      have hle : k ≤ n := by
        by_contra h
        exact first (n + 1) (by omega) (by simpa [Stop] using hn)
      omega

/-- A computable map from stopping indices to ordinary total deciders.
Neither the predicate nor the line parameter occurs in the program. -/
theorem cut_factory {P : ℕ → ℕ → Prop} (down : ∀ x i j, i ≤ j → P x j → P x i) :
    ∃ make : ℕ → Code, Computable make ∧ ∀ x k, Stop P x k →
      (∀ j < k, ¬ Stop P x j) → Compiler.Decides (make k) (P x) := by
  have hc : Partrec₂ (fun k n => Part.some (answer k n)) :=
    answer_primrec.to_comp.partrec
  obtain ⟨make, hm, he⟩ := Runs.specialize_program hc
  refine ⟨make, hm, fun x k hstop hfirst => ⟨?_, ?_⟩⟩
  · intro n
    rw [he]
    trivial
  · intro n
    rw [he, Part.mem_some_iff, eq_comm]
    exact answer_zero down hstop hfirst n

/-- At index zero, search for a witness to the current row. At positive
indices, use the universally quantified input as a proposed witness to
the rejected row. The existential variable is then unused. -/
theorem stop_piTwo {P : ℕ → ℕ → Prop} {T : ℕ × ℕ → ℕ → Bool}
    (hc : Computable₂ T) (ht : ∀ x i, P x i ↔ ∃ w, T (x, i) w = true) :
    ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧ ∀ x k,
      (∀ i, ∃ t, R (Nat.pair x k, i) t = true) ↔ Stop P x k := by
  let R (p : ℕ × ℕ) (t : ℕ) :=
    let u := Nat.unpair p.1
    cond (decide (u.2 = 0)) (T (u.1, p.2) t) (!(T (u.1, u.2 - 1) p.2))
  refine ⟨R, ?_, ?_⟩
  · apply Computable₂.mk
    have x : Computable fun v : (ℕ × ℕ) × ℕ => v.1.1.unpair.1 :=
      fst.comp (unpair.comp (fst.comp fst))
    have k : Computable fun v : (ℕ × ℕ) × ℕ => v.1.1.unpair.2 :=
      snd.comp (unpair.comp (fst.comp fst))
    exact Computable.cond (Primrec.eq.decide.to_comp.comp k (const 0))
      (hc.comp (x.pair (snd.comp fst)) snd)
      (Primrec.not.to_comp.comp
        (hc.comp (x.pair (Primrec.nat_sub.to_comp.comp k (const 1))) (snd.comp fst)))
  · intro x k
    cases k <;> simp [R, Stop, ht]

end FixedQuery.Jump
