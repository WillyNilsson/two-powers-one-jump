import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Disagreement on a finite prefix

The prefix of length L consists of 0 through L − 1. R marks reported
rejections, while P marks the inputs that should be accepted.
-/

namespace FixedQuery.Half

open scoped Classical

noncomputable def count (R : ℕ → Prop) (L : ℕ) : ℕ :=
  ((Finset.range L).filter R).card

noncomputable def errors (R P : ℕ → Prop) (L : ℕ) : ℕ :=
  count (fun b => ¬ (R b ↔ ¬ P b)) L

variable {R P : ℕ → Prop} {L n : ℕ}

/-- If all inputs should be accepted, each reported rejection is an error. -/
theorem many (h : L ≤ 2 * count R L) (hp : ∀ b, P b) :
    L ≤ 2 * errors R P L := by
  simpa [errors, hp] using h

/-- All positions are reported rejections, errors, or below the cutoff. -/
theorem few (h : 2 * count R L < L) (hp : ∀ b, P b → b < n) :
    L ≤ 2 * errors R P L + 2 * n := by
  let prefixSet := fun T : ℕ → Prop => (Finset.range L).filter T
  have mem (T : ℕ → Prop) {b : ℕ} (hb : b ∈ Finset.range L) (ht : T b) : b ∈ prefixSet T :=
    Finset.mem_filter.mpr ⟨hb, ht⟩
  let A := prefixSet R
  let E := prefixSet (fun b => ¬ (R b ↔ ¬ P b))
  have sub : Finset.range L ⊆ A ∪ E ∪ Finset.range n := by
    intro b hb
    by_cases hr : R b
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inl (mem R hb hr))))
    by_cases ht : P b
    · exact Finset.mem_union.mpr (.inr (Finset.mem_range.mpr (hp b ht)))
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inr (mem (fun b => ¬ (R b ↔ ¬ P b)) hb (fun e => hr (e.mpr ht))))))
  have bound : L ≤ count R L + errors R P L + n := by
    change L ≤ A.card + E.card + n
    calc
      L = (Finset.range L).card := (Finset.card_range L).symm
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ (A ∪ E).card + (Finset.range n).card := Finset.card_union_le ..
      _ ≤ A.card + E.card + n := Nat.add_le_add (Finset.card_union_le A E) (Finset.card_range n).le
  omega

private theorem count_succ (S : ℕ → Prop) (k : ℕ) :
    count S (k + 1) = count S k + if S k then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hs : S k
  · rw [if_pos hs, if_pos hs, Finset.card_insert_of_notMem]
    exact fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
  · simp [hs]

/-- At most one error per even-odd pair, with at most one position left over. -/
theorem parity (hp : ∀ i j, i ≤ j → P j → P i) (L : ℕ) :
    2 * errors (fun b => b % 2 = 1) P L ≤ L + 1 := by
  let S := fun b : ℕ => ¬ (b % 2 = 1 ↔ ¬ P b)
  have pairs (k : ℕ) : count S (2 * k) ≤ k := by
    induction k with
    | zero => simp [count]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, count_succ, count_succ]
      have hpair : ¬ (S (2 * k) ∧ S (2 * k + 1)) := by
        have h := hp (2 * k) (2 * k + 1) (Nat.le_succ _)
        simp only [S, show (2 * k) % 2 ≠ 1 by omega, show (2 * k + 1) % 2 = 1 by omega,
          false_iff, true_iff, not_not]
        exact fun e => e.1 (h e.2)
      split_ifs <;> first | omega | exact (hpair ⟨by assumption, by assumption⟩).elim
  change 2 * count S L ≤ L + 1
  let k := L / 2
  have h := pairs k
  rcases (show L = 2 * k ∨ L = 2 * k + 1 by unfold k; omega) with he | ho
  · rw [he]
    omega
  · rw [ho, count_succ]
    split <;> omega

end FixedQuery.Half
