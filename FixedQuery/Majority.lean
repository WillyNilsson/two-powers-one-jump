import FixedQuery.Runs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Certifying at least half the outputs are zero

Only observed zero outputs count. The proposal need not be total.
A common finite evaluation budget captures all actual zeros on a finite
window, even though finding that budget in advance may be impossible.
-/

namespace FixedQuery.Majority

open Nat.Partrec (Code)

/-- Count the zero outputs witnessed within a fixed budget. -/
def count (p : ℕ × Code) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun b => Code.evaln p.1 p.2 b = some 0)).card

theorem count_succ (p : ℕ × Code) (n : ℕ) :
    count p (n + 1) =
      if Code.evaln p.1 p.2 n = some 0 then count p n + 1 else count p n := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (by simp)
  · rfl

open Primrec in
theorem count_primrec : Primrec₂ count := by
  let step (p : ℕ × Code) (z : ℕ × ℕ) :=
    if Code.evaln p.1 p.2 z.1 = some 0 then z.2 + 1 else z.2
  have hc : Primrec₂ step := by
    exact Primrec.ite
      (Primrec.eq.comp (Code.primrec_evaln.comp (fst.pair (fst.comp snd))) (const (some 0)))
      (succ.comp (snd.comp snd)) (snd.comp snd)
  apply (Primrec.nat_rec (const 0) hc).of_eq
  intro p n
  induction n with
  | zero => simp [count]
  | succ n ih =>
    change step p (n, _) = count p (n + 1)
    rw [count_succ, ih]

def matrix (a : Code → ℕ → Code) (L : Code → ℕ → ℕ) (p : Code × ℕ) (t : ℕ) : Bool :=
  decide (L p.1 p.2 ≤ 2 * count (t, a p.1 p.2) (L p.1 p.2))

open Computable in
theorem matrix_computable {a : Code → ℕ → Code} {L : Code → ℕ → ℕ}
    (ha : Computable₂ a) (hL : Computable₂ L) : Computable₂ (matrix a L) := by
  apply Computable₂.mk
  have n : Computable fun t : (Code × ℕ) × ℕ => L t.1.1 t.1.2 :=
    hL.comp (fst.comp fst) (snd.comp fst)
  have c := ha.comp (fst.comp (fst (β := ℕ))) (snd.comp fst)
  exact Primrec.nat_le.decide.to_comp.comp n
    (Primrec.nat_double.to_comp.comp (count_primrec.to_comp.comp (snd.pair c) n))

open scoped Classical

theorem count_le (c : Code) (n t : ℕ) :
    count (t, c) n ≤ ((Finset.range n).filter (fun b => 0 ∈ Code.eval c b)).card := by
  apply Finset.card_le_card
  intro b hb
  obtain ⟨hl, he⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hl, Code.evaln_sound he⟩

/-- Only the inputs actually producing zero require successful simulations. -/
theorem count_exact (c : Code) (n : ℕ) :
    ∃ t, ((Finset.range n).filter (fun b => 0 ∈ Code.eval c b)).card = count (t, c) n := by
  have stage (b : ℕ) : ∃ t, 0 ∈ Code.eval c b → 0 ∈ Code.evaln t c b := by
    by_cases h : 0 ∈ Code.eval c b
    · obtain ⟨t, ht⟩ := Code.evaln_complete.mp h
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun he => (h he).elim⟩
  let f (b : ℕ) := (stage b).choose
  refine ⟨(Finset.range n).sup f, le_antisymm ?_ (count_le c n _)⟩
  apply Finset.card_le_card
  intro b hb
  obtain ⟨hl, he⟩ := Finset.mem_filter.mp hb
  have ht : f b ≤ (Finset.range n).sup f := Finset.le_sup hl
  exact Finset.mem_filter.mpr ⟨hl, Code.evaln_mono ht ((stage b).choose_spec he)⟩

theorem matrix_iff (a : Code → ℕ → Code) (L : Code → ℕ → ℕ) (e : Code) (s : ℕ) :
    (∃ t, matrix a L (e, s) t = true) ↔
      L e s ≤ 2 * ((Finset.range (L e s)).filter (fun b => 0 ∈ Code.eval (a e s) b)).card := by
  simp only [matrix, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ht.trans (Nat.mul_le_mul_left 2 (count_le _ _ _))
  · intro h
    obtain ⟨t, he⟩ := count_exact (a e s) (L e s)
    exact ⟨t, by rwa [← he]⟩

end FixedQuery.Majority
