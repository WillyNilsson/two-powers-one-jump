import FixedQuery.SuffixAtoms
import FixedQuery.SuffixEx

/-!
A word sentence on computable finite prefixes and arbitrary shifts of
one computable word. The finite tables used to compute reachability can
depend on the formula and the whole common word.
-/
namespace FixedQuery.Suffix
open Local Computable

variable {C V I X : Type} [Fintype C] [Primcodable (C → Bool)]
  [Primcodable I] [Primcodable X] {u : ℕ → C → Bool}

theorem reads (hu : Computable u) (p : Word C V) : Reads u p := by
  induction p with
  | top => exact reads_top
  | le a b => exact reads_le a b
  | bit c a => exact reads_bit c a
  | neg _ ih => exact reads_neg ih
  | conj _ _ ih jh => exact reads_conj ih jh
  | ex _ ih => exact reads_ex hu ih

theorem word (p : Word C Empty) (hu : Computable u)
    {w : X → ℕ → C → Bool} (hw : Computable₂ w)
    {n t : X → ℕ} (hn : Computable n) (ht : Computable t)
    (tail : ∀ x k, w x (n x+k) = u (t x+k)) :
    ComputablePred (fun x => p.sat (w x) Empty.elim) := by
  classical
  obtain ⟨Q, hQ, eQ, q, d, f, hf, he⟩ := reads hu p
  let step (a : C → Bool) := d (a, Empty.elim)
  have hs := (Runs.state_computable step q hw).comp Computable.id hn
  refine ComputablePred.computable_iff.mpr ⟨_, hf.comp ht hs, funext fun x => propext ?_⟩
  have heq : Runs.state d q (marks (w x) Empty.elim) (n x) = Runs.state step q (w x) (n x) := by
    have hh (i : ℕ) : marks (w x) Empty.elim i = (w x i, Empty.elim) :=
      Prod.ext rfl (funext fun v => nomatch v)
    induction n x with
    | zero => rfl
    | succ k ih => rw [Runs.state_next, ih, hh, Runs.state_next]
  exact (he (w x) Empty.elim (n x) (t x) (fun v => nomatch v) (tail x)).trans (by rw [heq]; rfl)

/-- Direct semantic elimination of every first-order position quantifier after
local projection. No word recognizer is supplied as a hypothesis. -/
theorem point {B : Blocks I} (p : Formula B Empty) (hp : p.Effective)
    (hc : Computable₂ B.cells) (hs : Computable B.start)
    {choose : X → I} (hchoose : Computable choose)
    {P : X → Prop} (hP : ∀ x, P x ↔ p.sat (choose x) Empty.elim) : ComputablePred P := by
  let c := compile p
  have hw : Computable₂ (fun x => c.word (choose x)) :=
    (word_computable hp hc).comp (hchoose.comp fst) snd
  have h := word c.formula (common_computable hp hc) hw
    (const c.height) (c.offset_computable hs |>.comp hchoose) (fun x => c.tail (choose x))
  exact h.of_eq fun x => ((hP x).trans (compile_correct p (choose x))).symm

end FixedQuery.Suffix
