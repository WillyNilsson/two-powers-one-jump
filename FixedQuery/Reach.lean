import FixedQuery.Runs
import Mathlib.Data.Fintype.Option

/-!
# Reachability on a fixed computable sequence of transitions

The absolute starting time and initial state are the inputs. A distinguished
absorbing state records that a hit occurred, including at the starting time.
-/

namespace FixedQuery.Suffix

def walk {Q : Type} (δ : ℕ → Q → Q) (t : ℕ) (s : Q) : ℕ → Q
  | 0 => s
  | k + 1 => δ (t + k) (walk δ t s k)

variable {Q : Type} (δ : ℕ → Q → Q) (hit : ℕ → Q → Bool)

/-- Once a hit is detected, every subsequent state is `none`. -/
private def monitor (i : ℕ) (u : Option Q) : Option Q :=
  u.bind fun q => cond (hit i q) none (some (δ i q))

open Computable in
private theorem monitor_computable [Primcodable Q] (hc : Computable₂ δ)
    (hd : Computable₂ hit) : Computable₂ (monitor δ hit) := by
  apply Computable₂.mk
  unfold monitor
  apply Computable.snd.option_bind
  apply Computable₂.mk
  exact (hd.comp (fst.comp fst) snd).cond (const none)
    (option_some.comp (hc.comp (fst.comp fst) snd))

/-- Until the first hit the monitored run follows the original walk. -/
private theorem before_hit (t : ℕ) (s : Q) (n : ℕ)
    (h : ∀ k < n, hit (t + k) (walk δ t s k) ≠ true) :
    Runs.run (monitor δ hit) (t, some s) (t + n) = some (walk δ t s n) := by
  induction n with
  | zero => exact Runs.run_before _ _ t le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc, Runs.run_next _ _ (t + n) (Nat.le_add_right t n),
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    have hn := h n (Nat.lt_succ_self n)
    simp [monitor, walk, hn]

private theorem persistent (t : ℕ) (s : Q) (i : ℕ) (hi : t ≤ i)
    (h : Runs.run (monitor δ hit) (t, some s) i = none) (j : ℕ) (hj : i ≤ j) :
    Runs.run (monitor δ hit) (t, some s) j = none := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    rw [Runs.run_next _ _ n (hi.trans hn), ih]
    rfl

private theorem reach_iff_recurrent (t : ℕ) (s : Q) :
    (∃ k, hit (t + k) (walk δ t s k) = true) ↔
      Runs.recurrent (Runs.run (monitor δ hit) (t, some s)) none := by
  constructor
  · intro h
    let k := Nat.find h
    have first : hit (t + k) (walk δ t s k) = true := Nat.find_spec h
    have prior : ∀ j < k, hit (t + j) (walk δ t s j) ≠ true :=
      fun _ hj => Nat.find_min h hj
    have he : Runs.run (monitor δ hit) (t, some s) (t + k + 1) = none := by
      rw [Runs.run_next _ _ (t + k) (Nat.le_add_right t k), before_hit δ hit t s k prior]
      simp [monitor, first]
    intro n
    exact ⟨max n (t + k + 1), le_max_left _ _,
      persistent δ hit t s _ (by omega) he _ (le_max_right _ _)⟩
  · intro h
    obtain ⟨u, hu, he⟩ := h t
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    by_contra never
    rw [before_hit δ hit t s n (fun k _ hk => never ⟨k, hk⟩)] at he
    contradiction

/-- For a fixed finite system, reachability from an arbitrary time and
state is decidable by an ordinary computable predicate. The table of
merging runs may depend on the entire fixed system. -/
theorem reach {Q : Type} [Fintype Q] [Primcodable Q] (δ : ℕ → Q → Q)
    (hit : ℕ → Q → Bool) (hc : Computable₂ δ) (hd : Computable₂ hit) :
    ComputablePred (fun p : ℕ × Q => ∃ k, hit (p.1 + k) (walk δ p.1 p.2 k) = true) := by
  classical
  let F (R : Option Q → Prop) := decide (R none)
  have init : Computable (fun p : ℕ × Q => (p.1, some p.2)) :=
    Computable.fst.pair (Computable.option_some.comp Computable.snd)
  have ans := (Runs.answer_computable F (monitor_computable δ hit hc hd)).comp init
  refine ComputablePred.computable_iff.mpr ⟨_, ans, funext fun p => propext ?_⟩
  exact (reach_iff_recurrent δ hit p.1 p.2).trans decide_eq_true_iff.symm

end FixedQuery.Suffix
