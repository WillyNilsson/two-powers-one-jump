import FixedQuery.Runs

/-!
# A Π₂ predicate with no computable stabilizing approximation

For the machine of index x, ask whether arbitrarily late stages s give
output zero on the paired input (x, s). One finite certificate consists of
the stage s and a bound on the computation. A putative approximation has
its own index, at which either stabilized output contradicts the question.
-/

namespace FixedQuery.Limit

open Nat.Partrec (Code)
open Computable

variable {X Y : Type}

/-- The approximation may change its mind finitely often on each input.
There is no uniform bound on the number of changes or on the last one. -/
def Settles (P : X → Prop) (a : X → ℕ → Bool) : Prop :=
  ∀ x, ∃ N, ∀ s ≥ N, (a x s = true ↔ P x)

def Approximable [Primcodable X] (P : X → Prop) : Prop :=
  ∃ a : X → ℕ → Bool, Computable₂ a ∧ Settles P a

theorem Approximable.precomp [Primcodable X] [Primcodable Y] {P : Y → Prop}
    (h : Approximable P) {f : X → Y} (hf : Computable f) :
    Approximable (fun x => P (f x)) := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨fun x => a (f x), ha.comp (hf.comp fst) snd, fun x => he (f x)⟩

theorem Approximable.congr [Primcodable X] {P R : X → Prop}
    (h : Approximable P) (e : ∀ x, P x ↔ R x) : Approximable R :=
  (funext fun x => propext (e x) : P = R) ▸ h

/-- Input p contains the machine index and the stage lower bound.
The witness w encodes a stage followed by an evaluation budget. -/
def matrix (p : ℕ × ℕ) (w : ℕ) : Bool :=
  let v := Nat.unpair w
  decide (p.2 ≤ v.1) &&
    decide (Code.evaln v.2 (Denumerable.ofNat Code p.1) (Nat.pair p.1 v.1) = some 0)

theorem matrix_computable : Computable₂ matrix := by
  apply Computable₂.mk
  have x : Computable fun t : (ℕ × ℕ) × ℕ => t.1.1 := fst.comp fst
  have s : Computable fun t : (ℕ × ℕ) × ℕ => (Nat.unpair t.2).1 := fst.comp (unpair.comp snd)
  have k : Computable fun t : (ℕ × ℕ) × ℕ => (Nat.unpair t.2).2 := snd.comp (unpair.comp snd)
  have c := (Primrec.ofNat Code).to_comp.comp x
  have inp := Primrec₂.natPair.to_comp.comp x s
  exact Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) s)
    (Primrec.eq.decide.to_comp.comp (Code.primrec_evaln.to_comp.comp ((k.pair c).pair inp))
      (const (some 0)))

theorem matrix_iff (x : ℕ) :
    (∀ i, ∃ t, matrix (x, i) t = true) ↔
      ∀ i, ∃ s ≥ i, 0 ∈ Code.eval (Denumerable.ofNat Code x) (Nat.pair x s) := by
  constructor
  · intro h i
    obtain ⟨t, ht⟩ := h i
    simp only [matrix, Bool.and_eq_true, decide_eq_true_iff] at ht
    exact ⟨_, ht.1, Code.evaln_sound ht.2⟩
  · intro h i
    obtain ⟨s, hs, he⟩ := h i
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp he
    rw [Option.mem_def] at hk
    exact ⟨Nat.pair s k, by simp [matrix, hs, hk]⟩

/-- Some index reproduces the given approximation on its own first argument. -/
theorem self_index {a : ℕ → ℕ → Bool} (ha : Computable₂ a) :
    ∃ x, ∀ s, Code.eval (Denumerable.ofNat Code x) (Nat.pair x s) =
      Part.some (a x s).toNat := by
  have hb : Computable Bool.toNat := (Primrec.dom_finite _).to_comp
  have hp : Partrec₂ fun x s => Part.some (a x s).toNat := (hb.comp₂ ha).partrec₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hp)
  refine ⟨Encodable.encode c, fun s => ?_⟩
  simp [hc, Nat.unpaired]

theorem no_limit : ¬Approximable (fun x : ℕ => ∀ i, ∃ t, matrix (x, i) t = true) := by
  rintro ⟨a, ha, settles⟩
  obtain ⟨x, eval⟩ := self_index ha
  obtain ⟨N, stable⟩ := settles x
  have no : ¬ ∀ i, ∃ t, matrix (x, i) t = true := by
    intro yes
    obtain ⟨s, hs, hz⟩ := (matrix_iff x).mp yes N
    rw [eval, (stable s hs).mpr yes] at hz
    simp at hz
  apply no
  apply (matrix_iff x).mpr
  intro i
  have hz : a x (max i N) = false := by
    rw [← Bool.not_eq_true]
    exact fun h => no ((stable _ (le_max_right i N)).mp h)
  exact ⟨max i N, le_max_left _ _, by rw [eval, hz]; simp⟩

theorem inf_no_limit : ¬Approximable Runs.InfDomain := by
  intro h
  obtain ⟨g, hg, he⟩ := Runs.piTwo_to_inf matrix_computable
  exact no_limit ((h.precomp hg).congr fun x => (he x).symm)

end FixedQuery.Limit
