import FixedQuery.Suffix

/-! Prefix readers for atomic formulas and Boolean operations. -/
namespace FixedQuery.Suffix
open Local Computable
variable {C V : Type} {u : ℕ → C → Bool}

theorem reads_top : Reads (V := V) u .top := by
  exact ⟨Bool, inferInstance, inferInstance, true, fun _ s => s, fun _ _ => true,
    const true, fun _ _ _ _ _ _ => by simp [Word.sat]⟩

theorem reads_le (a b : V) : Reads u (.le a b) := by
  -- Keep the b-flag of the most recent mark of either variable.
  let step := fun (l : Letter C V) (s : Bool) => l.2 b || (!l.2 a && s)
  refine ⟨Bool, inferInstance, inferInstance, false, step, fun _ s => s, snd, ?_⟩
  intro w ρ n t hv _
  have aux (k : ℕ) : Runs.state step false (marks w ρ) k = true ↔
      ρ b < k ∧ (ρ a < k → ρ a ≤ ρ b) := by
    induction k with
    | zero => change false = true ↔ _; simp
    | succ k ih =>
      rw [Runs.state_next]
      simp only [step, marks, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, ih]
      omega
  rw [aux]
  simp [hv, Word.sat]

theorem reads_bit (c : C) (a : V) : Reads u (.bit c a) := by
  let step := fun (l : Letter C V) (s : Bool) => (l.2 a && l.1 c) || s
  refine ⟨Bool, inferInstance, inferInstance, false, step, fun _ s => s, snd, ?_⟩
  intro w ρ n t hv _
  have aux (k : ℕ) : Runs.state step false (marks w ρ) k = true ↔
      ρ a < k ∧ w (ρ a) c = true := by
    induction k with
    | zero => change false = true ↔ _; simp
    | succ k ih =>
      rw [Runs.state_next]
      simp only [step, marks, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
      by_cases h : ρ a = k
      · simp [h]
      · simp [h, show ρ a < k+1 ↔ ρ a < k by omega]
  rw [aux]
  simp [hv, Word.sat]

theorem reads_neg {p : Word C V} (hp : Reads u p) : Reads u (.neg p) := by
  obtain ⟨Q, hQ, eQ, q, d, f, hf, he⟩ := hp
  refine ⟨Q, hQ, eQ, q, d, fun t s => !(f t s), Primrec.not.to_comp.comp hf, ?_⟩
  intro w ρ n t hv hw
  simp [Word.sat, he w ρ n t hv hw]

theorem reads_conj {p r : Word C V} (hp : Reads u p) (hr : Reads u r) :
    Reads u (.conj p r) := by
  obtain ⟨Q, hQ, eQ, q, d, f, hf, he⟩ := hp
  obtain ⟨R, hR, eR, s, g, j, hj, hj'⟩ := hr
  let step := fun a (z : Q × R) => (d a z.1, g a z.2)
  refine ⟨Q × R, inferInstance, inferInstance, (q,s), step,
    fun t z => f t z.1 && j t z.2,
    Primrec.and.to_comp.comp (hf.comp fst (fst.comp snd)) (hj.comp fst (snd.comp snd)), ?_⟩
  intro w ρ n t hv hw
  have aux (k : ℕ) : Runs.state step (q,s) (marks w ρ) k =
      (Runs.state d q (marks w ρ) k, Runs.state g s (marks w ρ) k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Runs.state_next, ih, Runs.state_next, Runs.state_next]
  rw [aux]
  simp [Word.sat, he w ρ n t hv hw, hj' w ρ n t hv hw]

end FixedQuery.Suffix
