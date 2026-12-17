import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The guarded square test

Arithmetic Lemma 5.1. All variables range over the naturals. The first-order
expansion below keeps the exact coefficient of the remaining multiple of
`M ^ 2`, so it also supplies a positive witness in the converse direction.
-/

namespace FixedQuery.Square

/-- The guarded equation with displacement `r` and modulus `B ^ a - 1`. -/
def Guard (B a b r : ℕ) : Prop :=
  B ^ b = 1 + r * (B ^ a - 1) ^ 2 + 2 * a * B ^ a * (B ^ a - 1) ∧
  b < 3 * B ^ a

variable {B a b r s : ℕ}

private theorem growth (hB : 2 ≤ B) (ha : 3 ≤ a) :
    2 * a + 1 < B ^ a ∧ 2 * a ^ 2 < 3 * B ^ a := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
    omega
  | succ a ha ih =>
    have h := Nat.mul_le_mul_left (B ^ a) hB
    rw [Nat.pow_succ]
    constructor
    · omega
    · have hsq : 2 * (a + 1) ^ 2 < 2 * (2 * a ^ 2) := by
        nlinarith [Nat.mul_le_mul_left a ha]
      omega

private theorem expansion (M q : ℕ) :
    ∃ t : ℕ, (M + 1) ^ q = 1 + (q + t * M) * M ∧
      q ≤ t + 1 ∧ (4 ≤ q → q < t) := by
  induction q with
  | zero => exact ⟨0, by simp, by decide, by decide⟩
  | succ q ih =>
    obtain ⟨t, ht, hq, _⟩ := ih
    refine ⟨q + t * (M + 1), ?_, ?_, ?_⟩
    · rw [Nat.pow_succ, ht]
      ring
    · omega
    · have : t ≤ t * (M + 1) := Nat.le_mul_of_pos_right t (Nat.succ_pos M)
      omega

/-- The upper endpoint `M` has residue zero and cannot represent `y`. -/
private theorem residue_eq {x y M : ℕ} (hx : x ≤ M) (hy : 0 < y)
    (hyM : y < M) (h : x % M = y % M) : x = y := by
  rw [Nat.mod_eq_of_lt hyM] at h
  rcases Nat.eq_or_lt_of_le hx with h' | h'
  · rw [h', Nat.mod_self] at h
    omega
  · rwa [Nat.mod_eq_of_lt h'] at h

/-- Reduction modulo `M` first rules out a nonzero remainder of `b` modulo
`a`. The bound `B ^ (b % a) ≤ M` includes the endpoint. -/
private theorem exponent_dvd {M k : ℕ} (hB : 2 ≤ B) (ha : 3 ≤ a)
    (hM : M + 1 = B ^ a) (hlt : 1 < M) (heq : B ^ b = 1 + k * M) :
    a ∣ b := by
  let q := b / a
  let j := b % a
  have hj : j < a := Nat.mod_lt _ (by omega)
  have hjM : B ^ j ≤ M := by
    have := Nat.pow_lt_pow_right hB hj
    omega
  obtain ⟨t, ht, _⟩ := expansion M q
  have h : B ^ j + ((q + t * M) * B ^ j) * M = 1 + k * M := by
    calc
      _ = (1 + (q + t * M) * M) * B ^ j := by ring
      _ = B ^ (a * q + j) := by rw [← ht, hM, Nat.pow_add, Nat.pow_mul]
      _ = 1 + k * M := by rw [show a * q + j = b from Nat.div_add_mod b a, heq]
  have hmod := congrArg (· % M) h
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
  have hjone := residue_eq hjM (by decide) hlt hmod
  have hjzero : j = 0 := by
    by_contra hne
    exact (Nat.one_lt_pow hne hB).ne' hjone
  exact Nat.dvd_of_mod_eq_zero hjzero

/-- Collect the coefficient of `M` on the right of the guard. -/
private theorem collect {M : ℕ} (hM : M + 1 = B ^ a) :
    1 + r * (B ^ a - 1) ^ 2 + 2 * a * B ^ a * (B ^ a - 1) =
      1 + (2 * a + (r + 2 * a) * M) * M := by
  rw [← hM, Nat.add_sub_cancel]
  ring

private theorem guard_sound (hB : 2 ≤ B) (ha : 3 ≤ a) (hr : Guard B a b r) :
    b = 2 * a ^ 2 := by
  let M := B ^ a - 1
  have hsize := (growth hB ha).1
  have hM : M + 1 = B ^ a := Nat.sub_add_cancel (by omega)
  have haM : 2 * a < M := by omega
  obtain ⟨heq, hbound⟩ := hr
  rw [collect hM] at heq
  obtain ⟨q, hq⟩ := exponent_dvd hB ha hM (by omega) heq
  have hqM : q ≤ M := by
    have := Nat.mul_le_mul_right q ha
    omega
  obtain ⟨t, ht, _⟩ := expansion M q
  rw [hq, Nat.pow_mul, ← hM, ht] at heq
  have h := Nat.mul_right_cancel (show 0 < M by omega) (Nat.add_left_cancel heq)
  have hmod := congrArg (· % M) h
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
  have hq' := residue_eq hqM (by omega) haM hmod
  rw [hq, hq']
  ring

private theorem positive_guard (hB : 2 ≤ B) (ha : 3 ≤ a) :
    ∃ r, Guard B a (2 * a ^ 2) r ∧ 0 < r := by
  let M := B ^ a - 1
  have ⟨hsize, hbound⟩ := growth hB ha
  have hM : M + 1 = B ^ a := Nat.sub_add_cancel (by omega)
  obtain ⟨t, ht, _, hpos⟩ := expansion M (2 * a)
  have hlt : 2 * a < t := hpos (by omega)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hlt.le
  refine ⟨r, ⟨?_, hbound⟩, by omega⟩
  rw [collect hM, ← hr, ← ht, hM, ← Nat.pow_mul]
  congr 1
  ring

/-- The guarded square test of Lemma 5.1. -/
theorem guard_iff (hB : 2 ≤ B) (ha : 3 ≤ a) :
    (∃ r, Guard B a b r) ↔ b = 2 * a ^ 2 := by
  constructor
  · rintro ⟨r, hr⟩
    exact guard_sound hB ha hr
  · rintro rfl
    obtain ⟨r, hr, _⟩ := positive_guard hB ha
    exact ⟨r, hr⟩

/-- For fixed inputs, the displacement is unique. -/
theorem guard_unique (hB : 2 ≤ B) (ha : 3 ≤ a) (hr : Guard B a b r)
    (hs : Guard B a b s) : r = s := by
  have hsize := (growth hB ha).1
  have hM : 0 < B ^ a - 1 := by omega
  have h := Nat.add_right_cancel (hr.1.symm.trans hs.1)
  exact Nat.mul_right_cancel (Nat.pow_pos hM) (Nat.add_left_cancel h)

/-- The displacement is positive and fits below the output power. -/
theorem guard_bounds (hB : 2 ≤ B) (ha : 3 ≤ a) (hr : Guard B a b r) :
    0 < r ∧ r < B ^ b := by
  constructor
  · obtain rfl := guard_sound hB ha hr
    obtain ⟨s, hs, hpos⟩ := positive_guard hB ha
    rwa [guard_unique hB ha hr hs]
  · have hsize := (growth hB ha).1
    have hM : 0 < B ^ a - 1 := by omega
    have hle : r ≤ r * (B ^ a - 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos hM)
    rw [hr.1]
    omega

end FixedQuery.Square
