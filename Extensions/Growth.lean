import Extensions.Solutions

/-! A finite certificate for eventual strict growth. Start with the
first difference. A list of nonnegative integer rates describes
successive operators E-b. Only the first r entries of the final
residual need to vanish, starting at the certified time. -/
namespace Extensions.Growth

open Recurrences Solutions

def step (b : ℕ) (u : ℕ → ℤ) (n : ℕ) := u (n+1) - (b:ℤ)*u n

def Check (r k : ℕ) (u : ℕ → ℤ) : List ℕ → Prop
  | [] => ∀ j : Fin r, u (k+j.val) = 0
  | b::bs => 0 ≤ u k ∧ Check r k (step b u) bs

def Certificate (r k : ℕ) (u : ℕ → ℤ) (b : ℕ) (bs : List ℕ) :=
  1 ≤ b ∧ 0 < step 1 u k ∧ Check r k (step b (step 1 u)) bs

variable {r k b : ℕ} {u : ℕ → ℤ} {c : Fin r → ℤ} {bs : List ℕ}

private theorem stable (eq : Equation c u) (b : ℕ) : Equation c (step b u) :=
  Content.inherit_eq eq (.sub (.shift (k := 1) trivial) (.scale b (.shift (k := 0) trivial)))

private theorem nonnegative (eq : Equation c u) (h : Check r k u bs) :
    ∀ n ≥ k, 0 ≤ u n := by
  induction bs generalizing u with
  | nil =>
    have zero := propagate (d := 0) eq (k := k) (fun i => zero_dvd_iff.mpr (h i))
    intro n hn
    exact le_of_eq (zero_dvd_iff.mp (zero n hn)).symm
  | cons b bs ih =>
    rw [Check] at h
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h.1
    | succ i hi prev =>
      have := ih (stable eq b) h.2 i hi
      have := mul_nonneg (Int.natCast_nonneg b) prev
      unfold step at *
      omega

theorem verify (eq : Equation c u) (h : Certificate r k u b bs) : Growing u := by
  have st := nonnegative (stable (stable eq 1) b) h.2.2
  have pos (i : ℕ) (hi : k ≤ i) : 0 < step 1 u i := by
    induction i, hi using Nat.le_induction with
    | base => exact h.2.1
    | succ j hj prev =>
      have g := mul_pos (show (0:ℤ) < b by have := h.1; omega) prev
      exact g.trans_le (sub_nonneg.mp (st _ hj))
  exact ⟨k,fun i hi => by simpa [step] using pos i hi⟩

end Extensions.Growth
