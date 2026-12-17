import Extensions.Peel

/-! Elementary bounds on binary lengths. Invert the sparse inequality
and prove that two nested applications fit the approximation budget. -/
namespace Extensions.BitBudget
open Peel Transport

theorem bits_add (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have x := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_right a.size b.size))
  have y := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_left b.size a.size))
  omega

theorem bits_mul (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (Nat.pow_pos (by decide)))

theorem bits_pow (a k : ℕ) : (a^k).size ≤ a.size*k + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ, pow_mul]
  have h := Nat.pow_le_pow_left (Nat.lt_size_self a).le k
  have p := Nat.pow_pos (n := k) (Nat.pow_pos (n := a.size) (by decide : 0 < 2))
  omega

theorem bits_self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The slope in this affine majorant is freely adjustable. -/
theorem absorb {k : ℕ} (hk : 0 < k) (a : ℕ) :
    k*a.size ≤ a + k*k.size := by
  have lt : a < k*(a/k+1) := Nat.lt_mul_div_succ _ hk
  have b : a.size ≤ k.size + a/k := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact lt.trans_le (Nat.mul_le_mul (Nat.lt_size_self k).le Nat.lt_two_pow_self)
  have h := Nat.mul_le_mul_left k b
  rw [Nat.mul_add] at h
  have := Nat.mul_div_le a k
  omega

theorem cost_bits (C k s : ℕ) :
    (cost C k s).size ≤ (k+1)*(C+8).size + (k+1)*(s+1).size + 1 := by
  rw [← Nat.mul_add,Nat.mul_comm]
  exact (bits_pow _ _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (bits_mul _ _)) _)

def offset (C k : ℕ) :=
  2*((k+1)*(C+8).size + k + 10) + 2*(k+1)*(2*(k+1)).size

def expense (C k x : ℕ) := cost C k (2*x.size.size + offset C k) + 1

def factor (C k x : ℕ) := 2^(expense C k x)

theorem expense_mono (C k : ℕ) : Monotone (expense C k) := by
  intro x y le
  exact Nat.succ_le_succ (cost_mono _ _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.size_le_size le))) _))

theorem factor_mono (C k : ℕ) : Monotone (factor C k) :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (expense_mono C k h)

private theorem invert {M D C k : ℕ}
    (h : M ≤ (D+1)*2^(cost C k (M.size+k+1).size)) :
    (M.size+k+1).size ≤ 2*D.size.size + offset C k := by
  let s := (M.size+k+1).size
  have m : M.size ≤ D.size + cost C k s + 3 := by
    have le := (Nat.size_le_size h).trans (bits_mul _ _)
    rw [Nat.size_pow] at le
    have := bits_add D 1
    have one : Nat.size 1 = 1 := by decide
    unfold s
    omega
  have f : s ≤ D.size.size + (cost C k s).size + k + 7 := by
    have e : s ≤ (D.size + cost C k s + (k+4)).size := Nat.size_le_size (by omega)
    have := bits_add (D.size+cost C k s) (k+4)
    have := bits_add D.size (cost C k s)
    have := bits_self (k+4)
    omega
  have a := absorb (show 0 < 2*(k+1) by omega) (s+1)
  rw [Nat.mul_assoc 2 (k+1) (s+1).size] at a
  have := cost_bits C k s
  change s ≤ _
  unfold offset
  omega

theorem bound {C k : ℕ} (h : RationalGap C) (u v : ℕ) (a b : Peel.Terms)
    (w : weight a + weight b ≤ k) :
    (total 3 v b).natAbs ≤ ((total 2 u a+total 3 v b).natAbs + 1) *
      2^(cost C k (2*(total 2 u a+total 3 v b).natAbs.size.size + offset C k)) := by
  have base := sparse h k _ u v a b w (Nat.lt_size_self _).le
  exact base.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (cost_mono C k (invert base))))

def tail (C k : ℕ) := expense C k 0

theorem loss {C k : ℕ} (h : RationalGap C) : Loss k (tail C k) (factor C k) := by
  intro u v _ hv a b w
  have l := bound h u v a b w
  unfold factor expense
  rw [pow_succ]
  by_cases z : (total 2 u a + total 3 v b).natAbs = 0
  · rw [z] at l ⊢
    have dv : 3^v ∣ (total 3 v b).natAbs := by
      have e := shift 3 0 v b
      rw [zero_add] at e
      rw [e,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_right _ _
    by_contra! p
    have ge := Nat.le_of_dvd (by omega : 0 < (total 3 v b).natAbs) dv
    have lt : 2^(cost C k (2*(0:ℕ).size.size + offset C k)) < 3^v :=
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hv).trans_le
        (Nat.pow_le_pow_left (by decide) _)
    omega
  · rw [← Nat.mul_assoc,Nat.mul_right_comm]
    exact l.trans (Nat.mul_le_mul_right _ (by omega))

end Extensions.BitBudget
