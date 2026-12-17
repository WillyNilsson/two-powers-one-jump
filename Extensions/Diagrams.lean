import Extensions.Approximation
import Extensions.Machine

/-! Simultaneous copies of finite signed diagrams. The restriction
on the magnitude is on the unshifted sum only. Each good bit still
quantifies over the entire unbounded high domain. -/
namespace Extensions.Diagrams

open Transport Approximation

structure Estimate (K T : ℕ) where
  L : ℕ → ℕ
  mono : Monotone L
  loss : Loss K T L
  slow : Slow L

variable {K T : ℕ}

private theorem divisible (b u : ℕ) (l : List (ℤ × ℕ)) :
    b^u ∣ (total b u l).natAbs := by
  have eq := shift b 0 u l
  rw [zero_add] at eq
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_mul_right _ _

/-- One initial good cut, regardless of how slowly divisors are found.
The offsets on the two axes need not be equal. -/
theorem first (e : Estimate K T) (d : ℕ) :
    ∃ m, ∀ u v, m ≤ u → m ≤ v → Good K u v d := by
  refine ⟨T+d+d*e.L d,?_⟩
  intro u v hu hv a b hw
  by_cases large : d < 3*(total 2 u a+total 3 v b).natAbs
  · exact Or.inr large
  left
  have small : (total 2 u a+total 3 v b).natAbs ≤ d := by omega
  have hb := (e.loss u v (by omega) (by omega) a b hw).trans (Nat.mul_le_mul small (e.mono small))
  have bz : total 3 v b = 0 := by
    by_contra nz
    have low := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (divisible 3 v b)
    have := (Nat.lt_two_pow_self (n := v)).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) v)
    omega
  rw [bz,add_zero] at small ⊢
  by_contra nz
  have low := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (divisible 2 u a)
  have := Nat.lt_two_pow_self (n := u)
  omega

theorem accurate_down {d D X Y : ℕ} {L : ℕ → ℕ}
    (mono : Monotone L) (acc : Accurate L D X Y) (hd : d ≤ D) : Accurate L d X Y := by
  refine ⟨acc.1,acc.2.1,lt_of_le_of_lt ?_ acc.2.2⟩
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd))
  · exact mono (Nat.add_le_add hd (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd)
      (mono (Nat.mul_le_mul_right _ hd))))

theorem sign {A B : ℤ} {D X Y : ℕ} {L : ℕ → ℕ}
    (mono : Monotone L) (acc : Accurate L D X Y)
    (bound : B.natAbs ≤ (A+B).natAbs*L (A+B).natAbs) (small : (A+B).natAbs ≤ D) :
    (0 < (X : ℤ)*A + (Y : ℤ)*B ↔ 0 < A+B) ∧
    ((X : ℤ)*A + (Y : ℤ)*B = 0 ↔ A+B = 0) := by
  have le : B.natAbs ≤ 3*(D+1)*L (smallScale L D X) :=
    bound.trans (Nat.mul_le_mul (by omega) (mono (small.trans (Nat.le_add_right _ _))))
  have tiny : (((Y : ℤ)-X)*B).natAbs < X := by
    rw [Int.natAbs_mul]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ le)
    rw [← Nat.mul_assoc,Nat.mul_comm _ (3*(D+1))]
    exact acc.2.2
  rw [show (X : ℤ)*A + (Y : ℤ)*B = X*(A+B) + ((Y : ℤ)-X)*B by ring]
  rcases lt_trichotomy (A+B) 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show A+B ≤ -1 by omega)
      (show (0 : ℤ) ≤ X by omega)
    rw [mul_neg_one] at this
    omega
  · rw [h] at bound
    have : B = 0 := by simpa using bound
    rw [h,this]
    simp
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ A+B by omega)
      (show (0 : ℤ) ≤ X by omega)
    rw [mul_one] at this
    omega

/-- A single pair of shifts carries all these tests. D can be enlarged
to contain any fixed finite list of thresholds and absolute sums. -/
structure Copy (K T P D h l : ℕ) : Prop where
  period : P ∣ h ∧ P ∣ l
  cuts : ∀ u v d, T ≤ u → T ≤ v → d ≤ D → ¬3 ∣ d →
    (Good K (u+h) (v+l) (d*2^h) ↔ Good K u v d)
  signs : ∀ u v, T ≤ u → T ≤ v → ∀ a b, weight a + weight b ≤ K →
    (total 2 u a + total 3 v b).natAbs ≤ D →
    (0 < total 2 (u+h) a + total 3 (v+l) b ↔ 0 < total 2 u a + total 3 v b) ∧
    (total 2 (u+h) a + total 3 (v+l) b = 0 ↔ total 2 u a + total 3 v b = 0)

theorem copies (e : Estimate K T) {P : ℕ} (hp : 0 < P) (D H : ℕ) :
    ∃ h l, H < h ∧ 0 < l ∧ Copy K T P D h l := by
  obtain ⟨h,l,hh,hl,hp',lp,acc⟩ := simultaneous e.slow P D H hp
  refine ⟨h,l,hh,hl,⟨hp',lp⟩,fun _ _ _ hu hv hd hnd =>
    transport e.loss e.mono hu hv hnd (accurate_down e.mono acc hd),?_⟩
  intro u v hu hv a b hw hsmall
  rw [shift,shift]
  exact sign e.mono acc (e.loss u v hu hv a b hw) hsmall

/-- Interface to the local projection. The producer of a word must show
that copying finite arithmetic observations reproduces its initial transitions
at sufficiently late positions. The transition positions count whole blocks. -/
def LocalRead (K T P n : ℕ) (δ : ℕ → ℕ → ℕ) :=
  ∃ offset : ℕ → ℕ,
    (∀ N, ∃ H, ∀ h > H, N ≤ offset h) ∧
    ∀ length, ∃ D, ∀ h l, 0 < l → Copy K T P D h l →
      ∀ j < length, ∀ p < n, δ (offset h+j) p = δ j p

theorem repeats (e : Estimate K T) {P n : ℕ} (hp : 0 < P) {δ : ℕ → ℕ → ℕ}
    (localRead : LocalRead K T P n δ) : Returns.Repeats δ n := by
  intro length N
  obtain ⟨offset,grow,read⟩ := localRead
  obtain ⟨D,hd⟩ := read length
  obtain ⟨H,hh⟩ := grow N
  obtain ⟨h,l,late,pos,copy⟩ := copies e hp D H
  exact ⟨offset h,hh h late,hd h l pos copy⟩

end Extensions.Diagrams
