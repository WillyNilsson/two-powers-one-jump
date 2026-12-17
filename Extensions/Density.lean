import Extensions.Approximation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Elementary two-sided density for the word construction.
A single sufficiently accurate ratio, raised to powers, suffices. -/
namespace Extensions.Density

open Approximation

private theorem close {a b : ℚ} (ha : 0 < a) (hab : a < b) :
    ∃ h l : ℕ, let r := (2:ℚ)^h / 3^l
               r ≠ 1 ∧ a*r < b ∧ a < b*r := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨N,hN⟩ := exists_nat_gt (2*b/(b-a))
  have large := (div_lt_iff₀ (by linarith : 0 < b-a)).mp hN
  have hn : (0:ℚ) < N := lt_trans (by exact div_pos (by positivity) (by linarith)) hN
  obtain ⟨h,l,_,_,hl,_,near⟩ := approximate 1 N (by decide) (by exact_mod_cast hn)
  have raw : (N:ℚ)*error h l < 2*2^h := by exact_mod_cast near
  have low : (2:ℚ)^h ≤ 3^l + error h l := by
    have e : (2:ℕ)^h ≤ 3^l + error h l := by unfold error; omega
    exact_mod_cast e
  have high : (3:ℚ)^l ≤ 2^h + error h l := by
    have e : (3:ℕ)^l ≤ 2^h + error h l := by unfold error; omega
    exact_mod_cast e
  have hp : (0:ℚ) < 3^l := by positivity
  have hq : (0:ℚ) < 2^h := by positivity
  refine ⟨h,l,?_,?_,?_⟩
  · intro eq
    have eq' : (2:ℚ)^h = 3^l := (div_eq_one_iff_eq hp.ne').mp eq
    have eqn : (2:ℕ)^h = 3^l := by exact_mod_cast eq'
    have nz := nonzero h l hl
    simp [error,eqn] at nz
  · rw [← mul_div_assoc, div_lt_iff₀ hp]
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [mul_lt_mul_of_pos_right large hq,mul_lt_mul_of_pos_left raw hb,
      mul_le_mul_of_nonneg_left low (mul_pos hn hb).le]
  · rw [← mul_div_assoc,lt_div_iff₀ hp]
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [mul_lt_mul_of_pos_right large hq,mul_lt_mul_of_pos_left raw ha,
      mul_lt_mul_of_pos_right hab hq,mul_le_mul_of_nonneg_left high (mul_pos hn ha).le]

theorem forward {a b : ℚ} (ha : 0 < a) (hab : a < b) :
    ∃ s t : ℕ, a < 2^s / 3^t ∧ 2^s / 3^t < b := by
  obtain ⟨h,l,ne,up,down⟩ := close ha hab
  let r := (2:ℚ)^h/3^l
  have rp : 0 < r := by unfold r; positivity
  rcases ne.lt_or_gt with lt|gt
  · obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℚ) < 2)
    obtain ⟨n,lo,hu⟩ := exists_nat_pow_near_of_lt_one
      (div_pos (ha.trans hab) (by positivity : (0:ℚ) < 2^i))
      ((div_le_one (by positivity)).mpr hi.le) rp lt
    refine ⟨h*(n+1)+i,l*(n+1),?_⟩
    rw [pow_add,pow_mul,pow_mul,mul_div_right_comm,← div_pow]
    refine ⟨down.trans_le ?_,(lt_div_iff₀ (by positivity)).mp lo⟩
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hu) rp.le
    change b*r ≤ r^n*r*2^i
    linarith
  · obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1/a) (by norm_num : (1:ℚ) < 3)
    have one : 1 ≤ a*3^i := by linarith [(div_lt_iff₀ ha).mp hi]
    obtain ⟨n,lo,hu⟩ := exists_nat_pow_near one gt
    refine ⟨h*(n+1),l*(n+1)+i,?_⟩
    rw [pow_add,pow_mul,pow_mul,← div_div,← div_pow]
    refine ⟨(lt_div_iff₀ (by positivity)).mpr hu, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right lo rp.le, mul_lt_mul_of_pos_right up
      (by positivity : (0:ℚ) < 3^i)]

theorem reverse {a b : ℚ} (ha : 0 < a) (hab : a < b) :
    ∃ t s : ℕ, a < 3^t / 2^s ∧ 3^t / 2^s < b := by
  have hb := ha.trans hab
  obtain ⟨s,t,lo,hi⟩ := forward (inv_pos.mpr hb) ((inv_lt_inv₀ hb ha).mpr hab)
  refine ⟨t,s,?_,?_⟩
  · rw [← inv_div, ← inv_inv a]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr hi
  · rw [← inv_div, ← inv_inv b]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr lo

end Extensions.Density
