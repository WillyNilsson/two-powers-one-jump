import Matveev.Consequences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Extensions.Peel

/-! Specialize Matveev's rational inequality to three factors. All
dependence on the variable rational x/y enters through its height. -/
namespace Extensions.Logarithms
open Real Height Finset

private theorem ratio_height (x y l : ℕ) (hy : 0 < y) (a : x ≤ 2^l) (b : y ≤ 2^l) :
    max 1 (logHeight₁ ((x : ℚ)/y)) ≤ (l : ℝ)+1 := by
  obtain ⟨c,u,v⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (x : ℤ)
    (show (y : ℤ) ≠ 0 by omega)
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (by intro h; rw [h,zero_mul] at v; omega)
  let q := (x : ℚ)/y
  have h₁ := congrArg Int.natAbs u
  have h₂ := congrArg Int.natAbs v
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.cast_natCast] at h₁ h₂
  have le : max q.num.natAbs q.den ≤ 2^l :=
    max_le ((Nat.le_mul_of_pos_left _ hc).trans (h₁.symm.le.trans a))
      ((Nat.le_mul_of_pos_left _ hc).trans (h₂.symm.le.trans b))
  apply max_le (by simp)
  rw [Rat.logHeight₁_eq_log_max]
  have pos : 0 < max q.num.natAbs q.den := q.pos.trans_le (le_max_right _ _)
  apply (Real.log_le_log (by exact_mod_cast pos) (show (↑(max q.num.natAbs q.den) : ℝ) ≤
    (2:ℝ)^l by exact_mod_cast le)).trans
  rw [Real.log_pow]
  nlinarith [Real.log_two_lt_d9]

private noncomputable def factor : ℝ :=
  Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30 ^ (3+3 : ℕ) *
    max 1 (logHeight₁ (2 : ℚ)) * max 1 (logHeight₁ (3 : ℚ))

private theorem exponent (c : ℕ) (hc : factor + 1 ≤ c) (x y l : ℕ)
    (hy : 0 < y) (a : x ≤ 2^l) (b : y ≤ 2^l) :
    Matveev.Crat ![(2 : ℚ),3,(x : ℚ)/y] + 1 ≤ ↑(c*(l+1)) := by
  have f : 0 ≤ factor := by unfold factor; positivity
  have eq : Matveev.Crat ![(2 : ℚ),3,(x : ℚ)/y] =
      factor * max 1 (logHeight₁ ((x : ℚ)/y)) := by
    simp [Matveev.Crat,factor,Fin.prod_univ_succ]
    ring
  rw [eq]
  push_cast
  have e := mul_le_mul_of_nonneg_left (ratio_height x y l hy a b) f
  nlinarith

private theorem convert_bound (c l s B : ℕ) (hB : B ≤ 2^s)
    (r : ℝ) (hr : r ≤ ↑(c*(l+1))) :
    ((2:ℝ)^(2*c*(l+1)*(s+1)))⁻¹ ≤
      (Real.exp 1 * max 1 (B:ℝ)) ^ (-r) := by
  let t := Real.exp 1 * max 1 (B:ℝ)
  have one : 1 ≤ t := one_le_mul_of_one_le_of_one_le
    (by linarith [Real.exp_one_gt_d9]) (le_max_left _ _)
  have le : t ≤ 2^(2*(s+1)) := by
    have q : max 1 (B:ℝ) ≤ 2^s := max_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hB)
    calc t ≤ 2^2 * (2:ℝ)^s := mul_le_mul
          (by linarith [Real.exp_one_lt_d9]) q (by positivity) (by norm_num)
      _ = 2^(2+s) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Real.rpow_neg (by positivity)]
  apply inv_anti₀ (by positivity)
  apply (Real.rpow_le_rpow_of_exponent_le one hr).trans
  rw [Real.rpow_natCast,show 2*c*(l+1)*(s+1) = 2*(s+1)*(c*(l+1)) by ring,pow_mul (2 : ℝ) (2*(s+1))]
  exact pow_le_pow_left₀ (by positivity) le _

theorem gap : ∃ C, Peel.RationalGap C := by
  obtain ⟨c,hc⟩ := exists_nat_gt (factor+1)
  refine ⟨2*c,?_⟩
  intro s l m n x y hm hn hx hy a b ne
  let α : Fin 3 → ℚ := ![2,3,(x:ℚ)/y]
  let β : Fin 3 → ℤ := ![(m:ℤ),-(n:ℤ),1]
  let X := x*2^m
  let Y := y*3^n
  have Yp : 0 < Y := Nat.mul_pos hy (by positivity)
  have prod : ∏ i, α i ^ β i = (X:ℚ)/Y := by
    simp [α,β,X,Y,Fin.prod_univ_succ,zpow_neg]
    ring
  have diff : ∏ i, α i ^ β i ≠ 1 := by
    rw [prod,Ne,div_eq_one_iff_eq (by positivity)]
    exact_mod_cast (show X ≠ Y from ne)
  have nz : ∀ i, α i ≠ 0 := by
    intro i
    fin_cases i <;> simp [α,hx.ne',hy.ne']
  have bound : (univ.sup fun i => (β i).natAbs) ≤ 2^s := by
    apply Finset.sup_le
    intro i _
    fin_cases i <;> simp [β,hm,hn,Nat.one_le_pow]
  have result := (convert_bound c l s _ bound _ (exponent c hc.le x y l hy a b)).trans
    (Matveev.matveev_rat' α nz β diff)
  rw [prod,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_sub_one (by positivity),
    abs_div,abs_of_pos (show (0:ℝ) < Y by positivity),← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul] at result
  have cast : (↑((X:ℤ)-Y).natAbs : ℝ) = |(X:ℝ)-Y| := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [← cast] at result
  exact_mod_cast result

end Extensions.Logarithms
