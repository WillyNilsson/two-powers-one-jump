import Extensions.FiniteCut

/-! A one-unit deletion bound for sparse sums. No sorting, cancellation
normal form or nonvanishing hypothesis on partial sums is needed. -/
namespace Extensions.Peel
open Transport

abbrev Terms := List (ℤ × ℕ)

/-- The only logarithmic input. The exponents have at most s+1 bits
and the positive multipliers at most l+1 bits. This is the rational
three-factor case of the lower bound for linear forms in logarithms,
written without real logarithms. -/
def RationalGap (C : ℕ) :=
  ∀ s l m n x y : ℕ, m ≤ 2^s → n ≤ 2^s → 0 < x → 0 < y → x ≤ 2^l → y ≤ 2^l →
    x*2^m ≠ y*3^n →
    y*3^n ≤ ((↑(x*2^m : ℕ) : ℤ) - ↑(y*3^n : ℕ)).natAbs * 2^(C*(l+1)*(s+1))

def cost (C k s : ℕ) : ℕ := ((C+8)*(s+1))^(k+1)

theorem cost_mono {s t : ℕ} (C k : ℕ) (h : s ≤ t) : cost C k s ≤ cost C k t :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _

theorem cost_pos (C k s : ℕ) : 0 < cost C k s := by
  unfold cost
  exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))

private theorem grow (C k s : ℕ) :
    let p := cost C k s
    p+2 ≤ cost C (k+1) s ∧ 2*(p+2) ≤ cost C (k+1) s ∧
    C*(p+4)*(s+1) ≤ cost C (k+1) s := by
  have large : 8 ≤ cost C k s := by
    have le : 8 ≤ (C+8)*(s+1) := by nlinarith
    exact le.trans (Nat.le_self_pow (by omega) _)
  have e : cost C (k+1) s = cost C k s * ((C+8)*(s+1)) := pow_succ _ _
  have l : 8*cost C k s ≤ cost C (k+1) s := by
    rw [e,Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  rw [e,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have ge : C ≤ cost C k s := by
    have : (C+8)*(s+1) ≤ cost C k s := Nat.le_self_pow (by omega) _
    nlinarith
  nlinarith

/-- Either the total is divisible by the selected power, or we can
remove exactly one unit of weight at a smaller exponent. -/
private theorem unit (b u r : ℕ) (a : Terms) :
    b^r ∣ (total b u a).natAbs ∨ ∃ e < r, ∃ w : Terms, weight w + 1 = weight a ∧
      (total b u a - total b u w).natAbs = b^e := by
  induction a with
  | nil => exact .inl (by simp [total])
  | cons p a ih =>
    obtain ⟨c,i⟩ := p
    have eq (z : ℤ) (w : Terms) :
        total b u ((z,i)::w) = z*(b:ℤ)^(u+i) + total b u w := by simp [total]
    by_cases small : c ≠ 0 ∧ u+i < r
    · obtain ⟨z,hz,he⟩ : ∃ z : ℤ, z.natAbs+1 = c.natAbs ∧ (c-z).natAbs = 1 := by
        by_cases pos : 0 < c
        · exact ⟨c-1,by omega,by omega⟩
        · exact ⟨c+1,by omega,by omega⟩
      refine .inr ⟨_,small.2,(z,i)::a,?_,?_⟩
      · simp only [weight,List.map_cons,List.sum_cons]; omega
      · rw [eq,eq,add_sub_add_right_eq_sub,← sub_mul,Int.natAbs_mul,he,one_mul,
          Int.natAbs_pow,Int.natAbs_natCast]
    rcases ih with h|⟨e,lt,w,hw,he⟩
    · left
      rw [← Int.natAbs_natCast (b^r),Int.natAbs_dvd_natAbs] at h ⊢
      rw [eq]
      apply dvd_add _ h
      by_cases z : c = 0
      · simp [z]
      rw [Nat.cast_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : r ≤ u+i)) _
    · refine .inr ⟨_,lt,(c,i)::w,?_,?_⟩
      · simpa [weight,add_assoc] using congrArg (c.natAbs + ·) hw
      · rw [eq,eq,add_sub_add_left_eq_sub,he]

private theorem threshold {b : ℕ} (hb : 2 ≤ b) (p V : ℕ) :
    ∃ r ≤ V.size, V ≤ b^r * 2^(p+2) ∧ ∀ e < r, b^e * 2^(p+2) < V := by
  have h : V ≤ b^V.size * 2^(p+2) :=
    ((Nat.lt_size_self V).le.trans (Nat.pow_le_pow_left hb _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have ex : ∃ r : ℕ, V ≤ b^r * 2^(p+2) := ⟨_,h⟩
  exact ⟨Nat.find ex,Nat.find_min' ex h,Nat.find_spec ex,
    fun _ e => lt_of_not_ge (Nat.find_min ex e)⟩

variable {C k s : ℕ}

private theorem short_step {A B A' B' : ℤ} {D : ℕ}
    (big : ((A+B).natAbs+1)*2^(cost C (k+1) s) < B.natAbs)
    (tiny : D*2^(cost C k s + 2) < B.natAbs)
    (change : (A-A').natAbs + (B-B').natAbs ≤ D)
    (budget : B.natAbs.size + (k+1) + 1 ≤ 2^s)
    (ih : B'.natAbs.size + k + 1 ≤ 2^s →
      B'.natAbs ≤ ((A'+B').natAbs+1)*2^(cost C k s)) : False := by
  let p := cost C k s
  have large := lt_of_le_of_lt (Nat.mul_le_mul_left ((A+B).natAbs+1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (grow C k s).1)) big
  change _ * 2^(p+2) < _ at large tiny
  rw [pow_add,← Nat.mul_assoc] at large tiny
  have one : 0 < 2^p := Nat.pow_pos (by decide)
  have bd := Nat.le_mul_of_pos_right D one
  have close : B'.natAbs ≤ 2*B.natAbs := by omega
  have size : B'.natAbs.size ≤ B.natAbs.size + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ']
    exact close.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide))
  have small := ih (by omega)
  have d : (A'+B').natAbs + 1 ≤ (A+B).natAbs + 1 + D := by omega
  have lt := small.trans (Nat.mul_le_mul_right _ d)
  rw [Nat.add_mul] at lt
  have dl : D ≤ D*2^p := bd
  unfold p at *
  omega

private theorem high {A B : ℤ} {m n : ℕ}
    (h : RationalGap C)
    (big : ((A+B).natAbs+1)*2^(cost C (k+1) s) < B.natAbs)
    (im : m ≤ 2^s) (jn : n ≤ 2^s)
    (a : 2^m ∣ A.natAbs) (b : 3^n ∣ B.natAbs)
    (ma : B.natAbs ≤ 2^m * 2^(cost C k s+2))
    (nb : B.natAbs ≤ 3^n * 2^(cost C k s+2)) : False := by
  have bl := Nat.le_mul_of_pos_right ((A+B).natAbs+1)
    (Nat.pow_pos (by decide : 0 < 2) (n := cost C (k+1) s))
  obtain ⟨x,xe⟩ := a
  obtain ⟨y,ye⟩ := b
  have xp : 0 < x := by by_contra! h; rw [show x = 0 by omega,mul_zero] at xe; omega
  have yp : 0 < y := by by_contra! h; rw [show y = 0 by omega,mul_zero] at ye; omega
  have xl : x ≤ 2^(cost C k s+3) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := m))
    rw [show cost C k s+3 = cost C k s+2+1 by omega,pow_succ,← Nat.mul_assoc]
    omega
  have yl : y ≤ 2^(cost C k s+2) :=
    Nat.le_of_mul_le_mul_left (ye ▸ nb : 3^n*y ≤ _) (Nat.pow_pos (by decide))
  by_cases eq : A.natAbs = B.natAbs
  · have dvd : 2^m ∣ 3^n*y := ⟨x,by omega⟩
    have le := Nat.le_of_dvd yp
      ((Nat.Coprime.pow m n (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left dvd)
    have cap := ma.trans (Nat.mul_le_mul_right _ (le.trans yl))
    rw [← pow_add,← two_mul] at cap
    have := cap.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (grow C k s).2.1)
    exact big.not_ge (this.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [Nat.mul_comm] at xe ye
    have gap := h s (cost C k s+3) m n x y im jn xp yp xl
      (yl.trans (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
    rw [← xe,← ye] at gap
    apply big.not_ge
    exact gap.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide)
      (grow C k s).2.2))

/-- Uniform in the offsets. Allowing +1 here also bounds exact
cancellation. At the next stage this additive error disappears. -/
theorem sparse (h : RationalGap C) (k s u v : ℕ) (a b : Terms)
    (w : weight a + weight b ≤ k)
    (sz : (total 3 v b).natAbs.size + k + 1 ≤ 2^s) :
    (total 3 v b).natAbs ≤ ((total 2 u a + total 3 v b).natAbs+1)*2^(cost C k s) := by
  induction k generalizing a b with
  | zero =>
    have zero {l : Terms} (hw : weight l = 0) : total 3 v l = 0 := by
      induction l with
      | nil => simp [total]
      | cons p t ih =>
        simp only [weight,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff,Int.natAbs_eq_zero] at hw
        have ht := ih hw.2
        simp only [total,List.map_cons,List.sum_cons,hw.1,zero_mul,zero_add]
        exact ht
    simp [zero (l := b) (by omega)]
  | succ k ih =>
    by_contra! big
    obtain ⟨m,hm,ma,am⟩ := threshold (by decide : 2 ≤ 2) (cost C k s) (total 3 v b).natAbs
    obtain ⟨n,hn,nb,bn⟩ := threshold (by decide : 2 ≤ 3) (cost C k s) (total 3 v b).natAbs
    rcases unit 2 u m a with da|⟨e,lt,z,we,eq⟩
    · rcases unit 3 v n b with db|⟨e,lt,z,we,eq⟩
      · exact high h big (by omega : m ≤ 2^s) (by omega : n ≤ 2^s) da db ma nb
      · exact short_step big (bn e lt) (by rw [eq]; simp) sz (ih a z (by omega))
    · exact short_step big (am e lt) (by rw [eq]; simp) sz (ih z b (by omega))

end Extensions.Peel
