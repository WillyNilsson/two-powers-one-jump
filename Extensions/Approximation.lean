import Extensions.Transport
import FixedQuery.Table

/-! Simultaneous near returns with prescribed residue period. All
comparisons are integer comparisons, including the pigeonhole bins. -/
namespace Extensions.Approximation

open Transport

def error (h l : ℕ) := ((3^l : ℕ) - ((2^h : ℕ) : ℤ)).natAbs

private theorem close {a b X Y N : ℕ} (hb : b ≤ 2*a) (hb' : 0 < b) (hx : 0 < X)
    (same : N*a/b = N*(a*Y)/(b*X)) :
    N * ((Y : ℤ)-X).natAbs < 2*X := by
  let k := N*a/b
  have one : k*b ≤ N*a := Nat.div_mul_le_self _ _
  have two : N*a < b*(k+1) := Nat.lt_mul_div_succ _ hb'
  have three : k*(b*X) ≤ N*(a*Y) := by
    unfold k
    rw [same]
    exact Nat.div_mul_le_self _ _
  have four : N*(a*Y) < b*X*(k+1) := by
    unfold k
    rw [same]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos hb' hx)
  have right : N*a*Y < N*a*X+b*X := by nlinarith [Nat.mul_le_mul_right X one]
  have left : N*a*X < N*a*Y+b*X := by nlinarith [Nat.mul_lt_mul_of_pos_right two hx]
  apply Nat.lt_of_mul_lt_mul_left (a := a)
  rcases le_total X Y with h | h
  · have eq : ((Y : ℤ)-X).natAbs + X = Y := by omega
    rw [← eq] at right
    nlinarith [Nat.mul_le_mul_right X hb]
  · have eq : ((Y : ℤ)-X).natAbs + Y = X := by omega
    have e := congrArg (fun z => N*a*z) eq
    nlinarith [Nat.mul_le_mul_right X hb]

/-- Two powers with matching residue classes and a relative error below
2/N. The exponent bound is linear in N at fixed P. -/
theorem approximate (P N : ℕ) (hp : 0 < P) (hn : 0 < N) :
    ∃ h l, P ∣ h ∧ P ∣ l ∧ 0 < l ∧ h ≤ 2*P*P*N+1 ∧ N*error h l < 2*2^h := by
  let y (i : ℕ) := 3^(P*i)
  let s (i : ℕ) := (y i).size
  let tag (i : Fin (P*N+1)) : Fin P × Fin N :=
    (⟨s i % P,Nat.mod_lt _ hp⟩,
      ⟨N*y i/2^s i,(Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) hn)⟩)
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by simp)
  obtain ⟨i,j,hij,eq⟩ : ∃ i j, i < j ∧ tag i = tag j := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i,j,lt,e⟩
    · exact ⟨j,i,gt,e.symm⟩
  have hl := Nat.mul_lt_mul_of_pos_left (show i.val < j.val from hij) hp
  have hs : s i ≤ s j := Nat.size_le_size (Nat.pow_le_pow_right (by decide) hl.le)
  let h := s j - s i
  let l := P*j.val - P*i.val
  have hdiv : P ∣ h := by
    have hm : s i % P = s j % P := congrArg Fin.val (congrArg Prod.fst eq)
    refine ⟨s j / P - s i / P,?_⟩
    rw [Nat.mul_sub]
    have := Nat.mod_add_div (s i) P
    have := Nat.mod_add_div (s j) P
    unfold h
    omega
  refine ⟨h,l,hdiv,Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _),
    Nat.sub_pos_of_lt hl,?_,?_⟩
  · have small : s j ≤ 2*(P*j.val)+1 := by
      apply Nat.size_le.mpr
      rw [pow_succ,pow_mul]
      have h₀ := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (P*j.val)
      have := Nat.pow_pos (n := P*j.val) (by decide : 0 < 3)
      unfold y
      omega
    have jn : j.val ≤ P*N := Nat.le_of_lt_succ j.isLt
    have bound := Nat.mul_le_mul_left P jn
    unfold h
    rw [show 2*P*P*N = 2*(P*(P*N)) by ring]
    omega
  · have matchBin : N*y i/2^s i = N*y j/2^s j := congrArg Fin.val (congrArg Prod.snd eq)
    have ey : y i * 3^l = y j := by
      unfold y l
      rw [← pow_add,Nat.add_sub_of_le hl.le]
    have ex : 2^s i * 2^h = 2^s j := by
      unfold h
      rw [← pow_add,Nat.add_sub_of_le hs]
    have sy : 2^s i ≤ 2*y i := by
      have py : 0 < y i := Nat.pow_pos (by decide)
      have pos := Nat.size_pos.mpr py
      have le : 2^((y i).size-1) ≤ y i := le_of_not_gt fun ht => by
        have := Nat.size_le.mpr ht
        omega
      unfold s
      rw [← Nat.sub_add_cancel pos,pow_succ]
      exact (Nat.mul_le_mul_right 2 le).trans_eq (Nat.mul_comm _ _)
    exact close (a := y i) (b := 2^s i) (X := 2^h) (Y := 3^l) (N := N)
      sy (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (by rw [ey,ex]; exact matchBin)

theorem nonzero (h l : ℕ) (hl : 0 < l) : 0 < error h l := by
  apply Int.natAbs_pos.mpr
  intro zero
  have eq : 3^l = (2^h : ℕ) := by exact_mod_cast sub_eq_zero.mp zero
  have cp := Nat.Coprime.pow l h (by decide : Nat.Coprime 3 2)
  have := cp.eq_one_of_dvd (dvd_of_eq eq)
  have := Nat.pow_lt_pow_right (by decide : 1 < 3) hl
  omega

/-- Only nested loss matters. Its growth must be sublinear in the
exponent along every fixed linear budget. -/
def Slow (L : ℕ → ℕ) : Prop :=
  ∀ C d, ∃ n, ∀ N ≥ n, ∀ h ≤ C*N+1,
    2*(3*(d+1)*L (smallScale L d (2^h))) ≤ N

theorem simultaneousBound {L : ℕ → ℕ} (slow : Slow L) (P d : ℕ) (hp : 0 < P) :
    ∃ n : ℕ, ∀ H : ℕ, ∃ h l, h ≤ 2*P*P*(n+4+2*2^H)+1 ∧ H < h ∧ 0 < l ∧ P ∣ h ∧ P ∣ l ∧ Accurate L d (2^h) (3^l) := by
  obtain ⟨n,hn⟩ := slow (2*P*P) d
  refine ⟨n,fun H => ?_⟩
  let N := n + 4 + 2*2^H
  obtain ⟨h,l,hp',lp,hl,bound,near⟩ := approximate P N hp (by unfold N; omega)
  have en := Nat.le_mul_of_pos_right N (nonzero h l hl)
  have hlarge : H < h := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0 < 2) no
    unfold N at en near
    omega
  have small := Nat.mul_le_mul_right (error h l) (show 4 ≤ N by unfold N; omega)
  refine ⟨h,l,bound,hlarge,hl,hp',lp,?_,?_,?_⟩
  · unfold error at near small
    omega
  · unfold error at near small
    omega
  · have b := (Nat.mul_le_mul_right (error h l) (hn N (by unfold N; omega) h bound)).trans_lt near
    rw [show 2 * (3*(d+1)*L (smallScale L d (2^h))) * error h l =
      2 * (3*(d+1)*error h l*L (smallScale L d (2^h))) by ring] at b
    exact Nat.lt_of_mul_lt_mul_left b

theorem simultaneous {L : ℕ → ℕ} (slow : Slow L) (P d H : ℕ) (hp : 0 < P) :
    ∃ h l, H < h ∧ 0 < l ∧ P ∣ h ∧ P ∣ l ∧ Accurate L d (2^h) (3^l) := by
  obtain ⟨_,u⟩ := simultaneousBound slow P d hp
  obtain ⟨h,l,_,r⟩ := u H
  exact ⟨h,l,r⟩

end Extensions.Approximation
