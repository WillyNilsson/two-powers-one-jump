import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-scale argument for the actual bases 2 and 3. Measure a tail
by a lower exponent on each axis. A rational threshold with denominator
three gives a discrete margin wherever its numerator is prime to three. -/
namespace Extensions.Transport

/-- Each slot is an integer coefficient and an exponent offset. The two
lists allow repetitions. The bounds apply before any cancellation. -/
def total (b u : ℕ) (l : List (ℤ × ℕ)) : ℤ :=
  (l.map (fun p => p.1 * (b : ℤ)^(u+p.2))).sum

def weight (l : List (ℤ × ℕ)) := (l.map (fun p => p.1.natAbs)).sum

def Good (K u v d : ℕ) : Prop :=
  ∀ a b, weight a + weight b ≤ K →
    total 2 u a + total 3 v b = 0 ∨ d < 3 * (total 2 u a + total 3 v b).natAbs

/-- Relative cancellation bound, required uniformly in the tail. It
also excludes nontrivial mixed zeros. No proof of Matveev is imported. -/
def Loss (K T : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ u v, T ≤ u → T ≤ v → ∀ a b, weight a + weight b ≤ K →
    (total 3 v b).natAbs ≤ (total 2 u a + total 3 v b).natAbs *
      L (total 2 u a + total 3 v b).natAbs

theorem shift (b u h : ℕ) (l : List (ℤ × ℕ)) :
    total b (u+h) l = (↑(b^h : ℕ) : ℤ) * total b u l := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.cast_pow,show u+h+p.2 = h+(u+p.2) by omega,pow_add]
    ring

/-- The second loss is evaluated at a bound obtained from the first.
For a fixed cut d, only this nested evaluation needs to be small compared
with the reciprocal relative error in the near return. -/
def smallScale (L : ℕ → ℕ) (d X : ℕ) := d + 2*d*L (d*X)

def Accurate (L : ℕ → ℕ) (d X Y : ℕ) : Prop :=
  X ≤ 2*Y ∧ (↑Y - (X : ℤ)).natAbs ≤ X ∧
  3*(d+1) * (↑Y - (X : ℤ)).natAbs * L (smallScale L d X) < X

private theorem perturb (A B : ℤ) (X Y : ℕ) :
    let s := (A+B).natAbs
    let t := ((X : ℤ)*A + (Y : ℤ)*B).natAbs
    let e := (↑Y - (X : ℤ)).natAbs * B.natAbs
    X*s ≤ t+e ∧ t ≤ X*s+e := by
  have eq : (X : ℤ)*A + (Y : ℤ)*B = X*(A+B) + (↑Y - (X : ℤ))*B := by ring
  have one := Int.natAbs_sub_le ((X : ℤ)*A+Y*B) ((↑Y - (X : ℤ))*B)
  rw [show (X : ℤ)*A+Y*B-(↑Y - (X : ℤ))*B = X*(A+B) by ring] at one
  have two := Int.natAbs_add_le ((X : ℤ)*(A+B)) ((↑Y - (X : ℤ))*B)
  rw [← eq] at two
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at one two
  exact ⟨one,two⟩

private theorem margin {X d s t e : ℕ} (gap : 3*s ≠ d)
    (lo : X*s ≤ t+e) (hi : t ≤ X*s+e) (tiny : 3*(d+1)*e < X*s) :
    (t = 0 ∨ d*X < 3*t) ↔ (s = 0 ∨ d < 3*s) := by
  have a : 3*e < X*s := lt_of_le_of_lt (by nlinarith) tiny
  have sp : 0 < s := Nat.pos_of_mul_pos_left (by omega : 0 < X*s)
  have tp : 0 < t := by omega
  rcases lt_or_gt_of_ne gap with hl | hg
  · have b : 3*e < X := by
      by_contra! h
      have := Nat.mul_le_mul_left (d+1) h
      nlinarith [Nat.mul_le_mul_left X (show s ≤ d+1 by omega)]
    have h := Nat.mul_le_mul_left X (show 3*s+1 ≤ d by omega)
    have : 3*t ≤ d*X := by nlinarith
    omega
  · have : d*X < 3*t := by
      by_contra! h
      have hv : X * (3*s-d) ≤ 3*e := by
        rw [Nat.mul_sub]
        have hl' : X * (3*s) ≤ X*d + 3*e := by nlinarith
        omega
      have hw : s ≤ (d+1) * (3*s-d) := by
        have h₁ := Nat.mul_le_mul_left d (show 1 ≤ 3*s-d by omega)
        rw [Nat.add_mul,one_mul]
        omega
      have := Nat.mul_le_mul_left X hw
      nlinarith [Nat.mul_le_mul_left (d+1) hv]
    omega

theorem compare {X Y d : ℕ} {L : ℕ → ℕ} {A B : ℤ}
    (hx : 0 < X) (gap : 3*(A+B).natAbs ≠ d) (mono : Monotone L)
    (acc : Accurate L d X Y)
    (orig : B.natAbs ≤ (A+B).natAbs * L (A+B).natAbs)
    (copy : ((Y : ℤ)*B).natAbs ≤ ((X : ℤ)*A+Y*B).natAbs * L ((X : ℤ)*A+Y*B).natAbs) :
    ((X : ℤ)*A+Y*B = 0 ∨ d*X < 3*((X : ℤ)*A+Y*B).natAbs) ↔
      (A+B = 0 ∨ d < 3*(A+B).natAbs) := by
  let s := (A+B).natAbs
  let t := ((X : ℤ)*A+Y*B).natAbs
  let E := (↑Y - (X : ℤ)).natAbs
  obtain ⟨xy,ex,tiny⟩ := acc
  obtain ⟨lo,hi⟩ := perturb A B X Y
  change X*s ≤ t+E*B.natAbs at lo
  change t ≤ X*s+E*B.natAbs at hi
  change B.natAbs ≤ s * L s at orig
  rw [Int.natAbs_mul,Int.natAbs_natCast] at copy
  change Y * B.natAbs ≤ t * L t at copy
  rw [← Int.natAbs_eq_zero,← Int.natAbs_eq_zero (a := A+B)]
  change (t = 0 ∨ d*X < 3*t) ↔ (s = 0 ∨ d < 3*s)
  by_cases zero : s = 0
  · have hb : B.natAbs = 0 := by simpa [zero] using orig
    simp [zero,hb] at hi
    simp [zero,hi]
  have pos : 0 < s := Nat.pos_of_ne_zero zero
  have bound (h : t ≤ d*X) : s ≤ smallScale L d X := by
    have low := Nat.mul_le_mul h (mono h)
    have b : B.natAbs ≤ 2*d*L (d*X) := by
      apply Nat.le_of_mul_le_mul_left _ hx
      calc
        X * B.natAbs ≤ 2*Y * B.natAbs := Nat.mul_le_mul_right _ xy
        _ = 2*(Y * B.natAbs) := by ring
        _ ≤ 2*(d*X*L (d*X)) := Nat.mul_le_mul_left _ (copy.trans low)
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ hx
    apply lo.trans
    unfold smallScale
    rw [Nat.mul_add,Nat.mul_comm X d]
    exact Nat.add_le_add h (Nat.mul_le_mul ex b)
  by_cases hs : s ≤ smallScale L d X
  · apply margin gap lo hi
    calc
      _ ≤ 3*(d+1)*(E*(s*L (smallScale L d X))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (orig.trans (Nat.mul_le_mul_left _ (mono hs))))
      _ = 3*(d+1)*E*L (smallScale L d X)*s := by ring
      _ < X*s := Nat.mul_lt_mul_of_pos_right tiny pos
  · have h : d*X < t := lt_of_not_ge (mt bound hs)
    unfold smallScale at hs
    omega

theorem transport {K T u v d h l : ℕ} {L : ℕ → ℕ} (loss : Loss K T L)
    (mono : Monotone L) (hu : T ≤ u) (hv : T ≤ v) (hd : ¬3 ∣ d)
    (acc : Accurate L d (2^h) (3^l)) :
    Good K (u+h) (v+l) (d*2^h) ↔ Good K u v d := by
  unfold Good
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro hw
  have copy := loss (u+h) (v+l) (by omega) (by omega) a b hw
  rw [shift,shift] at copy ⊢
  exact compare (Nat.pow_pos (by decide)) (fun e => hd ⟨_,e.symm⟩) mono acc (loss u v hu hv a b hw) copy

end Extensions.Transport
