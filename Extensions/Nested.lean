import Extensions.BitBudget

/-! No asymptotics over the reals are needed. Constants in all
thresholds depend only on fixed natural parameters. -/
namespace Extensions.Nested

open BitBudget Approximation Transport Diagrams

def overhead (C k : ℕ) :=
  (k+1)*(C+8).size + (k+1)*(offset C k + 5) + 3

theorem expense_bits (C k x : ℕ) :
    (expense C k x).size ≤ (k+1)*x.size.size.size + overhead C k := by
  let s := 2*x.size.size + offset C k
  have b : (s+1).size ≤ x.size.size.size + (offset C k+5) := by
    have := bits_add (2*x.size.size) (offset C k+1)
    have := bits_mul 2 x.size.size
    have := bits_self (offset C k+1)
    have : Nat.size 2 = 2 := by decide
    unfold s
    rw [add_assoc]
    omega
  have bound := Nat.mul_le_mul_left (k+1) b
  rw [Nat.mul_add] at bound
  have v := bits_add (Peel.cost C k s) 1
  have := cost_bits C k s
  change (Peel.cost C k s+1).size ≤ _
  have : Nat.size 1 = 1 := by decide
  unfold overhead
  omega

private theorem linear (a n d h : ℕ) (b : h ≤ a*n+1) :
    (d*2^h).size.size.size ≤ n.size.size + (d+a+8) := by
  have x := bits_mul d (2^h)
  rw [Nat.size_pow] at x
  have le : (d*2^h).size ≤ a*n+(d+2) := by have := bits_self d; omega
  have y := (Nat.size_le_size le).trans (bits_add _ _)
  have := bits_mul a n
  have := bits_self a
  have := bits_self (d+2)
  have t : (d*2^h).size.size ≤ n.size + (a+d+3) := by omega
  have := (Nat.size_le_size t).trans (bits_add _ _)
  have := bits_self (a+d+3)
  omega

private theorem inner (C k a d : ℕ) :
    ∃ B, ∀ n h : ℕ, h ≤ a*n+1 →
    (smallScale (factor C k) d (2^h)).size.size.size ≤ n.size.size.size + B := by
  let U := (k+1)*(d+a+8) + overhead C k + (3*d+2) + 1
  refine ⟨(k+1).size + U.size+1,fun n h hn => ?_⟩
  let x := d*2^h
  let z := smallScale (factor C k) d (2^h)
  have f : z.size ≤ expense C k x + (3*d+2) := by
    have b := bits_add d (2*d*2^(expense C k x))
    have l := bits_mul (2*d) (2^(expense C k x))
    rw [Nat.size_pow] at l
    have := bits_self d
    have := bits_self (2*d)
    change (d+2*d*2^expense C k x).size ≤ _
    omega
  have t : z.size.size ≤ (k+1)*n.size.size + U := by
    have g := (Nat.size_le_size f).trans (bits_add _ _)
    have := bits_self (3*d+2)
    have p := expense_bits C k x
    have q := Nat.mul_le_mul_left (k+1) (linear a n d h hn)
    rw [Nat.mul_add] at q
    change (k+1)*x.size.size.size ≤ _ at q
    unfold U
    omega
  have w := (Nat.size_le_size t).trans (bits_add _ _)
  have := bits_mul (k+1) n.size.size
  change z.size.size.size ≤ _
  omega

/-- Linear functions of the fourth bit length are eventually
dominated by the third bit length. -/
private theorem ultimate (k B : ℕ) : ∃ t : ℕ, ∀ n ≥ t,
    (k+1)*n.size.size.size + B + 1 < n.size.size := by
  let t := 2*(k+1)*(2*(k+1)).size + 2*(B+1)
  refine ⟨2^(2^t),fun n h => ?_⟩
  have l : t < n.size.size :=
    Nat.lt_size.mpr (Nat.lt_size.mpr h).le
  have le := absorb (show 0 < 2*(k+1) by omega) n.size.size
  rw [Nat.mul_assoc 2 (k+1) n.size.size.size] at le
  unfold t at l
  omega

theorem slow (C k : ℕ) : Slow (factor C k) := by
  intro a d
  let D := 2*(3*(d+1))
  obtain ⟨B,hB⟩ := inner C k a d
  obtain ⟨t,ht⟩ := ultimate k ((k+1)*B + overhead C k + D.size.size + 1)
  refine ⟨t,fun n hn h hh => ?_⟩
  let z := smallScale (factor C k) d (2^h)
  have enough : (D.size + expense C k z).size + 1 < n.size.size := by
    have s := Nat.mul_le_mul_left (k+1) (hB n h hh)
    rw [Nat.mul_add] at s
    change (k+1)*z.size.size.size ≤ _ at s
    have := expense_bits C k z
    have := bits_add D.size (expense C k z)
    have := ht n hn
    omega
  have lt := Nat.lt_size.mp enough
  rw [pow_succ] at lt
  have tiny : D.size + expense C k z < n.size := by
    have := Nat.lt_size_self (D.size + expense C k z)
    omega
  rw [← Nat.mul_assoc]
  refine le_trans ?_ (Nat.lt_size.mp tiny)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_size_self D).le

def estimate {C : ℕ} (h : Peel.RationalGap C) (k : ℕ) : Estimate k (tail C k) where
  L := factor C k
  mono := factor_mono C k
  loss := loss h
  slow := slow C k

end Extensions.Nested
