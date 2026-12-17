import Extensions.Isolation
import Extensions.Pooling

/-! Encode an arbitrary finite word in the two-predicate structure.
Letters are binary powers in [base,cap), read at ternary powers.
This is the word step of Hieronymi–Schulz, Lemma 3.4. -/
namespace Extensions.Words

open Pooling

def token (base cap y x : ℕ) :=
  power 3 y ∧ power 2 x ∧ base ≤ x ∧ x < cap ∧
  ∃ z, power 2 z ∧ cap ≤ z ∧ z+x ≤ y ∧ y < z+x+x

def mark (b c y : ℕ) := ∃ x, token b c y x

def next (b c y z : ℕ) :=
  y < z ∧ mark b c z ∧ ∀ w, y < w → w < z → ¬ mark b c w

theorem next_unique {b c y z w : ℕ} (a : next b c y z) (d : next b c y w) : z = w := by
  rcases lt_trichotomy z w with h|h|h
  · exact (d.2.2 z a.1 h a.2.1).elim
  · exact h
  · exact (a.2.2 w d.1 h d.2.1).elim

private theorem double {x y : ℕ} (hx : power 2 x) (hy : power 2 y) (lt : x < y) : x+x ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have ij : i < j := lt_of_not_ge fun e => lt.not_ge (Nat.pow_le_pow_right (by decide) e)
  simpa [pow_succ,Nat.mul_two] using Nat.pow_le_pow_right (by decide : 0 < 2) ij

theorem unique {b c y x x' : ℕ} (hc : power 2 c) (a : token b c y x) (d : token b c y x') :
    x = x' := by
  obtain ⟨_,hx,_,lt,z,hz,l,j,k⟩ := a
  obtain ⟨_,hx',_,lt',w,hw,l',j',k'⟩ := d
  have := double hx hc lt
  have := double hx' hc lt'
  have eq : z = w := by
    rcases lt_trichotomy z w with h|h|h
    · have := double hz hw h; omega
    · exact h
    · have := double hw hz h; omega
  rcases lt_trichotomy x x' with h|h|h
  · have := double hx hx' h; omega
  · exact h
  · have := double hx' hx h; omega

private def ratio (k m : ℕ) := (3:ℚ)^m / 2^k

private def spot (n r : ℕ) (x : ℚ) :=
  2^n + 2^r < x ∧ x < 2^n + 2^(r+1)

private def gap (R k i j : ℕ) :=
  i < j ∧ ∀ m, i < m → m < j → ∀ u : ℕ, ¬(2^u ≤ ratio k m ∧ ratio k m < 2^u+2^R)

private theorem chain {R M : ℕ} (small : 12*(2:ℚ)^R < 3^M)
    (N n : ℕ) (big : (2:ℚ)^R*3^M < 2^n)
    (w : ℕ → ℕ) (hw : ∀ i ≤ N, w i < R) :
    ∃ (k : ℕ) (m : ℕ → ℕ), spot n (w 0) (ratio k (m 0)) ∧
      (∀ i ≤ N, ∃ s ≥ n, spot s (w i) (ratio k (m i))) ∧
      ∀ i < N, gap R k (m i) (m (i+1)) := by
  induction N generalizing n w with
  | zero =>
    have d : (2:ℚ)^n+2^(w 0) < 2^n+2^(w 0+1) :=
      add_lt_add_right (pow_lt_pow_right₀ (by norm_num) (by omega)) _
    obtain ⟨m,k,h⟩ := Density.reverse (by positivity) d
    refine ⟨k,fun _ => m,h,?_,by simp⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨n,le_rfl,h⟩
  | succ N ih =>
    have a : (2:ℚ)^n ≤ 2^n+2^(w 0) := le_add_of_nonneg_right (by positivity)
    have b : (2:ℚ)^n+2^(w 0+1) ≤ 2^n+2^R :=
      add_le_add_right (pow_le_pow_right₀ (by norm_num) (hw 0 (by omega))) _
    have c : (2:ℚ)^n+2^(w 0)+1 ≤ 2^n+2^(w 0+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℚ)≤2) (n := w 0)]
    obtain ⟨s,t,late,pos,move⟩ := Isolation.isolate (by positivity) small big a b c
    obtain ⟨k,m,first,all,skip⟩ := ih s
      (big.trans_le (pow_le_pow_right₀ (by norm_num) late.le))
      (fun i => w (i+1)) (fun i hi => hw _ (by omega))
    have low : (2:ℚ)^s < ratio k (m 0) :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) first.1
    have high : ratio k (m 0) < 2^s+2^R :=
      first.2.trans_le (add_le_add_right (pow_le_pow_right₀ (by norm_num) (hw 1 (by omega))) _)
    have mt : t ≤ m 0 := by
      have hh := move ((ratio k (m 0))/3^t) (by rw [div_mul_cancel₀ _ (by positivity)]; exact low)
        (by rw [div_mul_cancel₀ _ (by positivity)]; exact high)
      have one : (1:ℚ) < ratio k (m 0)/3^t := by
        linarith [hh.1,one_le_pow₀ (by norm_num : (1:ℚ)≤2) (n := n),
          show (0:ℚ) < 2^(w 0) by positivity]
      have h := (one_lt_div (by positivity)).mp one
      have le : ratio k (m 0) ≤ 3^(m 0) := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      exact le_of_not_gt fun e => h.not_ge (le.trans (pow_le_pow_right₀ (by norm_num) e.le))
    let i := m 0 - t
    have step (v : ℕ) : ratio k i * 3^v = ratio k (i+v) := by
      unfold ratio
      rw [pow_add,div_mul_eq_mul_div]
    have eq : i+t=m 0 := Nat.sub_add_cancel mt
    obtain ⟨l,r,avoid⟩ := move (ratio k i) (by rwa [step,eq]) (by rwa [step,eq])
    let p : ℕ → ℕ := fun j => Nat.casesOn j i m
    refine ⟨k,p,⟨l,r⟩,?_,?_⟩
    · rintro (_|j) hj
      · exact ⟨n,le_rfl,l,r⟩
      obtain ⟨u,hu,hit⟩ := all j (by omega)
      exact ⟨u,by omega,hit⟩
    · rintro (_|j) hj
      · change gap R k i (m 0)
        refine ⟨by omega,?_⟩
        intro z hz h' u
        have h := avoid (z-i) (by omega) (by omega) u
        rwa [step,Nat.add_sub_of_le hz.le] at h
      · exact skip j (by omega)

private theorem display {k m s r R : ℕ} (hit : spot s r (ratio k m)) (sr : R ≤ s) (hr : r < R) :
    token (2^k) (2^(k+R)) (3^m) (2^(k+r)) := by
  refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_lt_pow_right (by decide) (by omega),2^(k+s),⟨_,rfl⟩,
    Nat.pow_le_pow_right (by decide) (by omega),?_,?_⟩
  · have h : (2:ℚ)^(k+s)+2^(k+r) < 3^m := by
      rw [pow_add,pow_add,← mul_add,mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp hit.1
    exact_mod_cast h.le
  · have h : (3:ℚ)^m < 2^(k+s)+2^(k+r)+2^(k+r) := by
      have q := (div_lt_iff₀ (by positivity : (0:ℚ)<2^k)).mp hit.2
      rw [pow_succ] at q
      rw [pow_add,pow_add]
      linarith
    exact_mod_cast h

private theorem quiet {k i j R : ℕ} (silence : gap R k i j)
    (last : mark (2^k) (2^(k+R)) (3^j)) :
    next (2^k) (2^(k+R)) (3^i) (3^j) := by
  refine ⟨Nat.pow_lt_pow_right (by decide) silence.1,last,?_⟩
  rintro y l h ⟨x,⟨m,rfl⟩,hx,_,lt,z,⟨s,rfl⟩,large,lo,hi⟩
  have im : i < m := lt_of_not_ge fun e => l.not_ge (Nat.pow_le_pow_right (by decide) e)
  have mj : m < j := lt_of_not_ge fun e => h.not_ge (Nat.pow_le_pow_right (by decide) e)
  have ks : k+R ≤ s := le_of_not_gt fun e => large.not_gt (Nat.pow_lt_pow_right (by decide) e)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ s by omega)
  have tw := double hx (show power 2 (2^(k+R)) from ⟨_,rfl⟩) lt
  apply silence.2 m im mj u
  unfold ratio
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),mul_comm,← pow_add,
    mul_comm (2^u+2^R : ℚ),mul_add,← pow_add,← pow_add]
  exact_mod_cast (show 2^(k+u) ≤ (3:ℕ)^m ∧ 3^m < 2^(k+u)+2^(k+R) by omega)

/-- There is a finite window of consecutive marks realizing exactly the
specified N+1 letters, no matter how many repetitions the word contains. -/
theorem realize (N : ℕ) (w : ℕ → ℕ) :
    ∃ (k R : ℕ) (y : ℕ → ℕ),
      (∀ i ≤ N, token (2^k) (2^(k+R)) (y i) (2^(k+w i))) ∧
      ∀ i < N, next (2^k) (2^(k+R)) (y i) (y (i+1)) := by
  let R := (Finset.range (N+1)).sup w + 1
  have hw (i) (hi : i ≤ N) : w i < R :=
    Nat.lt_succ_of_le (Finset.le_sup (f := w) (Finset.mem_range.mpr (by omega)))
  obtain ⟨M,small⟩ := pow_unbounded_of_one_lt (12*(2:ℚ)^R) (by norm_num : (1:ℚ)<3)
  obtain ⟨n,big⟩ := pow_unbounded_of_one_lt ((2:ℚ)^R * 3^M) (by norm_num : (1:ℚ)<2)
  have rn : R ≤ n := by
    by_contra! h
    exact big.not_ge ((pow_le_pow_right₀ (by norm_num) h.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
  obtain ⟨k,m,_,all,skip⟩ := chain small N n big w hw
  have hit (i) (hi : i ≤ N) : token (2^k) (2^(k+R)) (3^(m i)) (2^(k+w i)) := by
    obtain ⟨s,hs,e⟩ := all i hi
    exact display e (rn.trans hs) (hw _ hi)
  exact ⟨k,R,fun i => 3^(m i),hit,fun i hi => quiet (skip i hi) ⟨_,hit (i+1) hi⟩⟩

end Extensions.Words
