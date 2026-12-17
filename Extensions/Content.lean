import FixedQuery.Second
import Extensions.Clipping

/-! A finite criterion for unbounded common tail divisors. Minimality is
over Q, expressed by clearing denominators in a putative dependence. -/
namespace Extensions.Content

open FixedQuery Recurrences

/-- Finite integer combinations of shifts from I. -/
inductive Span (u : ℕ → ℤ) (I : ℕ → Prop) : (ℕ → ℤ) → Prop
  | nil : Span u I (fun _ => 0)
  | shift {k : ℕ} (h : I k) : Span u I (fun n => u (n+k))
  | sub {v w} (a : Span u I v) (b : Span u I w) : Span u I (fun n => v n - w n)
  | scale {v} (a : ℤ) (b : Span u I v) : Span u I (fun n => a * v n)

variable {r : ℕ} {u : ℕ → ℤ} {c : Fin r → ℤ}

def Minimal (r : ℕ) (u : ℕ → ℤ) :=
  ∀ j < r, ∀ a : ℤ, a ≠ 0 → ¬ Span u (· < j) (fun n => a * u (n+j))

private theorem widen {j : ℕ} {w : ℕ → ℤ} (h : Span u (· < j) w) :
    Span u (· < j+1) w := by
  induction h with
  | nil => exact .nil
  | shift h => exact .shift (Nat.lt_succ_of_lt h)
  | sub _ _ ih jh => exact .sub ih jh
  | scale a _ ih => exact .scale a ih

/-- Eliminate early coordinates of an arbitrary shift. As the shift n
varies, each output coordinate i differs from a nonzero multiple of
u(n+i) by a fixed combination of the first j shifts. -/
private theorem eliminate (min : Minimal r u) (j : ℕ) (hj : j ≤ r) :
    ∃ (a : ℤ) (R : ℕ → ℕ → ℤ), a ≠ 0 ∧
      (∀ n, Span u (fun _ => True) (R n)) ∧
      (∀ n i, i < j → R n i = 0) ∧
      ∀ i, Span u (· < j) (fun n => a * u (n+i) - R n i) := by
  induction j with
  | zero =>
    refine ⟨1,fun n i => u (i+n),by decide,fun n => .shift (k := n) trivial,
      fun _ _ h => (Nat.not_lt_zero _ h).elim,fun i => ?_⟩
    simpa [add_comm i] using (Span.nil (u := u) (I := (· < 0)))
  | succ j ih =>
    obtain ⟨a,R,ha,span,vanish,prior⟩ := ih (by omega)
    obtain ⟨k,hk⟩ : ∃ k, R k j ≠ 0 := by
      by_contra! h
      exact min j hj a ha (by simpa [h] using prior j)
    let b := R k j
    let V (n i : ℕ) := b*R n i - R n j*R k i
    refine ⟨b*a,V,mul_ne_zero hk ha,fun n => ?_,fun n i hi => ?_,fun i => ?_⟩
    · have h := Span.sub (Span.scale b (span n)) (Span.scale (R n j) (span k))
      exact h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · simp [V,vanish n i h,vanish k i h]
      · simp [V,b,mul_comm]
    · have col : Span u (· < j+1) (fun n => R n j) := by
        have h := Span.sub (Span.scale a (Span.shift (u := u) (I := (· < j+1))
          (k := j) (Nat.lt_succ_self _))) (widen (prior j))
        simpa using h
      have h := Span.sub (Span.scale b (widen (prior i))) (Span.scale (-R k i) col)
      convert h using 1
      funext n
      unfold V
      ring

theorem impulse (min : Minimal r u) (hr : 0 < r) :
    ∃ w, Span u (fun _ => True) w ∧ (∀ i, i+1 < r → w i = 0) ∧ w (r-1) ≠ 0 := by
  obtain ⟨a,R,ha,s,z,p⟩ := eliminate min (r-1) (by omega)
  by_contra! h
  have vanish (n) := h (R n) (s n) (fun i hi => z n i (by omega))
  exact min (r-1) (by omega) a ha (by simpa [vanish] using p (r-1))

theorem inherit_eq {w : ℕ → ℤ} (eq : Equation c u) (s : Span u (fun _ => True) w) :
    Equation c w := by
  induction s with
  | nil => intro n; simp
  | @shift k _ =>
    intro n
    simpa only [Nat.add_right_comm n r k,Nat.add_right_comm n _ k] using eq (n+k)
  | sub _ _ ih jh =>
    intro n
    simp only [ih n,jh n,mul_sub,Finset.sum_sub_distrib]
  | scale a _ ih =>
    intro n
    simp only [ih n,Finset.mul_sum,mul_left_comm a]

private theorem inherit_dvd {w : ℕ → ℤ} (s : Span u (fun _ => True) w) {d : ℤ} {k : ℕ}
    (tail : ∀ i ≥ k, d ∣ u i) : ∀ i ≥ k, d ∣ w i := by
  induction s with
  | nil => exact fun _ _ => dvd_zero _
  | shift _ => exact fun _ hi => tail _ (hi.trans (Nat.le_add_right _ _))
  | sub _ _ ih jh => exact fun i hi => dvd_sub (ih i hi) (jh i hi)
  | scale a _ ih => exact fun i hi => dvd_mul_of_dvd_right (ih i hi) a

private theorem cancel {d : ℕ} {m : ℤ} (hd : 0 < d) (hm : ¬ (d : ℤ) ∣ m)
    (all : ∀ i, (d : ℤ) ∣ m*c i) : ∃ b : ℕ, 2 ≤ b ∧ ∀ i, (b : ℤ) ∣ c i := by
  let g := d.gcd m.natAbs
  have dg : g ∣ d := Nat.gcd_dvd_left _ _
  have mg : g ∣ m.natAbs := Nat.gcd_dvd_right _ _
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  refine ⟨d/g,?_,fun i => ?_⟩
  · have h := Nat.div_mul_cancel dg
    have ne : d/g ≠ 1 := by
      intro one
      rw [one,one_mul] at h
      apply hm
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,← h]
      exact mg
    have nz : d/g ≠ 0 := fun e => by rw [e,zero_mul] at h; omega
    have := Nat.zero_le (d/g)
    omega
  · have h := Int.natAbs_dvd_natAbs.mpr (all i)
    rw [Int.natAbs_natCast,Int.natAbs_mul] at h
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    apply (Nat.coprime_div_gcd_div_gcd (m := d) (n := m.natAbs) pos).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left pos
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' dg,Nat.mul_div_cancel' mg]
    exact h

/-- A nonzero scalar multiple modulo d with the earliest possible zero
tail forces every coefficient to kill its last surviving value. -/
private theorem last_value {w : ℕ → ℤ} (eq : Equation c w) (hr : 0 < r)
    (initial : ∀ i, i+1 < r → w i = 0) {d : ℤ} (nonzero : ¬ d ∣ w (r-1))
    (endTime : ℕ) (tail : ∀ n ≥ endTime, d ∣ w n) :
    ∃ m : ℤ, ¬ d ∣ m ∧ ∀ i, d ∣ m*c i := by
  classical
  let Dies (k : ℕ) := ∃ a : ℤ, (∃ i, ¬ d ∣ a*w i) ∧ ∀ j ≥ k, d ∣ a*w j
  have ex : ∃ k, Dies k := ⟨endTime,1,⟨r-1,by simpa using nonzero⟩,
    fun j hj => by simpa using tail j hj⟩
  let k := Nat.find ex
  obtain ⟨a,⟨i,hi⟩,dead⟩ := Nat.find_spec ex
  change ∀ j ≥ k, d ∣ a*w j at dead
  have hk : r ≤ k := by
    by_contra! h
    apply hi
    by_cases ge : k ≤ i
    · exact dead i ge
    · simp [initial i (by omega)]
  have kill (b : ℤ) (late : ∀ n ≥ k-1, d ∣ b*w n) (j : ℕ) : d ∣ b*w j := by
    by_contra hn
    exact Nat.find_min ex (show k-1 < k by omega) ⟨b,⟨j,hn⟩,late⟩
  have survives : ¬ d ∣ a*w (k-1) := by
    intro hz
    refine hi (kill a (fun n hn => ?_) i)
    rcases eq_or_lt_of_le hn with e|e
    · rwa [← e]
    · exact dead n (by omega)
  have annihilates (j : Fin r) : ∀ n, d ∣ (a*c j)*w n := by
    induction j using WellFounded.induction (measure (fun t : Fin r => t.val)).wf with
    | h j ih =>
      apply kill
      intro n hn
      rcases eq_or_lt_of_le hn with e|e
      · let t := k-1-j.val
        have ht : t+j.val = n := by unfold t; omega
        have hsum : d ∣ ∑ p : Fin r, (a*c p)*w (t+p.val) := by
          simp only [mul_assoc,← Finset.mul_sum,← eq t]
          apply dead
          unfold t
          omega
        have hrest : d ∣ ∑ p ∈ Finset.univ.erase j, (a*c p)*w (t+p.val) := by
          apply Finset.dvd_sum
          intro p hp
          have ne := Finset.ne_of_mem_erase hp
          rcases lt_or_gt_of_ne ne with less | more
          · exact ih p less _
          rw [mul_comm a,mul_assoc]
          apply dvd_mul_of_dvd_right
          apply dead
          have : j.val < p.val := more
          omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
        have := dvd_sub hsum hrest
        simpa [ht] using this
      · rw [mul_comm a,mul_assoc]
        exact dvd_mul_of_dvd_right (dead n (by omega)) _
  refine ⟨_,survives,fun j => ?_⟩
  rw [mul_right_comm]
  exact annihilates j _

/-- This characterizes the common-divisor method, not the degree of every
sequence outside the method. The recurrence must be minimal. -/
theorem criterion (hr : 0 < r) (eq : Equation c u) (min : Minimal r u) :
    Recurrences.Content r u ↔ ∃ b : ℕ, 2 ≤ b ∧ ∀ i, (b : ℤ) ∣ c i := by
  constructor
  · intro big
    obtain ⟨w,span,initial,hz⟩ := impulse min hr
    obtain ⟨d,hd,k,hk⟩ := big (w (r-1)).natAbs
    have ne : ¬(d : ℤ) ∣ w (r-1) := by
      intro h
      have hh := Int.natAbs_dvd_natAbs.mpr h
      rw [Int.natAbs_natCast] at hh
      exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) hd) hh
    obtain ⟨m,hm,all⟩ := last_value (inherit_eq eq span) hr initial ne k
      (inherit_dvd span (propagate eq hk))
    exact cancel (by omega : 0 < d) hm all
  · rintro ⟨_,hb,hc⟩
    exact common_factor eq hb hc

open scoped Classical

/-- Sufficient test directly in terms of any presentation. No minimality
or positivity of the observations is needed in this direction. -/
theorem two_jump_upper (eq : Equation c u) {b : ℕ} (hb : 2 ≤ b) (hc : ∀ i, (b : ℤ) ∣ c i) :
    (∀ z, ∃ d, Compiler.Decides d (Substitution.holds (Clipping.observed u) z)) ∧
    ∀ O : Set (ℕ →. ℕ),
      (∀ g : ℕ →. ℕ, Nat.RecursiveIn {Jump.haltOracle} g →
        Nat.RecursiveIn O (fun x => Part.some (if (g x).Dom then 0 else 1))) →
      Jump.Compiles O (Substitution.holds (Clipping.observed u)) ∧
      Nat.RecursiveIn O (Substitution.truth (Clipping.observed u)) := by
  obtain ⟨fixed,bound⟩ := Clipping.upper eq (common_factor eq hb hc)
  exact ⟨fixed,fun O h => bound O (Jump.second_jump.mpr h)⟩

end Extensions.Content
