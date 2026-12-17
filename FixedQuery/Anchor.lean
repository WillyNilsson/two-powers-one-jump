import FixedQuery.Square
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Decoding the digit positions in the single-witness construction

The variables for powers are their indices. A reading at index `m` gives
`m * B ^ m` and `B ^ m`. All order, sum and boundary tests below are on
those two values. In particular the strict remainder inequalities are
written with nonnegative terms on both sides, before taking any difference.
-/

namespace FixedQuery.Anchor

variable {B n h K N D m : ℕ}

/-- A block of unit digits, indexed from the least significant digit. -/
def mass (B : ℕ) (x : Fin n → ℕ) : ℕ := ∑ i, B ^ x i

def shift (k : ℕ) (x : Fin n → ℕ) : Fin n → ℕ := fun i => k + x i

theorem shift_mono {x : Fin n → ℕ} (hx : StrictMono x) (k : ℕ) :
    StrictMono (shift k x) := fun _ _ hlt => Nat.add_lt_add_left (hx hlt) k

theorem mass_shift (B k : ℕ) (x : Fin n → ℕ) :
    mass B (shift k x) = B ^ k * mass B x := by
  simp only [mass, shift, Nat.pow_add, Finset.mul_sum]

theorem powers_mono_iff (hB : 1 < B) (x : Fin n → ℕ) :
    StrictMono (fun i => B ^ x i) ↔ StrictMono x :=
  ⟨fun h₁ _ _ e => (Nat.pow_lt_pow_iff_right hB).mp (h₁ e),
   fun h₁ _ _ e => (Nat.pow_lt_pow_iff_right hB).mpr (h₁ e)⟩

private theorem mass_split (B : ℕ) (x : Fin (n+1) → ℕ) (r : ℕ) :
    mass B x + r = B ^ x (Fin.last n) + (mass B (fun i : Fin n => x i.castSucc) + r) := by
  unfold mass
  rw [Fin.sum_univ_castSucc, Nat.add_comm _ (B ^ x (Fin.last n)), Nat.add_assoc]

private theorem initial_mono {x : Fin (n+1) → ℕ} (hx : StrictMono x) :
    StrictMono (fun i : Fin n => x i.castSucc) := fun _ _ hij => hx hij

/-- All smaller digits and the remainder fit strictly below the top unit. -/
private theorem leading_bound (hB : 1 < B) {x : Fin (n+1) → ℕ} {r : ℕ}
    (hx : StrictMono x) (hr : r < B ^ x 0) :
    B ^ x (Fin.last n) ≤ mass B x + r ∧ mass B x + r < B ^ (x (Fin.last n) + 1) := by
  induction n with
  | zero =>
    have e : Fin.last 0 = 0 := rfl
    rw [mass_split, e, Nat.pow_succ]
    simp only [mass, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add]
    have := Nat.mul_le_mul_left (B ^ x 0) hB
    omega
  | succ n ih =>
    let y := fun i : Fin (n+1) => x i.castSucc
    have hu := (ih (x := y) (initial_mono hx) hr).2
    have hd : y (Fin.last n) + 1 ≤ x (Fin.last (n+1)) :=
      hx (Fin.castSucc_lt_last (Fin.last n))
    have ht := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega : 0 < B) hd)
    rw [mass_split, Nat.pow_succ]
    have := Nat.mul_le_mul_left (B ^ x (Fin.last (n+1))) hB
    change B ^ x (Fin.last (n+1)) ≤ B ^ x (Fin.last (n+1)) + (mass B y + r) ∧
      B ^ x (Fin.last (n+1)) + (mass B y + r) < _
    omega

private theorem same_top (hB : 1 < B) {x y : Fin (n+1) → ℕ} {r s : ℕ}
    (hx : StrictMono x) (hy : StrictMono y)
    (hr : r < B ^ x 0) (hs : s < B ^ y 0)
    (he : mass B x + r = mass B y + s) : x (Fin.last n) = y (Fin.last n) := by
  obtain ⟨xl, xu⟩ := leading_bound hB hx hr
  obtain ⟨yl, yu⟩ := leading_bound hB hy hs
  rw [he] at xl xu
  have := (Nat.pow_lt_pow_iff_right hB).mp (lt_of_le_of_lt xl yu)
  have := (Nat.pow_lt_pow_iff_right hB).mp (lt_of_le_of_lt yl xu)
  omega

/-- Uniqueness for a fixed number of leading unit digits, even when the
two candidate remainders are bounded by different lowest digits. -/
theorem leading_unique (hB : 1 < B) {x y : Fin (n+1) → ℕ} {r s : ℕ}
    (hx : StrictMono x) (hy : StrictMono y)
    (hr : r < B ^ x 0) (hs : s < B ^ y 0)
    (he : mass B x + r = mass B y + s) : x = y ∧ r = s := by
  induction n with
  | zero =>
    have t : x = y :=
      funext fun i => Fin.lastCases (same_top hB hx hy hr hs he) (fun j => Fin.elim0 j) i
    exact ⟨t, Nat.add_left_cancel (t ▸ he : mass B y + r = mass B y + s)⟩
  | succ n ih =>
    have t := same_top hB hx hy hr hs he
    rw [mass_split, mass_split B y, t] at he
    obtain ⟨hp, heq⟩ := ih (initial_mono hx) (initial_mono hy) hr hs (Nat.add_left_cancel he)
    exact ⟨funext (fun i => Fin.lastCases t (fun j => congrFun hp j) i), heq⟩

/-- The order, sum and final gap tests at the anchor. -/
structure AnchorRows (B K N : ℕ) (x : Fin (h+2) → ℕ) : Prop where
  ordered : StrictMono (fun i => B ^ x i)
  total : mass B x = N * B ^ N
  gap : B ^ x (Fin.last (h+1)) = B ^ K * B ^ x (Fin.last h).castSucc

/-- The offsets recovered by stripping the common exponent. -/
structure Layout (K : ℕ) (c : Fin (h+2) → ℕ) : Prop where
  ordered : StrictMono c
  start : c 0 = 0
  gap : c (Fin.last (h+1)) = c (Fin.last h).castSucc + K

structure Decoded (B K N D : ℕ) (x c : Fin (h+2) → ℕ) : Prop extends Layout K c where
  index : N = mass B (shift D c)
  digits : x = shift (N+D) c

variable {x c : Fin (h+2) → ℕ}

/-- A strictly increasing unit block divisible by `B ^ N` cannot start below `N`. -/
theorem first_ge (hB : 1 < B) {y : Fin (n+1) → ℕ} (hy : StrictMono y)
    (hd : B ^ N ∣ mass B y) : N ≤ y 0 := by
  by_contra! hlt
  have hd' := dvd_trans (Nat.pow_dvd_pow B (show y 0 + 1 ≤ N from hlt)) hd
  unfold mass at hd'
  rw [Fin.sum_univ_succ] at hd'
  have tail : B ^ (y 0 + 1) ∣ ∑ i : Fin n, B ^ y i.succ :=
    Finset.dvd_sum fun i _ => Nat.pow_dvd_pow B (hy (Fin.succ_pos i))
  have hdiv := (Nat.dvd_add_iff_left tail).mpr hd'
  have hle := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < B)) hdiv
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hB (Nat.lt_succ_self _))) hle

theorem mass_digits (B N D : ℕ) (c : Fin n → ℕ) :
    mass B (shift (N+D) c) = mass B (shift D c) * B ^ N := by
  rw [mass_shift, mass_shift, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm]

theorem decode (hB : 1 < B) (a : AnchorRows B K N x) : ∃ D c, Decoded B K N D x c := by
  have hx := (powers_mono_iff hB x).mp a.ordered
  have h0 : N ≤ x 0 := first_ge hB hx (by rw [a.total]; exact Nat.dvd_mul_left _ _)
  let c := fun i => x i - x 0
  let D := x 0 - N
  have hle (i) := hx.monotone (Fin.zero_le i)
  have he : x = shift (N+D) c := by
    funext i
    dsimp [shift, D, c]
    have := hle i
    omega
  refine ⟨D, c, ⟨⟨?_, Nat.sub_self _, ?_⟩, ?_, he⟩⟩
  · intro i j hij
    dsimp [c]
    have := hle i
    have := hx hij
    omega
  · have hg := a.gap
    rw [← Nat.pow_add, Nat.pow_right_inj hB] at hg
    dsimp [c]
    have := hle (Fin.last h).castSucc
    omega
  · apply Nat.mul_right_cancel (Nat.pow_pos (by omega : 0 < B) (n := N))
    rw [← a.total, he, mass_digits]

theorem Decoded.anchor (hB : 1 < B) (a : Decoded B K N D x c) : AnchorRows B K N x := by
  rw [a.digits]
  constructor
  · exact (powers_mono_iff hB _).mpr (shift_mono a.ordered _)
  · rw [mass_digits, ← a.index]
  · rw [← Nat.pow_add, Nat.pow_right_inj hB]
    dsimp only [shift]
    rw [a.gap]
    omega

theorem Decoded.unique (a : Decoded B K N D x c) {D' : ℕ} {c' : Fin (h+2) → ℕ}
    (b : Decoded B K N D' x c') : D = D' ∧ c = c' := by
  have he (i) := congrFun (a.digits.symm.trans b.digits) i
  have h0 := he 0
  simp only [shift, a.start, b.start, Nat.add_zero] at h0
  exact ⟨Nat.add_left_cancel h0, funext fun i => Nat.add_left_cancel
    (by simpa only [shift, h0] using he i : N + D' + c i = N + D' + c' i)⟩

theorem AnchorRows.unique (hB : 1 < B) (a : AnchorRows B K N x)
    {x' : Fin (h+2) → ℕ} (b : AnchorRows B K N x') : x = x' :=
  (leading_unique hB ((powers_mono_iff hB x).mp a.ordered)
    ((powers_mono_iff hB x').mp b.ordered) (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    (by rw [a.total, b.total])).1

/-- The window uses the smallest anchor power, independently of any
working powers yet to be found. -/
def Window (B N : ℕ) (x : Fin (h+2) → ℕ) (m : ℕ) : Prop :=
  B ^ N < B * B ^ m ∧ B ^ m < B * B ^ x 0

theorem Decoded.window_iff (hB : 1 < B) (a : Decoded B K N D x c) :
    Window B N x m ↔ N ≤ m ∧ m ≤ N + D := by
  unfold Window
  rw [a.digits]
  dsimp only [shift]
  rw [a.start, Nat.add_zero, ← Nat.pow_succ', ← Nat.pow_succ',
    Nat.pow_lt_pow_iff_right hB, Nat.pow_lt_pow_iff_right hB]
  omega

/-- Linear tests on a candidate leading block at a working position. -/
structure Reading (B m : ℕ) (y : Fin (n+1) → ℕ) : Prop where
  ordered : StrictMono (fun i => B ^ y i)
  above : B ^ m < B ^ y 0
  lower : mass B y < m * B ^ m + B ^ m
  upper : m * B ^ m < mass B y + B ^ y 0

def remainder (B m : ℕ) (y : Fin n → ℕ) : ℕ := m * B ^ m - mass B y

/-- The open lower bound rules out every negative multiple of the
working power. No sign hypothesis on the remainder is needed. -/
theorem Reading.split (hB : 1 < B) {y : Fin (n+1) → ℕ} (a : Reading B m y) :
    mass B y + remainder B m y = m * B ^ m ∧ remainder B m y < B ^ y 0 := by
  have hy := (powers_mono_iff hB y).mp a.ordered
  have hdiv : B ^ m ∣ mass B y := by
    refine Finset.dvd_sum fun i _ => Nat.pow_dvd_pow B ?_
    exact le_trans ((Nat.pow_lt_pow_iff_right hB).mp a.above).le (hy.monotone (Fin.zero_le i))
  have hle : mass B y ≤ m * B ^ m := by
    obtain ⟨k, hk⟩ := hdiv
    have hl := a.lower
    rw [hk, Nat.mul_comm _ k, ← Nat.succ_mul, Nat.mul_lt_mul_right (Nat.pow_pos (by omega))] at hl
    rw [hk, Nat.mul_comm _ k]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hl)
  have := a.upper
  unfold remainder
  omega

theorem Decoded.mass_at (a : Decoded B K N D x c) (m : ℕ) :
    mass B (shift (m+D) c) = N * B ^ m := by
  rw [mass_digits, ← a.index]

theorem Decoded.split_at (hB : 1 < B) (a : Decoded B K N D x c) (hw : Window B N x m) :
    mass B (shift (m+D) c) + (m-N) * B ^ m = m * B ^ m ∧
      (m-N) * B ^ m < B ^ shift (m+D) c 0 := by
  obtain ⟨lo, hi⟩ := (a.window_iff hB).mp hw
  constructor
  · rw [a.mass_at, ← Nat.add_mul, Nat.add_sub_of_le lo]
  · dsimp only [shift]
    rw [a.start, Nat.add_zero, Nat.pow_add, Nat.mul_comm (B ^ m),
      Nat.mul_lt_mul_right (Nat.pow_pos (by omega))]
    exact lt_of_le_of_lt (by omega : m-N ≤ D) (Nat.lt_pow_self hB)

/-- Soundness and completeness of the working rows. They force positive
padding even when the working position coincides with the anchor. -/
theorem Decoded.reading_iff (hB : 1 < B) (a : Decoded B K N D x c)
    (hw : Window B N x m) {y : Fin (h+2) → ℕ} :
    Reading B m y ↔ 0 < D ∧ y = shift (m+D) c := by
  obtain ⟨he, hu⟩ := a.split_at hB hw
  constructor
  · intro r
    obtain ⟨he', hu'⟩ := r.split hB
    have eq := (leading_unique hB ((powers_mono_iff hB y).mp r.ordered)
      (shift_mono a.ordered _) hu' hu (he'.trans he.symm)).1
    have := (Nat.pow_lt_pow_iff_right hB).mp r.above
    simp only [eq, shift, a.start, Nat.add_zero] at this
    exact ⟨by omega, eq⟩
  · rintro ⟨hd, rfl⟩
    constructor
    · exact (powers_mono_iff hB _).mpr (shift_mono a.ordered _)
    · apply Nat.pow_lt_pow_right hB
      simp only [shift, a.start, Nat.add_zero]
      omega
    · have : 0 < B ^ m := Nat.pow_pos (by omega)
      omega
    · omega

theorem Decoded.remainder_eq (hB : 1 < B) (a : Decoded B K N D x c)
    (hw : Window B N x m) {y : Fin (h+2) → ℕ} (r : Reading B m y) :
    remainder B m y = (m-N) * B ^ m := by
  rw [remainder, ((a.reading_iff hB hw).mp r).2, a.mass_at, Nat.sub_mul]

/-- Working positions, their digit rows, and the three boundary tests. -/
structure Boundary (B N : ℕ) (x : Fin (h+2) → ℕ) (p w : ℕ) (u v : Fin (h+2) → ℕ) : Prop where
  pWindow : Window B N x p
  wWindow : Window B N x w
  pRead : Reading B p u
  wRead : Reading B w v
  endEq : B ^ w = B ^ x 0
  gapEq : B ^ u (Fin.last (h+1)) = B ^ v 0
  remEq : remainder B p u = B ^ w

def top (c : Fin (h+2) → ℕ) : ℕ := c (Fin.last (h+1))

def pad (B : ℕ) (c : Fin (h+2) → ℕ) : ℕ := top c + B ^ top c

theorem pad_pos (hB : 1 < B) (c : Fin (h+2) → ℕ) : 0 < pad B c := by
  have : 0 < B ^ top c := Nat.pow_pos (by omega)
  unfold pad
  omega

/-- All boundary witnesses, including both working digit blocks, are
uniquely specified by the offsets. Conversely these values pass every row. -/
theorem Decoded.boundary_iff (hB : 1 < B) (a : Decoded B K N D x c)
    {p w : ℕ} {u v : Fin (h+2) → ℕ} :
    Boundary B N x p w u v ↔ D = pad B c ∧ p = N + B ^ top c ∧ w = N + D ∧
      u = shift (p+D) c ∧ v = shift (w+D) c := by
  constructor
  · intro rows
    have hu := ((a.reading_iff hB rows.pWindow).mp rows.pRead).2
    have hv := ((a.reading_iff hB rows.wWindow).mp rows.wRead).2
    have hw := (Nat.pow_right_inj hB).mp rows.endEq
    simp only [a.digits, shift, a.start, Nat.add_zero] at hw
    have hg := (Nat.pow_right_inj hB).mp rows.gapEq
    simp only [hu, hv, shift, a.start, Nat.add_zero] at hg
    have hpw : w = p + top c := by unfold top; omega
    have hr := rows.remEq
    rw [a.remainder_eq hB rows.pWindow rows.pRead, hpw, Nat.pow_add,
      Nat.mul_comm (B ^ p)] at hr
    have hp := Nat.mul_right_cancel (Nat.pow_pos (by omega)) hr
    have hn := ((a.window_iff hB).mp rows.pWindow).1
    unfold pad
    exact ⟨by omega, by omega, hw, hu, hv⟩
  · rintro ⟨hd, hp, hw, hu, hv⟩
    have hdpos : 0 < D := hd.symm ▸ pad_pos hB c
    have hpw : w = p + top c := by unfold pad at hd; omega
    have pw : Window B N x p := (a.window_iff hB).mpr ⟨by omega, by omega⟩
    have ww : Window B N x w := (a.window_iff hB).mpr ⟨by omega, by omega⟩
    have pr := (a.reading_iff hB pw).mpr ⟨hdpos, hu⟩
    have wr := (a.reading_iff hB ww).mpr ⟨hdpos, hv⟩
    refine ⟨pw, ww, pr, wr, ?_, ?_, ?_⟩
    · simp only [hw, a.digits, shift, a.start, Nat.add_zero]
    · apply (Nat.pow_right_inj hB).mpr
      simp only [hu, hv, shift, a.start, Nat.add_zero]
      unfold top at hpw
      omega
    · rw [a.remainder_eq hB pw pr, hpw, Nat.pow_add, Nat.mul_comm,
        show p-N = B ^ top c by omega]

/-! ## Encoding and recovering the ordered wire gaps -/

/-- The adjacent differences are read in slot order, even for equal wires. -/
def wires (c : Fin (h+2) → ℕ) (i : Fin h) : ℕ :=
  c i.succ.castSucc - c i.castSucc.castSucc - 1

def prefixOffsets (v : Fin h → ℕ) : Fin (h+1) → ℕ :=
  Fin.induction 0 (fun i s => s + v i + 1)

def offsets (K : ℕ) (v : Fin h → ℕ) : Fin (h+2) → ℕ :=
  Fin.lastCases (prefixOffsets v (Fin.last h) + K) (prefixOffsets v)

theorem offsets_zero (K : ℕ) (v : Fin h → ℕ) : offsets K v 0 = 0 := by
  change offsets K v (0 : Fin (h+1)).castSucc = 0
  rw [offsets, Fin.lastCases_castSucc]
  rfl

theorem offsets_step (K : ℕ) (v : Fin h → ℕ) (i : Fin h) :
    offsets K v i.succ.castSucc = offsets K v i.castSucc.castSucc + v i + 1 := by
  simp only [offsets, Fin.lastCases_castSucc, prefixOffsets, Fin.induction_succ]

theorem offsets_last (K : ℕ) (v : Fin h → ℕ) :
    offsets K v (Fin.last (h+1)) = offsets K v (Fin.last h).castSucc + K := by
  simp only [offsets, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem offsets_layout (hK : 0 < K) (v : Fin h → ℕ) : Layout K (offsets K v) := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, offsets_zero _ _, offsets_last _ _⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, offsets_last]
    omega
  | cast j =>
    rw [← Fin.castSucc_succ, offsets_step]
    omega

theorem wires_offsets (K : ℕ) (v : Fin h → ℕ) : wires (offsets K v) = v := by
  funext i
  rw [wires, offsets_step]
  omega

theorem Layout.wire_step (a : Layout K c) (i : Fin h) :
    c i.succ.castSucc = c i.castSucc.castSucc + wires c i + 1 := by
  have lt : c i.castSucc.castSucc < c i.succ.castSucc := a.ordered (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  unfold wires
  omega

theorem Layout.reencode (a : Layout K c) : offsets K (wires c) = c := by
  have he (i : Fin (h+1)) : offsets K (wires c) i.castSucc = c i.castSucc := by
    induction i using Fin.induction with
    | zero => rw [Fin.castSucc_zero, offsets_zero, a.start]
    | succ i ih => rw [offsets_step, ih, a.wire_step]
  funext i
  induction i using Fin.lastCases with
  | last => rw [offsets_last, he, a.gap]
  | cast i => exact he i

/-! ## Recovering a position from two raw sequence values -/

def term (B i : ℕ) : ℕ := i * B ^ i

structure PairRows (B P Q : ℕ) : Prop where
  left : ∃ i, P = term B i
  right : ∃ j, Q = term B j
  pos : 0 < P
  lower : B * P < Q
  upper : Q < 2 * B * P

theorem term_strictMono (hB : 1 < B) : StrictMono (term B) := by
  intro i j hij
  have hb : 0 < B := by omega
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hij (Nat.pow_pos hb))
    (Nat.mul_le_mul_left j (Nat.pow_le_pow_right hb hij.le))

theorem term_step (B i : ℕ) : term B (i+1) = B * term B i + B ^ (i+1) := by
  unfold term
  rw [Nat.pow_succ]
  ring

theorem adjacent_upper_iff (hB : 1 < B) (i : ℕ) :
    term B (i+1) < 2 * B * term B i ↔ 2 ≤ i := by
  rw [show 2 * B * term B i = 2 * i * B ^ (i+1) by
    unfold term; rw [Nat.pow_succ]; ring]
  unfold term
  rw [Nat.mul_lt_mul_right (Nat.pow_pos (by omega))]
  omega

theorem pair_iff (hB : 1 < B) {P Q : ℕ} :
    PairRows B P Q ↔ ∃! m : ℕ, 3 ≤ m ∧ P = term B (m-1) ∧ Q = term B m := by
  have hb : 0 < B := by omega
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, _, hl, hu⟩
    have hij : i < j := by
      have h := Nat.le_mul_of_pos_left (term B i) hb
      exact (term_strictMono hB).lt_iff_lt.mp (lt_of_le_of_lt h hl)
    have hskip : 2 * B * term B i ≤ term B (i+2) := by
      have : 2 * (B * term B i) ≤ B * (B * term B i) := Nat.mul_le_mul_right _ hB
      rw [term_step, term_step, Nat.mul_assoc]
      exact this.trans (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        (Nat.le_add_right _ _))
    have hj := (term_strictMono hB).lt_iff_lt.mp (lt_of_lt_of_le hu hskip)
    have hj' : j = i+1 := by omega
    subst j
    have hi := (adjacent_upper_iff hB i).mp hu
    exact ⟨i+1, ⟨by omega, rfl, rfl⟩,
      fun k hk => (term_strictMono hB).injective hk.2.2.symm⟩
  · rintro ⟨m, ⟨hm, rfl, rfl⟩, _⟩
    cases m with
    | zero => omega
    | succ i =>
      refine ⟨⟨i, rfl⟩, ⟨i+1, rfl⟩, Nat.mul_pos (by omega) (Nat.pow_pos hb),
        ?_, (adjacent_upper_iff hB i).mpr (by omega)⟩
      rw [term_step]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos hb)

theorem power_reading (B m : ℕ) (hm : 3 ≤ m) :
    term B m - B * term B (m-1) = B ^ m := by
  cases m with
  | zero => omega
  | succ i => rw [term_step, Nat.succ_sub_one, Nat.add_sub_cancel_left]

/-! ## The complete anchor and boundary, in both directions -/

structure Frame (h : ℕ) where
  N : ℕ
  x : Fin (h+2) → ℕ
  p : ℕ
  w : ℕ
  u : Fin (h+2) → ℕ
  v : Fin (h+2) → ℕ

def Frame.Rows (B K : ℕ) (f : Frame h) : Prop :=
  AnchorRows B K f.N f.x ∧ Window B f.N f.x f.N ∧ Reading B f.N f.x ∧
    Boundary B f.N f.x f.p f.w f.u f.v

def fromOffsets (B : ℕ) (c : Fin (h+2) → ℕ) : Frame h :=
  let D := pad B c
  let N := mass B (shift D c)
  let p := N + B ^ top c
  let w := N + D
  ⟨N, shift (N+D) c, p, w, shift (p+D) c, shift (w+D) c⟩

def encode (B K : ℕ) (v : Fin h → ℕ) : Frame h := fromOffsets B (offsets K v)

theorem fromOffsets_decoded (B : ℕ) (a : Layout K c) :
    Decoded B K (fromOffsets B c).N (pad B c) (fromOffsets B c).x c :=
  ⟨a, rfl, rfl⟩

theorem fromOffsets_rows (hB : 1 < B) (a : Layout K c) : Frame.Rows B K (fromOffsets B c) := by
  have d := fromOffsets_decoded B a
  have hw : Window B (fromOffsets B c).N (fromOffsets B c).x (fromOffsets B c).N :=
    (d.window_iff hB).mpr ⟨le_rfl, Nat.le_add_right _ _⟩
  exact ⟨d.anchor hB, hw, (d.reading_iff hB hw).mpr ⟨pad_pos hB c, rfl⟩,
    (d.boundary_iff hB).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem wires_shift (k : ℕ) (c : Fin (h+2) → ℕ) :
    wires (shift k c) = wires c := by
  funext i
  simp only [wires, shift, Nat.add_sub_add_left]

theorem wires_encode (B K : ℕ) (v : Fin h → ℕ) : wires (encode B K v).x = v := by
  simp only [encode, fromOffsets, wires_shift, wires_offsets]

theorem Frame.Rows.recover (hB : 1 < B) {f : Frame h} (a : Frame.Rows B K f) :
    f = encode B K (wires f.x) := by
  obtain ⟨N, x, p, w, u, v⟩ := f
  change AnchorRows B K N x ∧ _ ∧ _ ∧ Boundary B N x p w u v at a
  obtain ⟨D, c, d⟩ := decode hB a.1
  obtain ⟨hd, hp, hw, hu, hv⟩ := (d.boundary_iff hB).mp a.2.2.2
  have hx := d.digits
  have hn := d.index
  have hc := d.toLayout.reencode
  subst u v p w x N D
  simp only [encode, wires_shift, hc]
  rfl

/-- No choices of order, exponents, padding or working blocks remain after
the wire tuple is fixed. Each tuple has exactly its canonical frame. -/
theorem frame_iff (hB : 1 < B) (hK : 0 < K) (f : Frame h) :
    Frame.Rows B K f ↔ ∃! v, f = encode B K v := by
  constructor
  · intro a
    refine ⟨wires f.x, a.recover hB, ?_⟩
    rintro v rfl
    exact (wires_encode B K v).symm
  · rintro ⟨v, rfl, _⟩
    exact fromOffsets_rows hB (offsets_layout hK v)

/-! ## Working positions and arithmetic rows -/

structure Work (B N : ℕ) (x : Fin (h+2) → ℕ) (m : ℕ) (y : Fin (h+2) → ℕ) : Prop where
  window : Window B N x m
  read : Reading B m y

variable {m' : ℕ} {y y' : Fin (h+2) → ℕ}

theorem Decoded.work_iff (hB : 1 < B) (a : Decoded B K N D x c) :
    Work B N x m y ↔ (N ≤ m ∧ m ≤ N + D) ∧ 0 < D ∧ y = shift (m+D) c := by
  constructor
  · intro w
    exact ⟨(a.window_iff hB).mp w.window, (a.reading_iff hB w.window).mp w.read⟩
  · rintro ⟨hw, hy⟩
    have hu := (a.window_iff hB).mpr hw
    exact ⟨hu, (a.reading_iff hB hu).mpr hy⟩

theorem Decoded.wire_move (hB : 1 < B) (a : Decoded B K N D x c)
    (w : Work B N x m y) (w' : Work B N x m' y') (i : Fin h) :
    B ^ y i.succ.castSucc = B * B ^ y' i.castSucc.castSucc ↔ m' = m + wires c i := by
  rw [← Nat.pow_succ', Nat.pow_right_inj hB, ((a.work_iff hB).mp w).2.2,
    ((a.work_iff hB).mp w').2.2]
  simp only [shift, a.toLayout.wire_step]
  omega

theorem fixed_move (hB : 1 < B) (m m' j : ℕ) :
    B ^ m' = B ^ j * B ^ m ↔ m' = m + j := by
  rw [Nat.mul_comm, ← Nat.pow_add, Nat.pow_right_inj hB]

theorem Decoded.power_gate (hB : 1 < B) (a : Decoded B K N D x c)
    {w v : ℕ} (u : Work B N x (N+w) y) :
    remainder B (N+w) y = B ^ (N+w+v) ↔ w = B ^ v := by
  rw [a.remainder_eq hB u.window u.read, Nat.add_sub_cancel_left,
    Nat.pow_add B (N+w) v, Nat.mul_comm]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)), fun he => by rw [he]⟩

theorem Decoded.index_bound (hB : 1 < B) (a : Decoded B K N D x c) : D + top c < N := by
  have hd := (leading_bound hB (shift_mono a.ordered D) (Nat.pow_pos (by omega))).1
  rw [← a.index] at hd
  exact lt_of_lt_of_le (Nat.lt_pow_self hB) hd

/-- The final coefficient test recovers a genuine base power. -/
theorem Decoded.external (hB : 1 < B) (a : Decoded B K N D x c)
    {e z : ℕ} (w : Work B N x (N+e) y) :
    z * term B N = mass B y ↔ z = B ^ e := by
  have hN := a.index_bound hB
  have ha : 0 < term B N := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have he : mass B y = B ^ e * term B N := by
    rw [((a.work_iff hB).mp w).2.2, a.mass_at, Nat.pow_add, term]
    ring
  rw [he]
  exact ⟨Nat.mul_right_cancel ha, fun hz => by rw [hz]⟩

/-- The nonnegative version of the shifted square equality. -/
private theorem shifted_identity (hB : 1 < B) (m r a : ℕ) :
    (r+a+a) * B ^ (m+a+a) + r * B ^ m + B ^ m =
      2 * ((r+a) * B ^ (m+a)) +
      B ^ m * (1 + r * (B ^ a - 1) ^ 2 + 2 * a * B ^ a * (B ^ a - 1)) := by
  obtain ⟨k, hk⟩ := Nat.le.dest (show 1 ≤ B ^ a from Nat.pow_pos (by omega))
  rw [Nat.pow_add B (m+a) a, Nat.pow_add B m a, ← hk, Nat.add_sub_cancel_left]
  ring

/-- After the moves have positioned the four working blocks, the equality
and strict guard are exactly the guarded displacement of the square lemma. -/
theorem Decoded.square_rows (hB : 1 < B) (d : Decoded B K N D x c)
    {r a b : ℕ} {u v s t : Fin (h+2) → ℕ}
    (hu : Work B N x (N+r) u) (hv : Work B N x (N+r+a) v)
    (hs : Work B N x (N+r+a+a) s) (ht : Work B N x (N+b) t) :
    (remainder B (N+r+a+a) s + remainder B (N+r) u + B ^ (N+r) =
      2 * remainder B (N+r+a) v + B ^ (N+r+b) ∧
      remainder B (N+b) t < 3 * B ^ (N+b+a)) ↔ Square.Guard B a b r := by
  rw [d.remainder_eq hB hs.window hs.read, d.remainder_eq hB hu.window hu.read,
    d.remainder_eq hB hv.window hv.read, d.remainder_eq hB ht.window ht.read,
    show N+r+a+a-N = r+a+a by omega, show N+r+a-N = r+a by omega,
    Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, shifted_identity hB,
    Nat.pow_add B (N+r) b, Nat.pow_add B (N+b) a, add_right_inj,
    mul_left_cancel_iff_of_pos (Nat.pow_pos (by omega)),
    show 3 * (B ^ (N+b) * B ^ a) = 3 * B ^ a * B ^ (N+b) by ring,
    Nat.mul_lt_mul_right (Nat.pow_pos (by omega)), eq_comm]
  rfl

theorem square_input (hB : 1 < B) (N a : ℕ) :
    B * B * B ^ N < B ^ (N+a) ↔ 3 ≤ a := by
  rw [Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_succ', Nat.pow_lt_pow_iff_right hB]
  omega

/-! ## Growth and space for paths -/

/-- The offset just before the reserved final gap. -/
def span (c : Fin (h+2) → ℕ) : ℕ := c (Fin.last h).castSucc

theorem Layout.wire_lt (d : Layout K c) (i : Fin h) : wires c i < span c := by
  have he := d.wire_step i
  have hle : c i.succ.castSucc ≤ span c :=
    d.ordered.monotone (show i.succ ≤ Fin.last h from Fin.le_last _)
  omega

theorem Decoded.growth (hB : 1 < B) (hK : 2 ≤ K) (d : Decoded B K N D x c)
    (w : Work B N x m y) :
    3 ≤ N ∧ N ≤ m ∧ (∀ j, m < y j) ∧
    ∀ i, wires c i ≤ term B N ∧ wires c i ≤ m - 1 ∧ ∀ j, wires c i ≤ y j - 1 := by
  have hg : top c = span c + K := d.gap
  have hn := d.index_bound hB
  have hm := ((d.window_iff hB).mp w.window).1
  have hpow (j) : m < y j := by
    have hu := ((d.work_iff hB).mp w).2
    rw [hu.2, shift]
    omega
  have ha : N ≤ term B N := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  refine ⟨by omega, hm, hpow, fun i => ?_⟩
  have := d.toLayout.wire_lt i
  exact ⟨by omega, by omega, fun j => by have := hpow j; omega⟩

theorem gap_exists (hB : 1 < B) (L : ℕ) : ∃ K : ℕ, 2 ≤ K ∧ L + 1 < B ^ K :=
  ⟨L + 2, by omega, lt_trans (by omega) (Nat.lt_pow_self hB)⟩

theorem padding_bound (hB : 1 < B) {L : ℕ} (hK : L + 1 < B ^ K) (d : Layout K c) :
    B ^ span c + L * (span c + 1) < B ^ top c ∧ B ^ top c ≤ pad B c := by
  have hx : span c + 1 ≤ B ^ span c := Nat.lt_pow_self hB
  have hd : top c = span c + K := d.gap
  constructor
  · rw [hd, Nat.pow_add]
    have h₁ := Nat.mul_le_mul_left L hx
    have h₂ := Nat.mul_lt_mul_of_pos_left hK (Nat.pow_pos (by omega : 0 < B) (n := span c))
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ L] at h₂
    omega
  · exact Nat.le_add_left _ _

/-- A translated path fits even after a square displacement. For an
ordinary path one takes `r = 0`. -/
theorem Decoded.room (hB : 1 < B) (d : Decoded B K N D x c) (hd : D = pad B c)
    {r l L : ℕ} (hK : L+1 < B ^ K) (hr : r ≤ B ^ span c) (hl : l ≤ L * (span c + 1)) :
    Window B N x (N+r+l) := by
  obtain ⟨h₁, h₂⟩ := padding_bound hB hK d.toLayout
  rw [d.window_iff hB]
  omega

theorem Layout.square_room (hB : 1 < B) (d : Layout K c) {a r : ℕ} (ha : 3 ≤ a)
    (i : Fin h) (g : Square.Guard B a (wires c i) r) : r < B ^ span c :=
  lt_of_lt_of_le (Square.guard_bounds hB ha g).2
    (Nat.pow_le_pow_right (by omega) (d.wire_lt i).le)

/-! ## Paths with fixed and variable moves -/

inductive Move (h : ℕ) where
  | fixed : ℕ → Move h
  | wire : Fin h → Move h

def Move.step (v : Fin h → ℕ) : Move h → ℕ
  | .fixed j => j
  | .wire i => v i

def Move.cost : Move h → ℕ
  | .fixed j => j
  | .wire _ => 1

def Move.row (B m : ℕ) (y : Fin (h+2) → ℕ) (m' : ℕ) (y' : Fin (h+2) → ℕ) :
    Move h → Prop
  | .fixed j => B ^ m' = B ^ j * B ^ m
  | .wire i => B ^ y i.succ.castSucc = B * B ^ y' i.castSucc.castSucc

theorem Decoded.move_iff (hB : 1 < B) (d : Decoded B K N D x c)
    (w : Work B N x m y) (w' : Work B N x m' y') (s : Move h) :
    Move.row B m y m' y' s ↔ m' = m + s.step (wires c) := by
  cases s with
  | fixed j => exact fixed_move hB _ _ _
  | wire i => exact d.wire_move hB w w' i

def distance (v : Fin h → ℕ) (path : List (Move h)) : ℕ := (path.map (Move.step v)).sum

def cost (path : List (Move h)) : ℕ := (path.map Move.cost).sum

theorem Layout.distance_le (d : Layout K c) (path : List (Move h)) :
    distance (wires c) path ≤ cost path * (span c + 1) := by
  induction path with
  | nil => simp [distance, cost]
  | cons s path ih =>
    have hstep : s.step (wires c) ≤ s.cost * (span c + 1) := by
      cases s with
      | fixed j => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      | wire i =>
        rw [Move.step, Move.cost, Nat.one_mul]
        exact le_trans (d.wire_lt i).le (Nat.le_succ _)
    simp only [distance, cost, List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add hstep ih

abbrev Stop (h : ℕ) := ℕ × (Fin (h+2) → ℕ)

/-- Each step adds a working block and one linear equality. The last
index `k` names the existing endpoint and adds no extra block. -/
def PathRows (B N : ℕ) (x : Fin (h+2) → ℕ) (k : ℕ) :
    ℕ → (Fin (h+2) → ℕ) → List (Move h) → List (Stop h) → Prop
  | m, _, [], [] => k = m
  | m, y, s :: ss, (m',y') :: qs =>
    Work B N x m' y' ∧ Move.row B m y m' y' s ∧ PathRows B N x k m' y' ss qs
  | _, _, _, _ => False

def stops (D : ℕ) (c : Fin (h+2) → ℕ) : ℕ → List (Move h) → List (Stop h)
  | _, [] => []
  | m, s :: ss =>
    let m' := m + s.step (wires c)
    (m', shift (m'+D) c) :: stops D c m' ss

/-- All intermediate positions are uniquely determined. Their existence
needs only the final upper bound, since all moves are nonnegative. -/
theorem Decoded.path_iff (hB : 1 < B) (d : Decoded B K N D x c)
    (w : Work B N x m y) (ss : List (Move h)) (qs : List (Stop h)) (k : ℕ) :
    PathRows B N x k m y ss qs ↔
      k = m + distance (wires c) ss ∧ k ≤ N + D ∧ qs = stops D c m ss := by
  induction ss generalizing m y qs with
  | nil =>
    have hhi := ((d.work_iff hB).mp w).1.2
    cases qs with
    | nil =>
      simp only [PathRows, distance, List.map_nil, List.sum_nil, Nat.add_zero, stops,
        and_true]
      exact ⟨fun e => ⟨e, e.symm ▸ hhi⟩, And.left⟩
    | cons q qs => simp [PathRows, stops]
  | cons s ss ih =>
    obtain ⟨⟨hlo, _⟩, hpos, _⟩ := (d.work_iff hB).mp w
    have hd : distance (wires c) (s :: ss) = s.step (wires c) + distance (wires c) ss := by
      simp only [distance, List.map_cons, List.sum_cons]
    rw [hd, ← Nat.add_assoc]
    constructor
    · intro rows
      match qs with
      | [] => exact False.elim rows
      | (m',y') :: qs =>
        obtain ⟨w', hr, tail⟩ := rows
        have hy := ((d.work_iff hB).mp w').2.2
        obtain ⟨hk, hfit, he⟩ := (ih w' qs).mp tail
        have hn := (d.move_iff hB w w' s).mp hr
        subst qs y' m'
        exact ⟨hk, hfit, rfl⟩
    · rintro ⟨hk, hfit, rfl⟩
      let m' := m + s.step (wires c)
      have hl : N ≤ m' := by unfold m'; omega
      have hh : m' ≤ N + D := by unfold m'; omega
      have w' : Work B N x m' (shift (m'+D) c) := (d.work_iff hB).mpr ⟨⟨hl, hh⟩, hpos, rfl⟩
      exact ⟨w', (d.move_iff hB w w' s).mpr rfl, (ih w' _).mpr ⟨hk, hfit, rfl⟩⟩

/-- Uniform choice of the gap for a path of bounded cost. -/
theorem Decoded.realize_path (hB : 1 < B) (d : Decoded B K N D x c) (hd : D = pad B c)
    {r L : ℕ} (hK : L+1 < B ^ K) (hr : r ≤ B ^ span c)
    (ss : List (Move h)) (hl : cost ss ≤ L) :
    Work B N x (N+r) (shift (N+r+D) c) ∧
      ∃! q : ℕ × List (Stop h), PathRows B N x q.1 (N+r) (shift (N+r+D) c) ss q.2 := by
  have hw := d.room hB hd hK hr
    ((d.toLayout.distance_le ss).trans (Nat.mul_le_mul_right _ hl))
  have hfit := ((d.window_iff hB).mp hw).2
  have hpos : 0 < D := hd.symm ▸ pad_pos hB c
  have w : Work B N x (N+r) (shift (N+r+D) c) :=
    (d.work_iff hB).mpr ⟨⟨by omega, by omega⟩, hpos, rfl⟩
  refine ⟨w, ⟨N+r+distance (wires c) ss, stops D c (N+r) ss⟩,
    (d.path_iff hB w ss _ _).mpr ⟨rfl, hfit, rfl⟩, ?_⟩
  rintro ⟨k, qs⟩ hq
  obtain ⟨he, _, hq'⟩ := (d.path_iff hB w ss qs k).mp hq
  exact Prod.ext he hq'

/-- Endpoint comparisons give equality and strict order of the two linear
expressions represented by paths out of the same starting position. -/
theorem Decoded.compare_paths (hB : 1 < B) (d : Decoded B K N D x c)
    (w : Work B N x m y) {ss ts : List (Move h)} {qs ps : List (Stop h)} {k j : ℕ}
    (hs : PathRows B N x k m y ss qs) (ht : PathRows B N x j m y ts ps) :
    (B ^ k = B ^ j ↔ distance (wires c) ss = distance (wires c) ts) ∧
    (B ^ k < B ^ j ↔ distance (wires c) ss < distance (wires c) ts) := by
  have hk := ((d.path_iff hB w ss qs k).mp hs).1
  have hj := ((d.path_iff hB w ts ps j).mp ht).1
  rw [Nat.pow_right_inj hB, Nat.pow_lt_pow_iff_right hB]
  omega

/-! ## Uniqueness statements at the raw and frame interfaces -/

/-- Even a stand-alone power has a unique pair of raw range values. -/
theorem unique_power_pair (hB : 1 < B) (hm : 3 ≤ m) :
    ∃! q : ℕ × ℕ, PairRows B q.1 q.2 ∧ q.2 - B * q.1 = B ^ m := by
  refine ⟨(term B (m-1), term B m), ⟨(pair_iff hB).mpr ?_, power_reading B m hm⟩, ?_⟩
  · exact ⟨m, ⟨hm, rfl, rfl⟩, fun n hn => (term_strictMono hB).injective hn.2.2.symm⟩
  · rintro ⟨P, Q⟩ ⟨pq, he⟩
    change Q - B * P = B ^ m at he
    obtain ⟨n, ⟨hn, hp, hq⟩, _⟩ := (pair_iff hB).mp pq
    change P = term B (n-1) at hp
    change Q = term B n at hq
    rw [hq, hp, power_reading B n hn, Nat.pow_right_inj hB] at he
    subst n
    exact Prod.ext hp hq

theorem unique_frame (hB : 1 < B) (hK : 0 < K) (v : Fin h → ℕ) :
    ∃! f : Frame h, Frame.Rows B K f ∧ wires f.x = v := by
  refine ⟨encode B K v, ⟨fromOffsets_rows hB (offsets_layout hK v), wires_encode B K v⟩, ?_⟩
  rintro f ⟨hf, hv⟩
  exact (hf.recover hB).trans (congrArg (encode B K) hv)

/-- The fresh block at the input wire always fits. Its rows accept exactly
the matching external power and introduce no further choices. -/
theorem Frame.Rows.coefficient (hB : 1 < B) {f : Frame h} (a : Frame.Rows B K f)
    (i : Fin h) (z : ℕ) :
    (∃! y, Work B f.N f.x (f.N + wires f.x i) y ∧
      z * term B f.N = mass B y) ↔ z = B ^ wires f.x i := by
  obtain ⟨D, c, d⟩ := decode hB a.1
  have hd := ((d.boundary_iff hB).mp a.2.2.2).1
  have he : wires f.x = wires c := by rw [d.digits, wires_shift]
  have hw : wires f.x i ≤ D := by
    have := d.toLayout.wire_lt i
    have : top c = span c + K := d.gap
    unfold pad at hd
    rw [he]
    omega
  have hpos : 0 < D := hd.symm ▸ pad_pos hB c
  constructor
  · rintro ⟨y, ⟨w, hrow⟩, _⟩
    exact (d.external hB w).mp hrow
  · intro hz
    have w : Work B f.N f.x (f.N + wires f.x i) (shift (f.N + wires f.x i + D) c) :=
      (d.work_iff hB).mpr ⟨⟨by omega, by omega⟩, hpos, rfl⟩
    exact ⟨_, ⟨w, (d.external hB w).mpr hz⟩,
      fun _ h' => ((d.work_iff hB).mp h'.1).2.2⟩

/-- Starting with the actual movement and coefficient rows, recover both
the position of the final block and the only possible external coefficient. -/
theorem Frame.Rows.external_iff (hB : 1 < B) {f : Frame h} (a : Frame.Rows B K f)
    (w : Work B f.N f.x m y) (i : Fin h) (z : ℕ) :
    (B ^ f.x i.succ.castSucc = B * B ^ y i.castSucc.castSucc ∧
      z * term B f.N = mass B y) ↔ m = f.N + wires f.x i ∧ z = B ^ wires f.x i := by
  obtain ⟨D, c, d⟩ := decode hB a.1
  have hw : Work B f.N f.x f.N f.x := ⟨a.2.1, a.2.2.1⟩
  have he : wires f.x = wires c := by rw [d.digits, wires_shift]
  rw [d.wire_move hB hw w i, he]
  apply and_congr_right
  intro hm
  subst m
  exact d.external hB w

/-! ## Converting the initial arithmetic relations -/

/-- The modulus at `y = 0` is already at least four. The power to be
recovered is strictly smaller for every nonnegative input. -/
theorem four_power_bound (hB : 1 < B) (y : ℕ) : 4 ^ y < B ^ (2*y+3) - 4 := by
  have h : 4 ^ y * 8 ≤ B ^ (2*y+3) := by
    have h' := Nat.pow_le_pow_left (show 2 ≤ B from hB) (2*y+3)
    rw [Nat.pow_add, Nat.pow_mul] at h'
    exact h'
  have : 0 < 4 ^ y := Nat.pow_pos (by decide)
  omega

theorem four_power_remainder (hB : 1 < B) (y : ℕ) :
    B ^ ((2*y+3)*y) % (B ^ (2*y+3) - 4) = 4 ^ y := by
  have hb := four_power_bound hB y
  have hpos := lt_of_le_of_lt (Nat.zero_le _) hb
  let M := B ^ (2*y+3) - 4
  have h : B ^ (2*y+3) = M + 4 := by unfold M; omega
  have he : B ^ (2*y+3) % M = 4 % M := by rw [h, Nat.add_mod_left]
  rw [Nat.pow_mul, Nat.pow_mod, he, ← Nat.pow_mod, Nat.mod_eq_of_lt hb]

/-- The arithmetic circuit uses two base powers, products, and linear
rows. The slack implements the strict bound without a truncated difference. -/
def FourRows (B y q r s : ℕ) : Prop :=
  r + B ^ (2*y+3) * q = B ^ ((2*y+3)*y) + 4*q ∧ r + 5 + s = B ^ (2*y+3)

theorem four_rows_iff (hB : 1 < B) (y q r s : ℕ) :
    FourRows B y q r s ↔
      B ^ ((2*y+3)*y) / (B ^ (2*y+3)-4) = q ∧ 4 ^ y = r ∧ B ^ (2*y+3) - (r+5) = s := by
  let H := B ^ (2*y+3)
  let M := H - 4
  let T := B ^ ((2*y+3)*y)
  have hr : 4 ^ y < M := four_power_bound hB y
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr
  have hp : H * q = M*q + 4*q := by
    rw [← Nat.add_mul, show M+4 = H by unfold M; omega]
  have hu : T / M = q ∧ 4 ^ y = r ↔ r + M*q = T ∧ r < M := by
    rw [← four_power_remainder hB y]
    exact Nat.div_mod_unique hM
  change r + H*q = T + 4*q ∧ r+5+s = H ↔ T / M = q ∧ 4 ^ y = r ∧ H - (r+5) = s
  rw [← and_assoc, hu]
  unfold M at hp ⊢
  omega

theorem unique_four (hB : 1 < B) (y : ℕ) :
    ∃! u : ℕ × ℕ × ℕ, FourRows B y u.1 u.2.1 u.2.2 := by
  refine ⟨(_, _, B ^ (2*y+3) - (4 ^ y + 5)), (four_rows_iff hB _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨q, r, s⟩ h
  obtain ⟨hq, hr, hs⟩ := (four_rows_iff hB y q r s).mp h
  subst q r s
  rfl

/-- Linear row after setting `u = x+3`, `v = y+3`, `s = w+3` and
substituting doubled square outputs. -/
theorem shifted_product (x y w : ℕ) :
    2 * (x+3+(y+3)) ^ 2 + 48 =
      2 * (x+3) ^ 2 + 2 * (y+3) ^ 2 + 4 * (w+3) + 12 * (x+3) + 12 * (y+3) ↔
    x*y = w := by
  constructor <;> intro he <;> nlinarith

/-- The three guarded squares have unique displacements and unique output
wires whenever the product row holds. -/
structure ProductAux where
  dx : ℕ
  dy : ℕ
  dsum : ℕ
  rx : ℕ
  ry : ℕ
  rsum : ℕ

def ProductRows (B x y w : ℕ) (u : ProductAux) : Prop :=
  Square.Guard B (x+3) u.dx u.rx ∧ Square.Guard B (y+3) u.dy u.ry ∧
  Square.Guard B (x+3+(y+3)) u.dsum u.rsum ∧
  u.dsum + 48 = u.dx + u.dy + 4 * (w+3) + 12 * (x+3) + 12 * (y+3)

theorem ProductRows.sound (hB : 1 < B) {x y w : ℕ} {u : ProductAux}
    (rows : ProductRows B x y w u) : x*y = w := by
  obtain ⟨ax, ay, asum, hrow⟩ := rows
  rw [(Square.guard_iff hB (show 3 ≤ x+3 by omega)).mp ⟨_, ax⟩,
    (Square.guard_iff hB (show 3 ≤ y+3 by omega)).mp ⟨_, ay⟩,
    (Square.guard_iff hB (show 3 ≤ x+3+(y+3) by omega)).mp ⟨_, asum⟩] at hrow
  exact (shifted_product x y w).mp hrow

theorem product_iff (hB : 1 < B) (x y w : ℕ) :
    (∃! u, ProductRows B x y w u) ↔ x*y = w := by
  have hx : 3 ≤ x+3 := by omega
  have hy : 3 ≤ y+3 := by omega
  have hs : 3 ≤ x+3+(y+3) := by omega
  constructor
  · rintro ⟨u, hu, _⟩
    exact hu.sound hB
  · intro he
    obtain ⟨rx, ax⟩ := (Square.guard_iff hB hx).mpr rfl
    obtain ⟨ry, ay⟩ := (Square.guard_iff hB hy).mpr rfl
    obtain ⟨rs, asum⟩ := (Square.guard_iff hB hs).mpr rfl
    refine ⟨⟨_, _, _, rx, ry, rs⟩, ⟨ax, ay, asum, (shifted_product x y w).mpr he⟩, ?_⟩
    rintro ⟨dx, dy, ds, r, s, t⟩ ⟨gx, gy, gs, _⟩
    have edx : dx = 2 * (x+3)^2 := (Square.guard_iff hB hx).mp ⟨_, gx⟩
    have edy : dy = 2 * (y+3)^2 := (Square.guard_iff hB hy).mp ⟨_, gy⟩
    have eds : ds = 2 * (x+3+(y+3))^2 := (Square.guard_iff hB hs).mp ⟨_, gs⟩
    subst dx dy ds
    have er : r = rx := Square.guard_unique hB hx gx ax
    have es : s = ry := Square.guard_unique hB hy gy ay
    have et : t = rs := Square.guard_unique hB hs gs asum
    subst r s t
    rfl

end FixedQuery.Anchor
