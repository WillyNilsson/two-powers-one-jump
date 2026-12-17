import FixedQuery.Square

/-!
# Multiplication from the perturbed range

For every fixed natural base at least two, a unary predicate for the values
`n * B^n + n` suffices to define multiplication. The successive readings
can be selected uniformly, even at zero. The last part checks the logical
fragment of the construction separately from its arithmetic correctness.
-/

namespace FixedQuery.Drift

/-- The arithmetic sequence, used in the correctness proofs. -/
def value (B n : ℕ) : ℕ := n * B ^ n + n

/-- The sole extra predicate in the language. -/
def InRange (B x : ℕ) : Prop := ∃ i, x = value B i

/-- The offset of one makes the same test work at the first reading. -/
def Gap (B x y : ℕ) : Prop := x < y ∧ y < (2 * B) * (x + 1)

variable {B a b n t u x y z r : ℕ} {R : ℕ → Prop}

theorem value_strictMono (hB : 2 ≤ B) : StrictMono (value B) := by
  intro i j hij
  have hp := Nat.pow_le_pow_right (n := B) (by omega) (Nat.le_of_lt hij)
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hij) hp) hij

theorem gap_succ (hB : 2 ≤ B) (i : ℕ) : Gap B (value B i) (value B (i + 1)) := by
  refine ⟨value_strictMono hB (Nat.lt_succ_self _), ?_⟩
  unfold value
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst i
    simp
    omega
  · rw [pow_succ]
    have h₁ := Nat.mul_le_mul_right (B ^ i * B) (show i + 1 ≤ 2 * i by omega)
    have h₂ := Nat.mul_le_mul_right (i + 1) hB
    linarith only [h₁, h₂]

theorem gap_skip (hB : 2 ≤ B) (i : ℕ) :
    (2 * B) * (value B i + 1) ≤ value B (i + 2) := by
  unfold value
  rw [pow_succ, pow_succ]
  have hp : i + 1 ≤ B ^ i := Nat.lt_pow_self hB
  have h₁ := Nat.mul_le_mul_right (i * B * B ^ i) hB
  have h₂ := Nat.mul_le_mul_left (2 * B)
    (show i + 1 ≤ B ^ i * B from hp.trans (Nat.le_mul_of_pos_right _ (by omega)))
  linarith only [h₁, h₂, Nat.zero_le i]

theorem gap_iff (hB : 2 ≤ B) (i j : ℕ) :
    Gap B (value B i) (value B j) ↔ j = i + 1 := by
  constructor
  · rintro ⟨h, h'⟩
    have hij := (value_strictMono hB).lt_iff_lt.mp h
    have hji := (value_strictMono hB).lt_iff_lt.mp (h'.trans_le (gap_skip hB i))
    omega
  · rintro rfl
    exact gap_succ hB i

/-- Three range tests and positive linear constraints. Only the base is fixed. -/
def Readings (B : ℕ) (R : ℕ → Prop) (n t u x y z : ℕ) : Prop :=
  R x ∧ R y ∧ R z ∧ Gap B x y ∧ Gap B y z ∧
  z + (B * B) * x + 2 * (B - 1) = (2 * B) * y + ((B - 1) ^ 2) * n ∧
  x = u + n ∧ y = B * u + B * t + n + 1

private theorem index_identity (hB : 2 ≤ B) (i : ℕ) :
    value B (i + 2) + (B * B) * value B i + 2 * (B - 1) =
      (2 * B) * value B (i + 1) + ((B - 1) ^ 2) * i := by
  unfold value
  rw [pow_succ, pow_succ]
  obtain ⟨k, hk⟩ := Nat.le.dest (show 1 ≤ B by omega)
  rw [← hk, Nat.add_sub_cancel_left]
  ring

private theorem power_identity (B i : ℕ) :
    value B (i + 1) = B * (i * B ^ i) + B * B ^ i + i + 1 := by
  unfold value
  rw [pow_succ]
  ring

theorem readings_iff (hB : 2 ≤ B) :
    Readings B (InRange B) n t u x y z ↔
      t = B ^ n ∧ u = n * B ^ n ∧
      x = value B n ∧ y = value B (n + 1) ∧ z = value B (n + 2) := by
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, xy, yz, hi, hx, hy⟩
    obtain rfl := (gap_iff hB i j).mp xy
    obtain rfl := (gap_iff hB (i + 1) k).mp yz
    have hn : i = n := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < B - 1))
      (Nat.add_left_cancel ((index_identity hB i).symm.trans hi))
    subst i
    have hu : n * B ^ n = u := Nat.add_right_cancel hx
    subst u
    have ht : B ^ n = t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B)
      (Nat.add_left_cancel (Nat.add_right_cancel (Nat.add_right_cancel
        ((power_identity B n).symm.trans hy))))
    exact ⟨ht.symm, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, gap_succ hB n, gap_succ hB (n + 1),
      index_identity hB n, rfl, power_identity B n⟩

/-- Even the index and both auxiliary range witnesses are forced by the first value. -/
theorem recover_unique (hB : 2 ≤ B) (x : ℕ) :
    (∃! d : ℕ × ℕ × ℕ × ℕ × ℕ,
      Readings B (InRange B) d.1 d.2.1 d.2.2.1 x d.2.2.2.1 d.2.2.2.2) ↔ InRange B x := by
  constructor
  · rintro ⟨_, h, _⟩
    exact h.1
  · rintro ⟨i, rfl⟩
    refine ⟨(i, B ^ i, i * B ^ i, value B (i + 1), value B (i + 2)),
      (readings_iff hB).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨j, t, u, y, z⟩ h
    change Readings B (InRange B) j t u (value B i) y z at h
    obtain ⟨rfl, rfl, hji, rfl, rfl⟩ := (readings_iff hB).mp h
    obtain rfl := (value_strictMono hB).injective hji
    rfl

/-- The graph of the two readings, with an ordinary natural input `n`. -/
def Read (B : ℕ) (R : ℕ → Prop) (n t u : ℕ) : Prop :=
  ∃ x y z, Readings B R n t u x y z

theorem read_iff (hB : 2 ≤ B) :
    Read B (InRange B) n t u ↔ t = B ^ n ∧ u = n * B ^ n := by
  simp [Read, readings_iff hB]

def Power (B : ℕ) (R : ℕ → Prop) (n t : ℕ) : Prop := ∃ u, Read B R n t u

def Weighted (B : ℕ) (R : ℕ → Prop) (n u : ℕ) : Prop := ∃ t, Read B R n t u

theorem power_iff (hB : 2 ≤ B) :
    Power B (InRange B) n t ↔ t = B ^ n := by
  simp [Power, read_iff hB]

theorem weighted_iff (hB : 2 ≤ B) :
    Weighted B (InRange B) n u ↔ u = n * B ^ n := by
  simp [Weighted, read_iff hB]

/-- The equation and bound in the language of the range. -/
def ShiftEq (B : ℕ) (R : ℕ → Prop) (a b r : ℕ) : Prop :=
  ∃ p u v w s, Read B R r p u ∧ Weighted B R (r + a) v ∧
    Weighted B R (r + 2 * a) w ∧ Power B R (r + b) s ∧ w + u + p = v + v + s

def Bound (B : ℕ) (R : ℕ → Prop) (a b : ℕ) : Prop :=
  ∃ u t, Weighted B R b u ∧ Power B R (b + a) t ∧ u < 3 * t

def Test (B : ℕ) (R : ℕ → Prop) (a b r : ℕ) : Prop :=
  ShiftEq B R a b r ∧ Bound B R a b

private theorem scale_identity (hB : 2 ≤ B) (a r : ℕ) :
    (r + 2 * a) * B ^ (r + 2 * a) + r * B ^ r + B ^ r =
      (r + a) * B ^ (r + a) + (r + a) * B ^ (r + a) +
        B ^ r * (1 + r * (B ^ a - 1) ^ 2 + 2 * a * B ^ a * (B ^ a - 1)) := by
  have hp : 1 ≤ B ^ a := Nat.pow_pos (by omega)
  rw [two_mul a, pow_add, pow_add, pow_add]
  obtain ⟨k, hk⟩ := Nat.le.dest hp
  rw [← hk, Nat.add_sub_cancel_left]
  ring

theorem test_iff (hB : 2 ≤ B) :
    Test B (InRange B) a b r ↔ Square.Guard B a b r := by
  simp only [Test, ShiftEq, Bound, read_iff hB, weighted_iff hB, power_iff hB,
    and_assoc, exists_and_left, exists_eq_left]
  unfold Square.Guard
  rw [scale_identity hB, pow_add B r b, add_right_inj, pow_add B b a]
  have hr : 0 < B ^ r := Nat.pow_pos (by omega)
  have hb : 0 < B ^ b := Nat.pow_pos (by omega)
  rw [mul_left_cancel_iff_of_pos hr, show 3 * (B ^ b * B ^ a) = 3 * B ^ a * B ^ b by ring,
    Nat.mul_lt_mul_right hb, eq_comm]

/-- Handle the three small inputs without the guard. -/
def TwiceSquare (B : ℕ) (R : ℕ → Prop) (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 8) ∨
    (2 < a ∧ ∃ r, Test B R a b r)

theorem twiceSquare_iff (hB : 2 ≤ B) :
    TwiceSquare B (InRange B) a b ↔ b = 2 * a ^ 2 := by
  by_cases ha : 3 ≤ a
  · have h₀ : a ≠ 0 := by omega
    have h₁ : a ≠ 1 := by omega
    have h₂ : a ≠ 2 := by omega
    simp [TwiceSquare, h₀, h₁, h₂, show 2 < a from ha, test_iff hB, Square.guard_iff hB ha]
  · have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [TwiceSquare]

/-- All input arithmetic here consists of sums and fixed multiples. -/
def Product (B : ℕ) (R : ℕ → Prop) (x y z : ℕ) : Prop :=
  ∃ u v w, TwiceSquare B R x u ∧ TwiceSquare B R y v ∧
    TwiceSquare B R (x + y) w ∧ w = u + v + 4 * z

theorem product_iff (hB : 2 ≤ B) :
    Product B (InRange B) x y z ↔ z = x * y := by
  simp only [Product, twiceSquare_iff hB, exists_and_left, exists_eq_left]
  constructor
  · intro h
    linarith only [h]
  · rintro rfl
    ring

/-!
## Certifying the fragment

A context is extended by a natural variable on the right, starting e.g. at
`Unit`. An inductive judgment on denotations checks formation using only
`0`, `1`, `+`, variables, `=`, `<`, the chosen unary predicate, conjunction,
disjunction and existential quantification. The constructor for a binder
acts on the extended context, so one fixed formula handles all valuations.
-/

/-- Denotations of terms of additive arithmetic. -/
inductive Linear : {Γ : Type} → (Γ → ℕ) → Prop where
  | zero {Γ : Type} : Linear (fun _ : Γ => 0)
  | one {Γ : Type} : Linear (fun _ : Γ => 1)
  | add {Γ : Type} {s t : Γ → ℕ} : Linear s → Linear t → Linear (fun g => s g + t g)
  | last {Γ : Type} : Linear (fun p : Γ × ℕ => p.2)
  | shift {Γ : Type} {s : Γ → ℕ} : Linear s → Linear (fun p : Γ × ℕ => s p.1)

/-- Denotations of positive existential formulas with unary predicate `R`. -/
inductive PE (R : ℕ → Prop) : {Γ : Type} → (Γ → Prop) → Prop where
  | eq {Γ : Type} {s t : Γ → ℕ} : Linear s → Linear t → PE R (fun g => s g = t g)
  | lt {Γ : Type} {s t : Γ → ℕ} : Linear s → Linear t → PE R (fun g => s g < t g)
  | mem {Γ : Type} {s : Γ → ℕ} : Linear s → PE R (fun g => R (s g))
  | and {Γ : Type} {P Q : Γ → Prop} :
      PE R P → PE R Q → PE R (fun g => P g ∧ Q g)
  | or {Γ : Type} {P Q : Γ → Prop} :
      PE R P → PE R Q → PE R (fun g => P g ∨ Q g)
  | ex {Γ : Type} {P : Γ → ℕ → Prop} :
      PE R (fun p : Γ × ℕ => P p.1 p.2) → PE R (fun g => ∃ k, P g k)

variable {Γ : Type} {i j k l m o : Γ → ℕ}

/-- A fixed natural is an additive numeral. -/
theorem Linear.const (c : ℕ) : Linear (fun _ : Γ => c) := by
  induction c with
  | zero => exact .zero
  | succ c ih => exact ih.add .one

/-- Only multiplication by a fixed natural is admitted at the term level. -/
theorem Linear.scale (hi : Linear i) (c : ℕ) : Linear (fun g => c * i g) := by
  induction c with
  | zero => simp only [zero_mul]; exact .zero
  | succ c ih => simp only [Nat.succ_mul]; exact ih.add hi

theorem PE.congr {P Q : Γ → Prop} (hp : PE R P) (h : ∀ g, P g ↔ Q g) : PE R Q :=
  (funext fun g => propext (h g) : P = Q) ▸ hp

theorem gap_pe (B : ℕ) (hi : Linear i) (hj : Linear j) :
    PE R (fun g => Gap B (i g) (j g)) :=
  .and (.lt hi hj) (.lt hj ((hi.add .one).scale (2 * B)))

theorem readings_pe (B : ℕ) (hi : Linear i) (hj : Linear j) (hk : Linear k)
    (hl : Linear l) (hm : Linear m) (ho : Linear o) :
    PE R (fun g => Readings B R (i g) (j g) (k g) (l g) (m g) (o g)) := by
  unfold Readings
  exact .and (.mem hl) <| .and (.mem hm) <| .and (.mem ho) <|
    .and (gap_pe B hl hm) <| .and (gap_pe B hm ho) <|
    .and (.eq ((ho.add (hl.scale (B * B))).add (.const (2 * (B - 1))))
      ((hm.scale (2 * B)).add (hi.scale ((B - 1) ^ 2)))) <|
    .and (.eq hl (hk.add hi)) (.eq hm ((((hk.scale B).add (hj.scale B)).add hi).add .one))

theorem read_pe (B : ℕ) (hi : Linear i) (hj : Linear j) (hk : Linear k) :
    PE R (fun g => Read B R (i g) (j g) (k g)) := by
  unfold Read
  apply PE.ex
  apply PE.ex
  apply PE.ex
  exact readings_pe B hi.shift.shift.shift hj.shift.shift.shift hk.shift.shift.shift
    Linear.last.shift.shift Linear.last.shift Linear.last

theorem power_pe (B : ℕ) (hi : Linear i) (hj : Linear j) :
    PE R (fun g => Power B R (i g) (j g)) := by
  unfold Power
  apply PE.ex
  exact read_pe B hi.shift hj.shift .last

theorem weighted_pe (B : ℕ) (hi : Linear i) (hj : Linear j) :
    PE R (fun g => Weighted B R (i g) (j g)) := by
  unfold Weighted
  apply PE.ex
  exact read_pe B hi.shift .last hj.shift

theorem shiftEq_pe (B : ℕ) (hi : Linear i) (hj : Linear j) (hk : Linear k) :
    PE R (fun g => ShiftEq B R (i g) (j g) (k g)) := by
  unfold ShiftEq
  iterate 5 apply PE.ex
  have ha := hi.shift.shift.shift.shift.shift
  have hb := hj.shift.shift.shift.shift.shift
  have hr := hk.shift.shift.shift.shift.shift
  exact .and (read_pe B hr Linear.last.shift.shift.shift.shift Linear.last.shift.shift.shift) <|
    .and (weighted_pe B (hr.add ha) Linear.last.shift.shift) <|
    .and (weighted_pe B (hr.add (ha.scale 2)) Linear.last.shift) <|
    .and (power_pe B (hr.add hb) .last) <|
    .eq ((Linear.last.shift.add Linear.last.shift.shift.shift).add
      Linear.last.shift.shift.shift.shift)
      ((Linear.last.shift.shift.add Linear.last.shift.shift).add .last)

theorem bound_pe (B : ℕ) (hi : Linear i) (hj : Linear j) :
    PE R (fun g => Bound B R (i g) (j g)) := by
  unfold Bound
  iterate 2 apply PE.ex
  exact .and (weighted_pe B hj.shift.shift Linear.last.shift) <|
    .and (power_pe B (hj.add hi).shift.shift .last) <|
    .lt Linear.last.shift (Linear.last.scale 3)

theorem test_pe (B : ℕ) (hi : Linear i) (hj : Linear j) (hk : Linear k) :
    PE R (fun g => Test B R (i g) (j g) (k g)) :=
  .and (shiftEq_pe B hi hj hk) (bound_pe B hi hj)

theorem twiceSquare_pe (B : ℕ) (hi : Linear i) (hj : Linear j) :
    PE R (fun g => TwiceSquare B R (i g) (j g)) := by
  unfold TwiceSquare
  refine .or (.and (.eq hi .zero) (.eq hj .zero)) <|
    .or (.and (.eq hi .one) (.eq hj (.const 2))) <|
    .or (.and (.eq hi (.const 2)) (.eq hj (.const 8))) <|
    .and (.lt (.const 2) hi) ?_
  apply PE.ex
  exact test_pe B hi.shift hj.shift .last

theorem product_pe (B : ℕ) (hi : Linear i) (hj : Linear j) (hk : Linear k) :
    PE R (fun g => Product B R (i g) (j g) (k g)) := by
  unfold Product
  iterate 3 apply PE.ex
  exact .and (twiceSquare_pe B hi.shift.shift.shift Linear.last.shift.shift) <|
    .and (twiceSquare_pe B hj.shift.shift.shift Linear.last.shift) <|
    .and (twiceSquare_pe B (hi.add hj).shift.shift.shift .last) <|
    .eq .last ((Linear.last.shift.shift.add Linear.last.shift).add (hk.shift.shift.shift.scale 4))

/-- Multiplication can be applied to arbitrary additive terms in any context. -/
theorem multiplication_pe (hB : 2 ≤ B) (hi : Linear i) (hj : Linear j) (hk : Linear k) :
    PE (InRange B) (fun g => k g = i g * j g) :=
  (product_pe B hi hj hk).congr fun _ => product_iff hB

/-- The concrete case of Theorem 1.3, with three independent free variables. -/
theorem multiplication_definable (hB : 2 ≤ B) :
    PE (InRange B) (fun g : ((Unit × ℕ) × ℕ) × ℕ => g.2 = g.1.1.2 * g.1.2) :=
  multiplication_pe hB Linear.last.shift.shift Linear.last.shift Linear.last

/-! ## Transfer to other range predicates -/

/-- Replace the unary predicate by a positive existential definition. -/
theorem PE.replace {S : ℕ → Prop} {P : Γ → Prop} (hp : PE R P)
    (hR : ∀ {Δ : Type} {s : Δ → ℕ}, Linear s → PE S (fun g => R (s g))) :
    PE S P := by
  induction hp with
  | eq hs ht => exact .eq hs ht
  | lt hs ht => exact .lt hs ht
  | mem hs => exact hR hs
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ex _ ih => exact .ex ih

/-- It suffices to define the weighted power graph in another expansion. -/
theorem multiplication_of_weighted (hB : 2 ≤ B)
    (hw : ∀ {Δ : Type} {s t : Δ → ℕ}, Linear s → Linear t →
      PE R (fun g => t g = s g * B ^ s g))
    (hi : Linear i) (hj : Linear j) (hk : Linear k) :
    PE R (fun g => k g = i g * j g) := by
  apply (multiplication_pe hB hi hj hk).replace
  intro Δ s hs
  have hp : PE R (fun g => ∃ n u, u = n * B ^ n ∧ s g = u + n) := by
    iterate 2 apply PE.ex
    exact .and (hw Linear.last.shift Linear.last) (.eq hs.shift.shift (.add .last Linear.last.shift))
  exact hp.congr fun g => by simp [InRange, value]

end FixedQuery.Drift
