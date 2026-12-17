import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Size
import Mathlib.Basic.ExistsUnique

/-!
# Simultaneous cuts for existential tests on n B^n

The band width depends on the number of columns and the largest row norm.
One empty band works for every row, including rows with cancellations.
-/

namespace FixedQuery.Table

variable {k r : ℕ}

/-- A tuple of length k misses one of k + 1 consecutive bands. -/
theorem empty_band (v : ℕ → ℕ) (hv : Monotone v) (x : Fin k → ℕ) :
    ∃ j : Fin (k + 1), ∀ i, x i ≤ v j.val ∨ v (j.val + 1) < x i := by
  by_contra h
  have occupied : ∀ j : Fin (k + 1), ∃ i, v j.val < x i ∧ x i ≤ v (j.val + 1) := by
    intro j
    by_contra ho
    apply h
    refine ⟨j, fun i => ?_⟩
    exact or_iff_not_imp_left.mpr fun hlow =>
      lt_of_not_ge fun hhigh => ho ⟨i, lt_of_not_ge hlow, hhigh⟩
  choose f hf using occupied
  obtain ⟨j, l, hne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have increase (u w : Fin (k + 1)) (huw : u < w) : x (f u) < x (f w) :=
    lt_of_le_of_lt ((hf u).2.trans (hv huw)) (hf w).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (increase j l hlt).ne (congrArg x hsame)
  · exact (increase l j hgt).ne (congrArg x hsame.symm)

/-- Section 4's explicit width, using the binary length of natural numbers. -/
def width (H k : ℕ) : ℕ := 2 * (1 + H.size + (k + 2).size)

theorem width_bound (H k : ℕ) : H * (1 + k * width H k) < 2 ^ width H k := by
  let n := 1 + H.size + (k + 2).size
  have hn : n = H.size + (k + 2).size + 1 := by unfold n; omega
  have hsize : H * (k + 2) < 2 ^ n := by
    rw [hn, pow_succ, pow_add]
    have h := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self H) (Nat.lt_size_self (k + 2))
    omega
  have hdouble : 2 * n ≤ 2 ^ n := by
    rw [hn, pow_succ]
    have h := Nat.lt_two_pow_self (n := H.size + (k + 2).size)
    omega
  change H * (1 + k * (2 * n)) < 2 ^ (2 * n)
  have hpos : 0 < 2 * n := by omega
  calc
    _ ≤ H * ((k + 2) * (2 * n)) := by
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul]
      omega
    _ = H * (k + 2) * (2 * n) := (Nat.mul_assoc ..).symm
    _ < 2 ^ n * (2 * n) := Nat.mul_lt_mul_of_pos_right hsize hpos
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ hdouble
    _ = _ := by rw [← pow_add, two_mul]

/-- Sequence value at an index, viewed as an integer to permit signed rows. -/
def term (B n : ℕ) : ℤ := n * (B : ℤ) ^ n

@[simp] theorem term_zero (B : ℕ) : term B 0 = 0 := by simp [term]

abbrev Row (k : ℕ) := Fin k → ℤ
abbrev Point (k : ℕ) := Fin k → ℕ
abbrev Mask (k : ℕ) := Fin k → Bool

def linear (B : ℕ) (a : Row k) (x : Point k) : ℤ := ∑ i, a i * term B (x i)

def rowNorm (a : Row k) (c : ℤ) : ℕ := c.natAbs + ∑ i, (a i).natAbs

def height (A : Fin r → Row k) (c : Row r) : ℕ :=
  max 1 (Finset.univ.sup fun l => rowNorm (A l) (c l))

theorem rowNorm_le_height (A : Fin r → Row k) (c : Row r) (l : Fin r) :
    rowNorm (A l) (c l) ≤ height A c :=
  le_max_of_le_right (Finset.le_sup (f := fun l => rowNorm (A l) (c l)) (Finset.mem_univ l))

private theorem sum_bound (s : Finset (Fin k)) (f : Fin k → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Low rows have magnitude strictly below the common power at the next endpoint. -/
theorem low_bound {B H : ℕ} (hB : 2 ≤ B) {a : Row k} {c : ℤ}
    (hn : rowNorm a c ≤ H) (j : Fin (k + 1)) {x : Point k}
    (hx : ∀ i, x i ≤ j.val * width H k) :
    (c + linear B a x).natAbs < B ^ ((j.val + 1) * width H k) := by
  let D := width H k
  let t := j.val * D
  have hB' : 0 < B := by omega
  have hlin : (linear B a x).natAbs ≤ (∑ i, (a i).natAbs) * (t * B ^ t) := by
    unfold linear
    refine (sum_bound _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simp only [term, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hx i) (Nat.pow_le_pow_right hB' (hx i)))
  have ht : t ≤ k * D := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)
  unfold rowNorm at hn
  have hc : c.natAbs ≤ H * B ^ t := by
    exact (Nat.le_of_add_right_le hn).trans (Nat.le_mul_of_pos_right H (Nat.pow_pos hB'))
  have ha : (∑ i, (a i).natAbs) ≤ H := Nat.le_of_add_left_le hn
  calc
    _ ≤ c.natAbs + (linear B a x).natAbs := Int.natAbs_add_le ..
    _ ≤ H * B ^ t + H * (k * D * B ^ t) :=
      Nat.add_le_add hc (hlin.trans (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ ht)))
    _ = H * (1 + k * D) * B ^ t := by rw [← Nat.mul_add, Nat.mul_assoc H (1 + _), Nat.add_mul, one_mul]
    _ < B ^ D * B ^ t := Nat.mul_lt_mul_of_pos_right
      ((width_bound H k).trans_le (Nat.pow_le_pow_left hB D)) (Nat.pow_pos hB')
    _ = _ := by rw [← pow_add, Nat.add_mul, one_mul, Nat.add_comm D t]

/-! ## The dyadic separation premise of Section 2 -/

private theorem scale_bound (H t : ℕ) (ht : width H 1 ≤ t) :
    H * (1 + t) < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => simpa only [one_mul] using width_bound H 1
  | succ t _ ih =>
    rw [pow_succ, ← Nat.add_assoc, Nat.mul_add H (1 + t), Nat.mul_one]
    have h := Nat.le_mul_of_pos_right H (by omega : 0 < 1 + t)
    omega

/-- At every sufficiently late dyadic cut, **any** surviving high sum
dominates the sum of the low magnitudes plus the input allowance. The
two finite sets of slots can omit terms freely. Only the aggregate low
coefficient bound enters the threshold. -/
theorem dyadic_separation {ι : Type*} {B H i : ℕ}
    (hB : 2 ≤ B) (hH : 1 ≤ H) (hi : width H 1 ≤ i)
    (L G : Finset ι) (a : ι → ℤ) (x : ι → ℕ)
    (ha : ∑ j ∈ L, (a j).natAbs ≤ H)
    (hl : ∀ j ∈ L, x j < 2 ^ (i + 1))
    (hg : ∀ j ∈ G, 2 ^ (i + 2) ≤ x j)
    (hne : ∑ j ∈ G, a j * term B (x j) ≠ 0) :
    2 ^ i + ∑ j ∈ L, (a j * term B (x j)).natAbs <
      (∑ j ∈ G, a j * term B (x j)).natAbs := by
  let t := 2 ^ (i + 1)
  have hb : 0 < B := by omega
  have it : i ≤ t := (Nat.le_succ i).trans (Nat.lt_two_pow_self (n := i + 1)).le
  have limit : H * (1 + t) < B ^ t :=
    (scale_bound H t (hi.trans it)).trans_le (Nat.pow_le_pow_left hB _)
  have const : 2 ^ i ≤ H * B ^ t := by
    exact ((Nat.pow_le_pow_right (by decide : 0 < 2) it).trans
      (Nat.pow_le_pow_left hB t)).trans (Nat.le_mul_of_pos_left _ hH)
  have terms : ∑ j ∈ L, (a j * term B (x j)).natAbs ≤ H * (t * B ^ t) := by
    apply le_trans _ (Nat.mul_le_mul_right _ ha)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    simp only [term, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hl j hj).le
      (Nat.pow_le_pow_right hb (hl j hj).le))
  have hd : (B : ℤ) ^ (t + t) ∣ ∑ j ∈ G, a j * term B (x j) := by
    apply Finset.dvd_sum
    intro j hj
    have hexp : t + t ≤ x j := by
      unfold t
      rw [← Nat.mul_two, ← pow_succ]
      exact hg j hj
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ hexp) _) _
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow, Int.natAbs_natCast, pow_add] at bound
  calc
    _ ≤ H * B ^ t + H * (t * B ^ t) := Nat.add_le_add const terms
    _ = H * (1 + t) * B ^ t := by
      rw [← Nat.mul_add, Nat.mul_assoc H (1 + _), Nat.add_mul, one_mul]
    _ < B ^ t * B ^ t := Nat.mul_lt_mul_of_pos_right limit (Nat.pow_pos hb)
    _ ≤ _ := bound

/-- One computable stage works uniformly over the finite list of rows,
including every omission of terms in any row. -/
theorem dyadic_rows {B i : ℕ} (hB : 2 ≤ B) (A : Fin r → Row k)
    (hi : width (height A (fun _ => 0)) 1 ≤ i) (l : Fin r)
    (L G : Finset (Fin k)) (x : Point k)
    (hl : ∀ j ∈ L, x j < 2 ^ (i + 1))
    (hg : ∀ j ∈ G, 2 ^ (i + 2) ≤ x j)
    (hne : ∑ j ∈ G, A l j * term B (x j) ≠ 0) :
    2 ^ i + ∑ j ∈ L, (A l j * term B (x j)).natAbs <
      (∑ j ∈ G, A l j * term B (x j)).natAbs := by
  refine dyadic_separation hB (le_max_left _ _) hi L G (A l) x ?_ hl hg hne
  have ha := rowNorm_le_height A (fun _ => 0) l
  simp only [rowNorm, Int.natAbs_zero, zero_add] at ha
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
    (fun _ _ _ => Nat.zero_le _)).trans ha

/-- High coordinates selected by the mask come from y, all others from x. -/
def splice {α : Type} (I : Mask k) (x y : Fin k → α) : Fin k → α :=
  fun i => if I i then y i else x i

def low (I : Mask k) (x : Point k) : Point k := splice I x (fun _ => 0)

def high (I : Mask k) (x : Point k) : Point k := splice I (fun _ => 0) x

def Above (I : Mask k) (t : ℕ) (y : Point k) : Prop := ∀ i, I i = true → t ≤ y i

theorem band_split {v : ℕ → ℕ} (hv : Monotone v) (x : Point k) :
    ∃ (j : Fin (k + 1)) (I : Mask k),
      (∀ i, low I x i ≤ v j.val) ∧ Above I (v (j.val + 1) + 1) x := by
  obtain ⟨j, hj⟩ := empty_band v hv x
  refine ⟨j, fun i => decide (v j.val < x i), ?_, ?_⟩
  · intro i
    simp only [low, splice, decide_eq_true_eq]
    split <;> omega
  · intro i hi
    exact (hj i).resolve_left (not_le_of_gt (of_decide_eq_true hi))

theorem linear_splice (B : ℕ) (a : Row k) (I : Mask k) (x y : Point k) :
    linear B a (splice I x y) = linear B a (low I x) + linear B a (high I y) := by
  unfold linear
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : I i <;> simp [low, high, splice, h]

theorem linear_split (B : ℕ) (a : Row k) (I : Mask k) (x : Point k) :
    linear B a x = linear B a (low I x) + linear B a (high I x) := by
  have h : splice I x x = x := by funext i; simp [splice]
  rw [← linear_splice, h]

theorem high_dvd (B : ℕ) (a : Row k) {I : Mask k} {t : ℕ} {y : Point k}
    (hy : Above I (t + 1) y) : (B : ℤ) ^ t ∣ linear B a (high I y) := by
  apply Finset.dvd_sum
  intro i _
  by_cases hi : I i = true
  · simp only [high, splice, hi, if_true, term]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_of_succ_le (hy i hi))) _) _
  · simp [high, splice, hi]

/-- Every row gets the same mask and divisor. The effective width allows any
upper bound on the row norms. -/
theorem common_cut {B H : ℕ} (hB : 2 ≤ B) {A : Fin r → Row k} {c : Row r}
    (hH : ∀ l, rowNorm (A l) (c l) ≤ H) (x : Point k) :
    ∃ (j : Fin (k + 1)) (I : Mask k),
      (∀ i, low I x i ≤ j.val * width H k) ∧
      Above I ((j.val + 1) * width H k + 1) x ∧
      ∀ l, (c l + linear B (A l) (low I x)).natAbs < B ^ ((j.val + 1) * width H k) ∧
        (B : ℤ) ^ ((j.val + 1) * width H k) ∣ linear B (A l) (high I x) := by
  obtain ⟨j, I, hlo, hhi⟩ := band_split (v := fun n => n * width H k)
    (fun _ _ h => Nat.mul_le_mul_right _ h) x
  exact ⟨j, I, hlo, hhi, fun l => ⟨low_bound hB (hH l) j hlo, high_dvd B (A l) hhi⟩⟩

/-- All high sums vanish on a solution of a system of equations. Resetting
those coordinates to zero gives a second solution bounded by k times D. -/
theorem finite_witness {B H : ℕ} (hB : 2 ≤ B) {A : Fin r → Row k} {c : Row r}
    (hH : ∀ l, rowNorm (A l) (c l) ≤ H) (x : Point k)
    (hx : ∀ l, c l + linear B (A l) x = 0) :
    ∃ I : Mask k, (∀ i, low I x i ≤ k * width H k) ∧
      ∀ l, linear B (A l) (high I x) = 0 ∧ c l + linear B (A l) (low I x) = 0 := by
  obtain ⟨j, I, hlo, _, hcut⟩ := common_cut hB hH x
  refine ⟨I, fun i => (hlo i).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)), ?_⟩
  intro l
  obtain ⟨hsmall, hdvd⟩ := hcut l
  have heq := hx l
  rw [linear_split B (A l) I x, ← add_assoc] at heq
  have hneg : linear B (A l) (high I x) = -(c l + linear B (A l) (low I x)) := by omega
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
    rw [hneg, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast]
    exact hsmall)
  exact ⟨hzero, by omega⟩

/-- An executable decision procedure for the all-restricted equation problem. -/
def decideEquations (B : ℕ) (A : Fin r → Row k) (c : Row r) : Bool :=
  decide (∃ x : Fin k → Fin (k * width (height A c) k + 1),
    ∀ l, c l + linear B (A l) (fun i => (x i).val) = 0)

theorem decideEquations_correct {B : ℕ} (hB : 2 ≤ B) (A : Fin r → Row k) (c : Row r) :
    decideEquations B A c = true ↔ ∃ x : Point k, ∀ l, c l + linear B (A l) x = 0 := by
  unfold decideEquations
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => (x i).val, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨I, hlo, heq⟩ := finite_witness hB (rowNorm_le_height A c) x hx
    exact ⟨fun i => ⟨low I x i, Nat.lt_succ_of_le (hlo i)⟩, fun l => (heq l).2⟩

section Tables

variable {σ τ : Type}

/-- An entry stores the first lower bound with no realization. None means
unbounded. This encodes the paper's maximum plus one, including zero for an
empty pattern. -/
def allowed (entry : Option ℕ) (t : ℕ) : Bool :=
  match entry with
  | none => true
  | some stop => decide (t < stop)

private theorem initial_segment (P : ℕ → Prop)
    (h : ∀ {s t}, s ≤ t → P t → P s) :
    ∃ e : Option ℕ, ∀ t, allowed e t = true ↔ P t := by
  classical
  by_cases hb : ∃ t, ¬ P t
  · refine ⟨some (Nat.find hb), fun t => ?_⟩
    rw [allowed, decide_eq_true_iff]
    exact ⟨fun ht => not_not.mp (Nat.find_min hb ht),
      fun ht => lt_of_not_ge fun hge => Nat.find_spec hb (h hge ht)⟩
  · exact ⟨none, fun t => ⟨fun _ => not_not.mp fun ht => hb ⟨t, ht⟩, fun _ => rfl⟩⟩

abbrev Entries (k : ℕ) (σ : Type) := Mask k → σ → Option ℕ

/-- All rows and all tags in one high pattern must have the same witness. -/
def Valid (summarize : Mask k → Point k → σ) (T : Entries k σ) : Prop :=
  ∀ I p t, allowed (T I p) t = true ↔
    ∃ y : Point k, Above I t y ∧ summarize I y = p

/-- Existence only. Uniform computation of the entries is not assumed. -/
theorem exists_table (summarize : Mask k → Point k → σ) :
    ∃ T : Entries k σ, Valid summarize T := by
  have h (I : Mask k) (p : σ) : ∃ e, ∀ t, allowed e t = true ↔
      ∃ y : Point k, Above I t y ∧ summarize I y = p := by
    apply initial_segment (fun t => ∃ y : Point k, Above I t y ∧ summarize I y = p)
    rintro s t hst ⟨y, hy, hp⟩
    exact ⟨y, fun i hi => hst.trans (hy i hi), hp⟩
  choose T hT using h
  exact ⟨T, hT⟩

/-- The finite query phase. It only uses the table, candidate low coordinates
and the rule for combining low data with a high pattern. -/
def search [Fintype σ] (T : Entries k σ) (v : ℕ → ℕ)
    (merge : Mask k → Point k → σ → τ) (accept : τ → Bool) : Bool :=
  decide (∃ (j : Fin (k + 1)) (I : Mask k) (x : Fin k → Fin (v j.val + 1)) (p : σ),
    allowed (T I p) (v (j.val + 1) + 1) = true ∧
    accept (merge I (fun i => (x i).val) p) = true)

/-- The abstract table argument works with any monotone scale, including
geometric bands. Its only arithmetic premise is the rule across a gap. -/
theorem search_correct [Fintype σ] {summarize : Mask k → Point k → σ}
    {T : Entries k σ} (hT : Valid summarize T) {v : ℕ → ℕ} (hv : Monotone v)
    {merge : Mask k → Point k → σ → τ} {test : Point k → τ}
    (hmerge : ∀ (j : Fin (k + 1)) (I : Mask k) (x y : Point k),
      (∀ i, x i ≤ v j.val) → Above I (v (j.val + 1) + 1) y →
      test (splice I x y) = merge I x (summarize I y))
    (accept : τ → Bool) :
    search T v merge accept = true ↔ ∃ z, accept (test z) = true := by
  unfold search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, I, x, p, ht, ha⟩
    obtain ⟨y, hy, rfl⟩ := (hT I p _).mp ht
    refine ⟨splice I (fun i => (x i).val) y, ?_⟩
    rw [hmerge j I _ y (fun i => Nat.le_of_lt_succ (x i).isLt) hy]
    exact ha
  · rintro ⟨z, hz⟩
    obtain ⟨j, I, hlo, hhi⟩ := band_split hv z
    have hid : splice I (low I z) z = z := by
      funext i
      cases hi : I i <;> simp [splice, low, hi]
    refine ⟨j, I, fun i => ⟨low I z i, Nat.lt_succ_of_le (hlo i)⟩, summarize I z,
      (hT I _ _).mpr ⟨z, hhi, rfl⟩, ?_⟩
    change accept (merge I (low I z) (summarize I z)) = true
    rw [← hmerge j I _ z hlo hhi, hid, hz]

end Tables

section Observations

variable {q : ℕ} {γ : Type}

/-- Sign viewed as comparison to zero and a canonical residue. -/
def observe (hq : 0 < q) (z : ℤ) : Ordering × Fin q :=
  (compare z 0, ⟨(z % (q : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne')).mpr
      (Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hq))⟩)

def combine (hq : 0 < q) (lo : ℤ) (hi : Ordering × Fin q) : Ordering × Fin q :=
  (if hi.1 = .eq then compare lo 0 else hi.1, (observe hq (lo + hi.2.val)).2)

/-- A nonzero high sign wins. A zero high sign leaves the low sign unchanged.
The residue is computed by addition in both cases. -/
theorem observe_add (hq : 0 < q) {lo hi : ℤ}
    (h : hi ≠ 0 → lo.natAbs < hi.natAbs) :
    observe hq (lo + hi) = combine hq lo (observe hq hi) := by
  apply Prod.ext
  · change compare (lo + hi) 0 = if compare hi 0 = .eq then compare lo 0 else compare hi 0
    rcases lt_trichotomy hi 0 with hn | hz | hp
    · specialize h hn.ne
      rw [Int.compare_eq_lt.mpr hn, Int.compare_eq_lt.mpr (show lo + hi < 0 by omega)]
      rfl
    · subst hi
      simp
    · specialize h hp.ne'
      rw [Int.compare_eq_gt.mpr hp, Int.compare_eq_gt.mpr (show 0 < lo + hi by omega)]
      rfl
  · apply Fin.ext
    change ((lo + hi) % (q : ℤ)).toNat =
      ((lo + ((hi % (q : ℤ)).toNat : ℤ)) % (q : ℤ)).toNat
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hq).ne'),
      Int.add_emod_emod]

/-- Row observations together with all unary tags. -/
abbrev Pattern (k r q : ℕ) (γ : Type) :=
  (Fin r → Ordering × Fin q) × (Fin k → γ)

def test (B : ℕ) (A : Fin r → Row k) (c : Row r) (hq : 0 < q)
    (tag : Fin k → ℕ → γ) (x : Point k) : Pattern k r q γ :=
  (fun l => observe hq (c l + linear B (A l) x), fun i => tag i (x i))

/-- The table key is independent of c. Tags on omitted coordinates are
evaluated at zero and ignored when combining. -/
def summarize (B : ℕ) (A : Fin r → Row k) (hq : 0 < q) (tag : Fin k → ℕ → γ)
    (I : Mask k) (y : Point k) : Pattern k r q γ :=
  (fun l => observe hq (linear B (A l) (high I y)), fun i => tag i (high I y i))

def merge (B : ℕ) (A : Fin r → Row k) (c : Row r) (hq : 0 < q) (tag : Fin k → ℕ → γ)
    (I : Mask k) (x : Point k) (p : Pattern k r q γ) : Pattern k r q γ :=
  (fun l => combine hq (c l + linear B (A l) (low I x)) (p.1 l),
   splice I (fun i => tag i (x i)) p.2)

theorem merge_correct {B H : ℕ} (hB : 2 ≤ B) {A : Fin r → Row k} {c : Row r}
    (hH : ∀ l, rowNorm (A l) (c l) ≤ H) (hq : 0 < q) (tag : Fin k → ℕ → γ)
    (j : Fin (k + 1)) (I : Mask k) (x y : Point k)
    (hx : ∀ i, x i ≤ j.val * width H k)
    (hy : Above I ((j.val + 1) * width H k + 1) y) :
    test B A c hq tag (splice I x y) = merge B A c hq tag I x (summarize B A hq tag I y) := by
  apply Prod.ext
  · funext l
    simp only [test, merge, summarize, linear_splice, ← add_assoc]
    apply observe_add
    intro hn
    have hl (i) : low I x i ≤ j.val * width H k := by
      cases hi : I i <;> simp [low, splice, hi, hx]
    have hd := Int.natAbs_dvd_natAbs.mpr (high_dvd B (A l) hy)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact (low_bound hB (hH l) j hl).trans_le (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
  · funext i
    cases hi : I i <;> simp [test, merge, summarize, high, splice, hi]

/-- For fixed B, coefficients, modulus and tags, the same finite table
decides every input vector c and every Boolean combination of observations. -/
theorem fixed_table [Fintype γ] {B : ℕ} (hB : 2 ≤ B) (A : Fin r → Row k)
    (hq : 0 < q) (tag : Fin k → ℕ → γ) :
    ∃ T : Entries k (Pattern k r q γ), Valid (summarize B A hq tag) T ∧
      ∀ (c : Row r) (accept : Pattern k r q γ → Bool),
      search T (fun j => j * width (height A c) k) (merge B A c hq tag) accept = true ↔
        ∃ x, accept (test B A c hq tag x) = true := by
  obtain ⟨T, hT⟩ := exists_table (summarize B A hq tag)
  refine ⟨T, hT, fun c accept => ?_⟩
  exact search_correct hT (fun _ _ h => Nat.mul_le_mul_right _ h)
    (merge_correct hB (rowNorm_le_height A c) hq tag) accept

end Observations

/-- Exact number of table entries, independent of the constants in the rows. -/
theorem entry_count (k r q : ℕ) (γ : Type) [Fintype γ] :
    Fintype.card (Mask k × Pattern k r q γ) =
      2 ^ k * ((3 * q) ^ r * Fintype.card γ ^ k) := by
  simp only [Mask, Pattern, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_bool,
    Fintype.card_fin, show Fintype.card Ordering = 3 by decide]

/-- At each band the number of low tuples is bounded by a polynomial in
the binary length of H, for fixed k. This counts assignments only. -/
theorem candidate_count (H : ℕ) (j : Fin (k + 1)) :
    Fintype.card (Fin k → Fin (j.val * width H k + 1)) ≤
      (k * (2 * (1 + H.size + (k + 2).size)) + 1) ^ k := by
  rw [Fintype.card_pi_const, Fintype.card_fin]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _
    (Nat.le_of_lt_succ j.isLt))) k

/-- The arithmetic at a candidate uses sequence values and row totals
whose magnitudes have bit length linear in the cutoff for a fixed base. -/
theorem term_bits (B n : ℕ) : (term B n).natAbs.size ≤ n + B.size * n := by
  apply Nat.size_le.mpr
  rw [term, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    pow_add, pow_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.lt_size_self B).le n))
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (Nat.pow_pos (by decide))))

theorem low_bits {B H : ℕ} (hB : 2 ≤ B) {a : Row k} {c : ℤ}
    (hn : rowNorm a c ≤ H) (j : Fin (k + 1)) {x : Point k}
    (hx : ∀ i, x i ≤ j.val * width H k) :
    (c + linear B a x).natAbs.size ≤ B.size * ((k + 1) * width H k) := by
  apply Nat.size_le.mpr
  rw [pow_mul]
  apply (low_bound hB hn j hx).trans_le
  exact (Nat.pow_le_pow_right (by omega : 0 < B) (Nat.mul_le_mul_right _
    (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))).trans
      (Nat.pow_le_pow_left (Nat.lt_size_self B).le _)

/-- Total binary lengths of the indices and of the corresponding restricted
values in the certificate. Delimiters and the machine model are separate. -/
theorem certificate_bits {B H : ℕ} (hB : 2 ≤ B) {A : Fin r → Row k} {c : Row r}
    (hH : ∀ l, rowNorm (A l) (c l) ≤ H) (x : Point k)
    (hx : ∀ l, c l + linear B (A l) x = 0) :
    ∃ y : Point k, (∀ l, c l + linear B (A l) y = 0) ∧
      (∑ i, (y i).size) ≤ k * (k * width H k).size ∧
      (∑ i, (term B (y i)).natAbs.size) ≤
        k * (k * width H k + B.size * (k * width H k)) := by
  obtain ⟨I, hlo, heq⟩ := finite_witness hB hH x hx
  refine ⟨low I x, fun l => (heq l).2, ?_, ?_⟩
  · simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (low I x i).size)
      (k * width H k).size (fun i _ => Nat.size_le_size (hlo i))
  · simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i => (term B (low I x i)).natAbs.size) (k * width H k + B.size * (k * width H k))
      (fun i _ => (term_bits B _).trans
        (Nat.add_le_add (hlo i) (Nat.mul_le_mul_left _ (hlo i))))

private theorem value_step {B : ℕ} (hB : 2 ≤ B) (i : ℕ) :
    B * (i * B ^ i) < (i + 1) * B ^ (i + 1) := by
  rw [mul_comm B, mul_assoc, ← pow_succ]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) (Nat.pow_pos (by omega))

theorem value_strictMono {B : ℕ} (hB : 2 ≤ B) :
    StrictMono (fun n : ℕ => n * B ^ n) :=
  strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < B)) (value_step hB i)

/-- Elimination of a negative membership literal over the naturals. -/
theorem not_mem_iff {B : ℕ} (hB : 2 ≤ B) (x : ℕ) :
    (¬ ∃ n : ℕ, x = n * B ^ n) ↔
      (0 < x ∧ x < B) ∨ ∃ i j : ℕ,
        0 < i * B ^ i ∧ i * B ^ i < x ∧ x < j * B ^ j ∧ j * B ^ j ≤ 2 * B * (i * B ^ i) := by
  let u := fun n : ℕ => n * B ^ n
  have hb : 0 < B := by omega
  have hzero : u 0 = 0 := by simp [u]
  have hone : u 1 = B := by simp [u]
  have step (i : ℕ) : B * u i < u (i + 1) := value_step hB i
  have mono : StrictMono u := value_strictMono hB
  have skip (i : ℕ) : 2 * B * u i < u (i + 2) := by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul hB (step i).le) (step (i + 1))
  have adjacent (i : ℕ) (hi : 0 < i) : u (i + 1) ≤ 2 * B * u i := by
    unfold u
    rw [mul_assoc 2, mul_comm B, mul_assoc i, ← pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  change (¬ ∃ n, x = u n) ↔
    (0 < x ∧ x < B) ∨ ∃ i j, 0 < u i ∧ u i < x ∧ x < u j ∧ u j ≤ 2 * B * u i
  constructor
  · intro hn
    have ne (n) : x ≠ u n := fun h => hn ⟨n, h⟩
    by_cases hsmall : x < B
    · exact Or.inl ⟨by have := ne 0; omega, hsmall⟩
    right
    have unbounded : ∃ n, x < u n :=
      ⟨x + 1, Nat.le_mul_of_pos_right (x + 1) (Nat.pow_pos hb)⟩
    have above := Nat.find_spec unbounded
    have first : 1 < Nat.find unbounded := mono.lt_iff_lt.mp (by omega)
    let i := Nat.find unbounded - 1
    have hi : 0 < i := by unfold i; omega
    have hsucc : i + 1 = Nat.find unbounded := by unfold i; omega
    have prev : u i ≤ x := le_of_not_gt (Nat.find_min unbounded (show i < _ by omega))
    exact ⟨i, i + 1, hzero ▸ mono hi, lt_of_le_of_ne prev (ne i).symm,
      hsucc.symm ▸ above, adjacent i hi⟩
  · rintro h ⟨n, rfl⟩
    rcases h with ⟨hpos, hsmall⟩ | ⟨i, j, _, hlo, hhi, hab⟩
    · have hp := mono.lt_iff_lt.mp (show u 0 < u n by omega)
      have hs := mono.lt_iff_lt.mp (show u n < u 1 by omega)
      omega
    · have hil := mono.lt_iff_lt.mp hlo
      have hnj := mono.lt_iff_lt.mp hhi
      exact (skip i).not_ge ((mono.monotone (show i + 2 ≤ j by omega)).trans hab)

/-! ## Exact Cover and zero-one rows -/

def incidence (S : Fin r → Mask k) (l : Fin r) (i : Fin k) : ℤ :=
  if S l i then 1 else 0

def ExactCover (S : Fin r → Mask k) : Prop :=
  ∃ chosen : Mask k, ∀ l, ∃! i, S l i = true ∧ chosen i = true

private def contribution (B : ℕ) (s : Mask k) (x : Point k) (i : Fin k) : ℕ :=
  if s i then x i * B ^ x i else 0

private theorem incidence_eq (B : ℕ) (S : Fin r → Mask k) (x : Point k) (l : Fin r) :
    -(B : ℤ) + linear B (incidence S l) x = 0 ↔
      ∑ i, contribution B (S l) x i = B := by
  have he : linear B (incidence S l) x = ((∑ i, contribution B (S l) x i : ℕ) : ℤ) := by
    rw [linear, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : S l i <;> simp [incidence, contribution, term, hi]
  rw [he, neg_add_eq_zero, Int.natCast_inj, eq_comm]

private theorem index_le_one {B : ℕ} (hB : 2 ≤ B) {s : Mask k} {x : Point k}
    (hs : ∑ i, contribution B s x i = B) (i : Fin k) (hi : s i = true) :
    x i ≤ 1 := by
  have hle : contribution B s x i ≤ B := by
    exact (Finset.single_le_sum (f := contribution B s x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hs
  apply (value_strictMono hB).le_iff_le.mp
  simpa [contribution, hi] using hle

/-- A column that meets at least one row has only two possible values. -/
theorem incidence_forces {B : ℕ} (hB : 2 ≤ B) {S : Fin r → Mask k} {x : Point k}
    (hx : ∀ l, -(B : ℤ) + linear B (incidence S l) x = 0)
    {l : Fin r} {i : Fin k} (hi : S l i = true) :
    term B (x i) = 0 ∨ term B (x i) = (B : ℤ) := by
  have h := index_le_one hB ((incidence_eq B S x l).mp (hx l)) i hi
  rcases (show x i = 0 ∨ x i = 1 by omega) with hz | ho
  · simp [hz]
  · simp [term, ho]

private theorem row_choice {B : ℕ} (hB : 2 ≤ B) {s : Mask k} {x : Point k}
    (hs : ∑ i, contribution B s x i = B) :
    ∃! i, s i = true ∧ x i = 1 := by
  have pos : 0 < ∑ i, contribution B s x i := by omega
  obtain ⟨i, hi, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
  have hsi : s i = true := by
    by_contra hn
    simp [contribution, hn] at hpos
  have hxi : x i = 1 := by
    have := index_le_one hB hs i hsi
    by_contra hn
    have hz : x i = 0 := by omega
    simp [contribution, hz, hsi] at hpos
  refine ⟨i, ⟨hsi, hxi⟩, ?_⟩
  rintro j ⟨hsj, hxj⟩
  by_contra hji
  have he := Finset.add_sum_erase Finset.univ (contribution B s x) hi
  have hci : contribution B s x i = B := by simp [contribution, hsi, hxi]
  rw [hs, hci] at he
  have hz : ∑ u ∈ Finset.univ.erase i, contribution B s x u = 0 := by omega
  have hj := Finset.sum_eq_zero_iff.mp hz j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  simp [contribution, hsj, hxj] at hj
  omega

/-- Exact Cover reduces to restricted equations with the same target B in
every row. Isolated columns may always be left unchosen. -/
theorem exactCover_iff {B : ℕ} (hB : 2 ≤ B) (S : Fin r → Mask k) :
    ExactCover S ↔ decideEquations B (incidence S) (fun _ => -(B : ℤ)) = true := by
  rw [decideEquations_correct hB]
  constructor
  · rintro ⟨chosen, h⟩
    let x : Point k := fun i => if chosen i then 1 else 0
    refine ⟨x, fun l => (incidence_eq B S x l).mpr ?_⟩
    obtain ⟨i, ⟨hi, hci⟩, hu⟩ := h l
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [contribution, x, hi, hci]
    · intro j _ hji
      by_cases hj : S l j = true
      · have hc : chosen j ≠ true := fun hch => hji (hu j ⟨hj, hch⟩)
        simp [contribution, x, hc]
      · simp [contribution, hj]
  · rintro ⟨x, hx⟩
    refine ⟨fun i => decide (x i = 1), fun l => ?_⟩
    simp only [decide_eq_true_eq]
    exact row_choice hB ((incidence_eq B S x l).mp (hx l))

end FixedQuery.Table
