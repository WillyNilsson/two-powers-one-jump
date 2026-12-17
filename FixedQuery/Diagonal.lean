import FixedQuery.First

/-! A diagonal argument for any fixed deterministic time convention. The simulator
returns the observed output bit if it appears within the budget. The model
independent argument below quantifies over all such functions, using no oracle.
Arithmetic representation of an emission relation is an additional obligation. -/
namespace FixedQuery.First

def bits (b : ℕ) := max 1 b.size

def allowance (f : ℕ → ℕ) (b : ℕ) := bits b * (1 + f (bits b))

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f (bits 0)
  | n+1 => max (peak f n) (f (bits (n+1)))

theorem peak_bound {b a : ℕ} (f : ℕ → ℕ) (h : b ≤ a) : f (bits b) ≤ peak f a := by
  induction a with
  | zero =>
    have : b = 0 := by omega
    subst b
    exact Nat.le_refl _
  | succ a ih =>
    rw [peak]
    by_cases he : b = a+1
    · subst b
      exact le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (le_max_left _ _)

/-- The next input is chosen after seeing the anchor of the current event. -/
def advance (f : ℕ → ℕ) (a : ℕ) := 1 + max a (2 ^ peak f a)

theorem advance_gt (f : ℕ → ℕ) (a : ℕ) : a < advance f a := by
  unfold advance
  omega

theorem large_after (f : ℕ → ℕ) {b a y : ℕ}
    (h : b ≤ a) (hy : advance f a ≤ y) : f (bits b) < y.size := by
  apply Nat.lt_of_le_of_lt (peak_bound f h)
  apply Nat.lt_size.mpr
  unfold advance at hy
  omega

abbrev Simulator := ℕ → ℕ → ℕ → Option Bool

def flipOutput : Option Bool → Bool
  | none => false
  | some bit => !bit

/-- A trace names raw tuples and states exactly which ones are valid.
The only arithmetic lower bound is the one supplied by the single-fold encoder. -/
structure Trace {α : Type} (S : System α) where
  row : ℕ → α
  input : ℕ → ℕ
  cover : ∀ x, S.valid x ↔ ∃ i, row i = x
  floor : ∀ i, input i ≤ S.anchor (row i)
  advanceInput : ∀ i, S.anchor (row i) < input (i+1)

namespace Trace

variable {α : Type} {S : System α} (e : Trace S)
include e

theorem valid (i : ℕ) : S.valid (e.row i) := (e.cover _).mpr ⟨i,rfl⟩

theorem input_strict (i : ℕ) : e.input i < e.input (i+1) :=
  Nat.lt_of_le_of_lt (e.floor i) (e.advanceInput i)

theorem input_floor (i : ℕ) : i ≤ e.input i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (e.input_strict i)

theorem earlier {i j : ℕ} (h : i < j) : S.anchor (e.row i) < e.input j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : i = j
    · subst j
      exact e.advanceInput i
    exact Nat.lt_trans (ih (by omega)) (e.input_strict j)

theorem increasing {i j : ℕ} (h : i < j) :
    S.anchor (e.row i) < S.anchor (e.row j) :=
  Nat.lt_of_lt_of_le (e.earlier h) (e.floor j)

theorem separated : S.Separated := by
  intro x y hx hy he
  obtain ⟨i,rfl⟩ := (e.cover x).mp hx
  obtain ⟨j,rfl⟩ := (e.cover y).mp hy
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (Nat.ne_of_lt (e.increasing h) he).elim
  · rw [h]
  · exact (Nat.ne_of_lt (e.increasing h) he.symm).elim

theorem cofinal : S.Cofinal :=
  fun b => ⟨e.row b,e.valid b,Nat.le_trans (e.input_floor b) (e.floor b)⟩

theorem stage_first (i : ℕ) : S.Least (e.input i) (e.row i) := by
  refine ⟨⟨e.valid i,e.floor i⟩,?_⟩
  rintro y ⟨hy,hb⟩
  obtain ⟨j,rfl⟩ := (e.cover y).mp hy
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact Nat.le_of_lt (e.increasing h)
  · rw [h]
  · exact (Nat.not_lt_of_ge hb (e.earlier h)).elim

theorem stage_answer (i : ℕ) (j : Bool) :
    (∃ x, S.Guards j (e.input i) x) ↔ S.tag (e.row i) = j := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨ht,hx⟩ := (S.guards_iff e.separated _ _ _).mp hw
    rw [← S.least_unique e.separated hx (e.stage_first i)]
    exact ht
  · exact fun h => ⟨_, (S.guards_iff e.separated _ _ _).mpr ⟨h,e.stage_first i⟩⟩

/-- Every input has exactly one winning bit and raw leading tuple.
No finiteness assumption and no minimality oracle are needed. -/
theorem unique_decision (b : ℕ) : ∃! p : Bool × α, S.Guards p.1 b p.2 :=
  S.both_answers e.separated e.cofinal b

theorem unique_next (b : ℕ) : ∃! p : α × α,
    S.Least b p.1 ∧ S.Least (S.anchor p.1 + 1) p.2 := by
  obtain ⟨x,hx⟩ := S.least_of_exists (e.cofinal b)
  obtain ⟨y,hy⟩ := S.least_of_exists (e.cofinal (S.anchor x + 1))
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  have he : z = x := S.least_unique e.separated hz hx
  subst z
  exact Prod.ext rfl (S.least_unique e.separated hw hy)

theorem every_next_is_large (f : ℕ → ℕ)
    (hg : ∀ i, e.input (i+1) = advance f (S.anchor (e.row i)))
    {b : ℕ} {x y : α} (hx : S.Least b x) (hy : S.Least (S.anchor x + 1) y) :
    f (bits b) < (S.anchor y).size := by
  obtain ⟨i,rfl⟩ := (e.cover x).mp hx.1.1
  obtain ⟨j,rfl⟩ := (e.cover y).mp hy.1.1
  have hij : i < j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact h
    · subst j
      exact False.elim (Nat.not_succ_le_self _ hy.1.2)
    · exact (Nat.not_lt_of_ge (Nat.le_of_succ_le hy.1.2) (e.increasing h)).elim
  apply large_after f hx.1.2
  rw [← hg i]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h|h
  · subst j
    exact e.floor _
  · exact Nat.le_trans (e.floor _) (Nat.le_of_lt (e.increasing h))

/-- The diagonal consequence holds at arbitrarily large numeric inputs, even
for any proposed constant multiplier of the time bound. -/
theorem counterstage (sim : Simulator) (f schedule : ℕ → ℕ)
    (often : ∀ k n, ∃ i, n ≤ i ∧ schedule i = k)
    (chosen : ∀ i, S.tag (e.row i) =
      flipOutput (sim (schedule i) (e.input i) (allowance f (e.input i))))
    (k c n : ℕ) :
    ∃ b, n ≤ b ∧ c * (1 + f (bits b)) ≤ allowance f b ∧
      ∀ bit, sim k b (allowance f b) = some bit →
        ((∃ x, S.Guards true b x) ↔ bit = false) := by
  obtain ⟨i,hi,hk⟩ := often k (max n (2^c))
  have hi' := e.input_floor i
  have hc : c < (e.input i).size := Nat.lt_size.mpr (by omega)
  refine ⟨e.input i,by omega,Nat.mul_le_mul_right _ (show c ≤ bits (e.input i) by
    unfold bits
    omega),fun bit h => ?_⟩
  rw [e.stage_answer,chosen i,hk,h]
  cases bit <;> decide

end Trace
end FixedQuery.First
