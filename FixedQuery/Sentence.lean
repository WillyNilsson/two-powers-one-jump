import FixedQuery.FixedDecider
import FixedQuery.SentenceAtom

/-!
# Natural codes for formulas with an arbitrary finite nesting depth

The environment is a stack of naturals read by repeated unpairing. An
existential binder puts a new entry at the head. All codes have semantics,
including zero (false) and unused tags (the range predicate). Subformula
codes are strictly smaller than the parent, including both branches of a
conjunction. The translation preserves every environment, so one fixed
code has a computable satisfaction predicate on all stack codes.
-/

namespace FixedQuery.Tarski
open Eliminate

/-- The extra successor reserves zero and ensures every descent is strict. -/
def sat (B z x : ℕ) : Prop :=
  match z with
  | 0 => False
  | k+1 =>
    let t := k.unpair.1
    let d := k.unpair.2
    if t = 4 then ¬ sat B d x
    else if t = 5 then sat B d.unpair.1 x ∧ sat B d.unpair.2 x
    else if t = 6 then ∃ y, sat B d (Nat.pair y x)
    else atom B t d x
termination_by z
decreasing_by
  all_goals
    have := Nat.unpair_right_le k
    have := Nat.unpair_left_le k.unpair.2
    have := Nat.unpair_right_le k.unpair.2
    omega

theorem sat_zero (B x : ℕ) : ¬ sat B 0 x := by rw [sat]; exact id

theorem sat_succ (B k x : ℕ) :
    sat B (k+1) x ↔
      if k.unpair.1 = 4 then ¬ sat B k.unpair.2 x
      else if k.unpair.1 = 5 then sat B k.unpair.2.unpair.1 x ∧ sat B k.unpair.2.unpair.2 x
      else if k.unpair.1 = 6 then ∃ y, sat B k.unpair.2 (Nat.pair y x)
      else atom B k.unpair.1 k.unpair.2 x := by
  rw [sat]

variable {A : Type}

private abbrev Formula (A : Type) := Query Unit Empty A Empty
private abbrev Value (A : Type) := Term Unit A Empty

private def order (a b : Value A) : Formula A := .pos (.add b (.scale (-1) a))

private def equal (a b : Value A) : Formula A := .conj (order a b) (order b a)

private def atomic (t d : ℕ) (r : ℕ → A) : Formula A :=
  let a := r d.unpair.1
  let b := r d.unpair.2.unpair.1
  let c := r d.unpair.2.unpair.2
  if t = 0 then equal (.add (.var a) (.var b)) (.var c)
  else if t = 1 then order (.var a) (.var b)
  else if t = 2 then equal (.var a) (.lit d.unpair.2)
  else .range () (.var a)

private theorem order_sat (B : ℕ) (u : A → ℤ) (a b : Value A) :
    (order a b).sat (Front.seq B) Empty.elim u Empty.elim ↔
      a.eval (Front.seq B) u Empty.elim ≤ b.eval (Front.seq B) u Empty.elim := by
  simp only [order, Query.sat, Term.eval, neg_one_mul]
  omega

private theorem equal_sat (B : ℕ) (u : A → ℤ) (a b : Value A) :
    (equal a b).sat (Front.seq B) Empty.elim u Empty.elim ↔
      a.eval (Front.seq B) u Empty.elim = b.eval (Front.seq B) u Empty.elim := by
  rw [equal, Query.sat, order_sat, order_sat]
  exact le_antisymm_iff.symm

private theorem atomic_sat (B t d x : ℕ) (r : ℕ → A) (u : A → ℤ)
    (hu : ∀ i, u (r i) = (lookup x i : ℤ)) :
    (atomic t d r).sat (Front.seq B) Empty.elim u Empty.elim ↔ atom B t d x := by
  unfold atomic atom
  split
  · simp [equal_sat,Term.eval,hu]
    omega
  · split
    · simp [order_sat,Term.eval,hu]
    · split
      · simp [equal_sat,Term.eval,hu]
      · simp only [Query.sat,Term.eval,hu,Front.seq,Numerical.rangeB,Int.natCast_inj,
          Int.natCast_nonneg,true_and]

/-- The binder interprets index zero as the fresh variable. All older
indices refer to the variables prescribed by the previous renaming. -/
def lift (r : ℕ → A) : ℕ → Option A
  | 0 => none
  | i+1 => some (r i)

private theorem lift_spec (x y : ℕ) (r : ℕ → A) (u : A → ℤ)
    (hu : ∀ i, u (r i) = (lookup x i : ℤ)) :
    ∀ i, push (y : ℤ) u (lift r i) = (lookup (Nat.pair y x) i : ℤ) := by
  rintro (_|i)
  · rw [lookup_pair_zero]; rfl
  · rw [lookup_pair_succ]; exact hu i

/-- Decode syntax independently of the recurrence base. -/
def translate (z : ℕ) {A : Type} (r : ℕ → A) : Query Unit Empty A Empty :=
  match z with
  | 0 => .pos (.lit (-1))
  | k+1 =>
    let t := k.unpair.1
    let d := k.unpair.2
    if t = 4 then .neg (translate d r)
    else if t = 5 then .conj (translate d.unpair.1 r) (translate d.unpair.2 r)
    else if t = 6 then .value (translate d (lift r))
    else atomic t d r
termination_by z
decreasing_by
  all_goals
    have := Nat.unpair_right_le k
    have := Nat.unpair_left_le k.unpair.2
    have := Nat.unpair_right_le k.unpair.2
    omega

theorem translate_sat (B z x : ℕ) (r : ℕ → A) (u : A → ℤ)
    (hu : ∀ i, u (r i) = (lookup x i : ℤ)) :
    (translate z r).sat (Front.seq B) Empty.elim u Empty.elim ↔ sat B z x := by
  induction z using Nat.strong_induction_on generalizing A x with
  | ind z ih =>
    cases z with
    | zero => simp [translate, Query.sat, Term.eval, sat]
    | succ k =>
      have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have a := (Nat.unpair_left_le _).trans_lt d
      have b := (Nat.unpair_right_le _).trans_lt d
      rw [translate, sat_succ]
      split
      · rw [Query.sat, ih _ d x r u hu]
      · split
        · rw [Query.sat, ih _ a x r u hu, ih _ b x r u hu]
        · split
          · rw [Query.sat]
            exact exists_congr fun y => ih _ d _ _ _ (lift_spec x y r u hu)
          · exact atomic_sat B _ _ x r u hu

theorem sat_fixed (B : ℕ) (hB : 2 ≤ B) (z : ℕ) : ComputablePred (sat B z) := by
  have coord (i : ℕ) : Computable (fun x => lookup x i) :=
    lookup_comp.comp Computable.id (Computable.const i)
  apply (Front.fixed_query (u := lookup) 0 hB (g := Empty.elim) (fun a => nomatch a)
    coord (translate z id)).of_eq
  exact fun x => translate_sat B z x id (fun i => (lookup x i : ℤ)) (fun _ => rfl)

end FixedQuery.Tarski
