import FixedQuery.Numerical
import FixedQuery.Rows

/-!
# Effective reading and testing of raw numerical rows

A bounded inverse search suffices on every raw coordinate. Its value off the
range is immaterial because testing for membership compares the forward
image with the original input. The evaluator is primitive recursive in both
the coefficient and the tuple, for every fixed formula and fixed terms.
-/

namespace FixedQuery.Wiring
open Raw Numerical Anchor

variable {B n : ℕ}

theorem term_primrec (B : ℕ) : Primrec (term B) := by
  have hp : Primrec (fun i : ℕ => B ^ i) := by
    refine (Primrec.nat_rec₁ (f := fun _ v : ℕ => v * B) 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const B))).of_eq ?_
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.pow_succ]
      exact congrArg (· * B) ih
  exact Primrec.nat_mul.comp .id hp

/-- Search the entire possible index interval, including zero and the upper endpoint. -/
def indexOfTerm (B x : ℕ) : ℕ := Nat.findGreatest (fun i => term B i = x) x

theorem index_primrec (B : ℕ) : Primrec (indexOfTerm B) :=
  Primrec.nat_findGreatest (p := fun x i => term B i = x) .id
    (Primrec.eq.comp₂ ((term_primrec B).comp₂ .right) .left)

theorem index_term (hB : 1 < B) (i : ℕ) : indexOfTerm B (term B i) = i := by
  have h : i ≤ term B i := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  exact (term_strictMono hB).injective
    (Nat.findGreatest_spec (P := fun k => term B k = term B i) h rfl)

theorem decoder (hB : 1 < B) :
    ∃ d : ℕ → ℕ, Computable d ∧ ∀ i, d (term B i) = i :=
  ⟨indexOfTerm B, (index_primrec B).to_comp, index_term hB⟩

theorem range_primrec (hB : 1 < B) : PrimrecPred (rangeB B) := by
  refine (Primrec.eq.comp Primrec.id ((term_primrec B).comp (index_primrec B))).of_eq ?_
  intro x
  constructor
  · exact fun h => ⟨indexOfTerm B x, h⟩
  · rintro ⟨i, hi⟩
    change x = term B i at hi
    change x = term B (indexOfTerm B x)
    rw [hi, index_term hB]

theorem coord_primrec (i : Fin n) : Primrec (fun x : Raw.Vec n => x i) :=
  Primrec.fin_app.comp Primrec.id (Primrec.const i)

/-- The label is the gap between the indices of two prescribed raw coordinates. -/
theorem gapDecoder (hB : 1 < B) (i j : Fin n) :
    ∃ d : Raw.Vec n → ℕ, Computable d ∧ ∀ x a b,
      x i = term B a → x j = term B b → d x = b - a - 1 := by
  refine ⟨fun x => indexOfTerm B (x j) - indexOfTerm B (x i) - 1,
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp
      ((index_primrec B).comp (coord_primrec j))
      ((index_primrec B).comp (coord_primrec i))) (Primrec.const 1)).to_comp, ?_⟩
  intro x a b hi hj
  simp only [hi, hj, index_term hB]

theorem value_primrec (t : Raw.Term (Fin n)) : Primrec (fun x => t.val x) := by
  induction t with
  | var i => exact coord_primrec i
  | lit k => exact Primrec.const k
  | add _ _ h g => exact Primrec.nat_add.comp h g

theorem block_primrec {X : Type} [Primcodable X] {k : ℕ} {P : Fin k → X → Prop}
    (h : ∀ i, PrimrecPred (P i)) : PrimrecPred (fun x => ∀ i, P i x) := by
  induction k with
  | zero =>
    exact (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0)).of_eq fun _ => by simp
  | succ k ih =>
    have t := ih (P := fun i => P i.succ) (fun i => h i.succ)
    exact ((h 0).and t).of_eq fun x => (Fin.forall_fin_succ (P := fun i => P i x)).symm

theorem holds_primrec (hB : 1 < B) (F : Raw.Form (Fin n)) :
    PrimrecPred (fun x => F.holds (rangeB B) x) := by
  induction F with
  | eq t u => exact Primrec.eq.comp (value_primrec t) (value_primrec u)
  | le t u => exact Primrec.nat_le.comp (value_primrec t) (value_primrec u)
  | mem t => exact (range_primrec hB).comp (value_primrec t)
  | neg _ h => exact h.not
  | both _ _ h g => exact h.and g
  | either _ _ h g => exact h.or g
  | block _ _ h => exact block_primrec h

/-- The sole coefficient-dependent row expands into ordinary repeated addition. -/
def markedForm (F : Raw.Form (Fin n)) (l u : Raw.Term (Fin n)) (a : Fin n)
    (z : ℕ) : Raw.Form (Fin n) :=
  .both F (.eq (.add (repeatTerm (.var a) z) l) u)

theorem markedForm_iff (F : Raw.Form (Fin n)) (l u : Raw.Term (Fin n)) (a : Fin n)
    (z : ℕ) (x : Raw.Vec n) :
    (markedForm F l u a z).holds (rangeB B) x ↔
      F.holds (rangeB B) x ∧ z * x a + l.val x = u.val x := by
  simp only [markedForm, Raw.Form.holds, Raw.Term.val, repeatTerm_val]

theorem marked_primrec (hB : 1 < B) (F : Raw.Form (Fin n)) (l u : Raw.Term (Fin n))
    (a : Fin n) :
    PrimrecRel (fun z x => (markedForm F l u a z).holds (rangeB B) x) := by
  refine PrimrecPred.of_eq (((holds_primrec hB F).comp Primrec.snd).and
    (Primrec.eq.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.fst ((coord_primrec a).comp Primrec.snd))
      ((value_primrec l).comp Primrec.snd)) ((value_primrec u).comp Primrec.snd))) ?_
  intro p
  exact (markedForm_iff F l u a p.1 p.2).symm

theorem evalRows (hB : 1 < B) (F : Raw.Form (Fin n)) (l u : Raw.Term (Fin n))
    (a : Fin n) :
    ∃ (form : ℕ → Raw.Form (Fin n)) (accept : ℕ → Raw.Vec n → Bool),
      Computable₂ accept ∧ (∀ z x, accept z x = true ↔ (form z).holds (rangeB B) x) ∧
        (∀ z x, (form z).holds (rangeB B) x ↔
          F.holds (rangeB B) x ∧ z * x a + l.val x = u.val x) := by
  classical
  refine ⟨markedForm F l u a, _, (marked_primrec hB F l u a).decide.to_comp, ?_,
    markedForm_iff F l u a⟩
  exact fun _ _ => decide_eq_true_iff

end FixedQuery.Wiring
