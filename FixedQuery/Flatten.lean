import FixedQuery.Table
import FixedQuery.EliminateSyntax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Partrec

/-!
# Flattening terms with a computable ordinary part

Allocate one column to each occurrence of a sequence variable. The column map
may repeat indices, so the construction needs neither equality tests on index
names nor a nonempty index type. Signed ordinary values are computed as
differences of naturals.
-/

namespace FixedQuery.Eliminate

private theorem linear_append {I : Type} {k m : ℕ} (B : ℕ)
    (a : Fin k → ℤ) (b : Fin m → ℤ) (v : Fin k → I) (w : Fin m → I) (ν : I → ℕ) :
    Table.linear B (Fin.append a b) (ν ∘ Fin.append v w) =
      Table.linear B a (ν ∘ v) + Table.linear B b (ν ∘ w) := by
  unfold Table.linear
  rw [Fin.sum_univ_add]
  simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem linear_scale {k : ℕ} (B : ℕ) (z : ℤ)
    (a : Fin k → ℤ) (x : Fin k → ℕ) :
    Table.linear B (fun i => z * a i) x = z * Table.linear B a x := by
  simp only [Table.linear, Finset.mul_sum, mul_assoc]

/-- Every term is an ordinary offset plus a fixed integer row. The offset
can be computed as two naturals even when ordinary variables are signed. -/
theorem Term.flatten_of_difference {X A I : Type} [Primcodable X]
    (t : Term Unit A I) (B : ℕ) {u : X → A → ℤ}
    (hu : ∀ a, ∃ l r : X → ℕ, Computable l ∧ Computable r ∧
      ∀ x, u x a = (l x : ℤ) - r x) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (v : Fin k → I) (l r : X → ℕ),
      Computable l ∧ Computable r ∧ ∀ x ν,
        t.eval (fun _ n => (↑(n * B^n) : ℤ)) (u x) ν =
          (l x : ℤ) - r x + Table.linear B a (ν ∘ v) := by
  induction t with
  | lit z =>
    refine ⟨0, Fin.elim0, Fin.elim0, _, _, Computable.const z.toNat,
      Computable.const (-z).toNat, fun x ν => ?_⟩
    simp only [Term.eval, Table.linear, Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | var i =>
    obtain ⟨l, r, hl, hr, h⟩ := hu i
    exact ⟨0, Fin.elim0, Fin.elim0, l, r, hl, hr,
      fun x ν => by simp [Term.eval, Table.linear, h]⟩
  | seq s i =>
    exact ⟨1, fun _ => 1, fun _ => i, _, _, Computable.const 0, Computable.const 0,
      fun x ν => by simp [Term.eval, Table.linear, Table.term]⟩
  | add t s ht hs =>
    obtain ⟨k, a, v, l, r, hl, hr, h⟩ := ht
    obtain ⟨m, b, w, p, q, hp, hq, g⟩ := hs
    refine ⟨k + m, Fin.append a b, Fin.append v w, _, _,
      Primrec.nat_add.to_comp.comp hl hp, Primrec.nat_add.to_comp.comp hr hq,
      fun x ν => ?_⟩
    rw [Term.eval, h, g, linear_append]
    omega
  | scale z t ht =>
    obtain ⟨k, a, v, l, r, hl, hr, h⟩ := ht
    have hpos : Computable (fun _ : X => z.toNat) := Computable.const _
    have hneg : Computable (fun _ : X => (-z).toNat) := Computable.const _
    refine ⟨k, fun i => z * a i, v, _, _,
      Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hpos hl)
        (Primrec.nat_mul.to_comp.comp hneg hr),
      Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hpos hr)
        (Primrec.nat_mul.to_comp.comp hneg hl), fun x ν => ?_⟩
    rw [Term.eval, h, linear_scale, mul_add]
    simp only [Int.natCast_add, Int.natCast_mul]
    have hz : (↑z.toNat : ℤ) = z + (-z).toNat := by omega
    rw [hz]
    ring

/-- Two computable natural coordinates per ordinary variable suffice. -/
theorem Term.flatten_signed {X A I : Type} [Primcodable X]
    (t : Term Unit A I) (B : ℕ) {u w : X → A → ℕ}
    (hu : ∀ a, Computable (fun x => u x a)) (hw : ∀ a, Computable (fun x => w x a)) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (v : Fin k → I) (l r : X → ℕ),
      Computable l ∧ Computable r ∧ ∀ x ν,
        t.eval (fun _ n => (↑(n * B^n) : ℤ)) (fun i => (u x i : ℤ) - w x i) ν =
          (l x : ℤ) - r x + Table.linear B a (ν ∘ v) :=
  t.flatten_of_difference B (u := fun x i => (u x i : ℤ) - w x i)
    (fun i => ⟨_, _, hu i, hw i, fun _ => rfl⟩)

/-- Flatten a fixed term on a computable natural-valued environment. -/
theorem Term.flatten {X A I : Type} [Primcodable X] (t : Term Unit A I) (B : ℕ)
    {u : X → A → ℕ} (hu : ∀ a, Computable (fun x => u x a)) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (v : Fin k → I) (l r : X → ℕ),
      Computable l ∧ Computable r ∧ ∀ x ν,
        t.eval (fun _ n => (↑(n * B^n) : ℤ)) (fun i => (u x i : ℤ)) ν =
          (l x : ℤ) - r x + Table.linear B a (ν ∘ v) :=
  t.flatten_of_difference B (u := fun x i => (u x i : ℤ))
    (fun i => ⟨_, _, hu i, Computable.const 0, fun _ => by simp⟩)

end FixedQuery.Eliminate
