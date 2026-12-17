import FixedQuery.IndexForm
import FixedQuery.Eliminate

/-!
# Every fixed query over the range of n B^n is computable

`Query` allows equality and order by signed affine tests, existential
quantification over natural values, range membership, conjunction, and
negation. There is also a separate sort of indices over which one may
quantify. Even computable unary predicates on those indices are allowed.
The program obtained here may depend non-effectively on the fixed query.
-/
namespace FixedQuery.Front
open Eliminate
variable {X A U : Type} [Primcodable X] {B : ℕ} {g : U → ℕ → Prop} {u : X → A → ℕ}

theorem fixed_query (b : X) (hB : 2 ≤ B) (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a)) (p : Query Unit U A Empty) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) := by
  apply (fixed_form b hB hg hu p.compile).of_eq
  exact fun _ => Query.sat_compile _ _ _ _ _

/-- The nonuniform computability assertion of Theorem 1.1(1), with the
input an actual vector in every finite arity. The smaller first-order
range language is included directly by the range and value constructors. -/
theorem every_fixed_query (B : ℕ) (hB : 2 ≤ B) {n : ℕ}
    (p : Query Unit Empty (Fin n) Empty) :
    ComputablePred (fun x : Fin n → ℕ =>
      p.sat (fun _ i => (↑(i * B^i) : ℤ)) Empty.elim (fun a => (x a : ℤ)) Empty.elim) := by
  have coord (a : Fin n) : Computable (fun x : Fin n → ℕ => x a) := by
    exact (Primrec.vector_get.to_comp.comp Primrec.vector_ofFn'.to_comp
      (Computable.const a)).of_eq fun _ => List.Vector.get_ofFn _ _
  exact fixed_query (fun _ => 0) hB (fun a => nomatch a) coord p

end FixedQuery.Front
