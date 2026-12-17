import FixedQuery.ToPoints
import FixedQuery.Flatten
import FixedQuery.Residue
import FixedQuery.SeparationPositive

/-! All index formulas over n B^n with arbitrary computable unary colors. -/
namespace FixedQuery.Front
open Local Separation Eliminate
variable {X A I U : Type} [Primcodable X] {B : ℕ}
    {g : U → ℕ → Prop} {u : X → A → ℕ}

theorem compare (b : X) (hB : 2 ≤ B) (hu : ∀ a, Computable (fun x => u x a))
    (t : Term Unit A I) : Represents B g u b (.pos t) := by
  intro V o j
  obtain ⟨k,a,v,l,r,hl,hr,e⟩ := t.flatten B hu
  obtain ⟨F,hF,h⟩ := positive b hB a (j ∘ v) o hl hr
  let c := Table.width (1 + ∑ i, (a i).natAbs) 1
  refine ⟨fun x => max c (l x + r x),F,
    Primrec.nat_max.to_comp.comp (Computable.const c) (Primrec.nat_add.to_comp.comp hl hr),hF,?_⟩
  intro x s hs ρ hr' ho
  have hb : l x + r x ≤ 2 ^ s :=
    (le_of_max_le_right hs).trans (Nat.lt_two_pow_self.le)
  refine (h x s ρ hr' ho (le_of_max_le_left hs) hb).trans ?_
  exact Iff.of_eq (congrArg (fun z : ℤ => 0 ≤ z) (e x (fun i => (ρ (j i)).index)).symm)

theorem divisible (b : X) (hu : ∀ a, Computable (fun x => u x a))
    (d : ℕ) (hd : 0 < d) (t : Term Unit A I) : Represents B g u b (.dvd d hd t) := by
  intro V o j
  obtain ⟨k,a,v,l,r,hl,hr,e⟩ := t.flatten B hu
  obtain ⟨F,hF,h⟩ := congruence b B a (j ∘ v) o hl hr d hd
  refine ⟨fun _ => 0,F,Computable.const 0,hF,?_⟩
  intro x s _ ρ _ ho
  refine (h x s ρ ho).trans ?_
  exact Iff.of_eq (congrArg (fun z : ℤ => (d : ℤ) ∣ z) (e x (fun i => (ρ (j i)).index)).symm)

theorem fixed_form (b : X) (hB : 2 ≤ B) (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a)) (p : Form Unit U A Empty) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) :=
  decide_form b (lift_atoms b hg (compare b hB hu) (divisible b hu) p)

end FixedQuery.Front
