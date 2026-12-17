import FixedQuery.EvalRows
import Mathlib.Computability.RE

/-!
# Uniform tests of coded atoms

An environment is a natural number regarded as a chain of pairs. Lookup is
total for every index, including those past a final zero. Both the tag and
the variable positions of an atom are inputs to the same test.
-/

namespace FixedQuery.Tarski

/-- De Bruijn lookup with the newest binding at position zero. -/
def lookup (x : ℕ) : ℕ → ℕ
  | 0 => x.unpair.1
  | i + 1 => lookup x.unpair.2 i

@[simp] theorem lookup_pair_zero (x y : ℕ) : lookup (Nat.pair x y) 0 = x := by
  simp [lookup]

@[simp] theorem lookup_pair_succ (x y i : ℕ) :
    lookup (Nat.pair x y) (i+1) = lookup y i := by
  simp [lookup]

/-- Atoms for the addition graph, weak order, a literal and sequence
membership. All remaining tags use the same membership test. -/
def atom (B tag d x : ℕ) : Prop :=
  let a := d.unpair.1
  let b := d.unpair.2.unpair.1
  let c := d.unpair.2.unpair.2
  if tag = 0 then lookup x a + lookup x b = lookup x c
  else if tag = 1 then lookup x a ≤ lookup x b
  else if tag = 2 then lookup x a = d.unpair.2
  else Numerical.rangeB B (lookup x a)

private def dropEnv (x : ℕ) (i : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x (fun _ y => y.unpair.2) i

private theorem dropEnv_step (x i : ℕ) :
    dropEnv x (i+1) = dropEnv x.unpair.2 i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun y : ℕ => y.unpair.2) ih

theorem lookup_primrec : Primrec₂ lookup := by
  have hd : Primrec₂ dropEnv :=
    Primrec.nat_rec (g := fun (_ : ℕ) (p : ℕ × ℕ) => p.2.unpair.2) Primrec.id
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.fst.comp₂ (Primrec.unpair.comp₂ hd)).of_eq ?_
  intro x i
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [dropEnv_step, lookup]
    exact ih _

theorem lookup_comp : Computable₂ lookup := lookup_primrec.to_comp

private theorem primrec_branch {X : Type} [Primcodable X]
    {p q r : X → Prop} [DecidablePred p]
    (hp : PrimrecPred p) (hq : PrimrecPred q) (hr : PrimrecPred r) :
    PrimrecPred (fun x => if p x then q x else r x) := by
  apply ((hp.and hq).or (hp.not.and hr)).of_eq
  intro x
  by_cases h : p x <;> simp [h]

/-- Simultaneous primitive recursion in the tag, operand code and environment. -/
theorem atom_primrec (B : ℕ) (hB : 2 ≤ B) :
    PrimrecPred (fun p : ℕ × ℕ × ℕ => atom B p.1 p.2.1 p.2.2) := by
  have ht : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have htail := Primrec.snd.comp hd
  have hbc := Primrec.unpair.comp htail
  have ha := lookup_primrec.comp hx (Primrec.fst.comp hd)
  have hb := lookup_primrec.comp hx (Primrec.fst.comp hbc)
  have hc := lookup_primrec.comp hx (Primrec.snd.comp hbc)
  exact primrec_branch (Primrec.eq.comp ht (Primrec.const 0))
    (Primrec.eq.comp (Primrec.nat_add.comp ha hb) hc)
    (primrec_branch (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.nat_le.comp ha hb)
      (primrec_branch (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.eq.comp ha htail)
        ((Wiring.range_primrec hB).comp ha)))

theorem atom_uniform (B : ℕ) (hB : 2 ≤ B) :
    ComputablePred (fun p : ℕ × ℕ × ℕ => atom B p.1 p.2.1 p.2.2) :=
  (atom_primrec B hB).computablePred

end FixedQuery.Tarski
