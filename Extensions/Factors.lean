import Extensions.Recovery
import Extensions.Masks
import FixedQuery.Drift

/-! Finite tests on the minimal equation, with no splitting or positivity
requirement on its other roots. They concern a single eventually strictly
increasing sequence. -/
namespace Extensions.Factors

open FixedQuery Clipping Recurrences Solutions Recovery Terms Formula Substitution Clock
  Degrees Arithmetic Pooling

variable {r B : ℕ} {u v : ℕ → ℤ} {c : Fin r → ℤ}

def Root (c : Fin r → ℤ) (B : ℕ) :=
  (B:ℤ)^r = ∑ j, c j * (B:ℤ)^j.val

def Double (c : Fin r → ℤ) (B : ℕ) :=
  Root c B ∧ (r:ℤ)*B^r = ∑ j, c j * ((j.val:ℤ)*B^j.val)

def TripleOne (c : Fin r → ℤ) :=
  Double c 1 ∧ (r:ℤ)^2 = ∑ j, c j * (j.val:ℤ)^2

theorem power_solution (h : Root c B) : Equation c (fun n => (B:ℤ)^n) := by
  intro n
  dsimp only
  rw [pow_add,h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_add,mul_left_comm]

theorem weighted_solution (h : Double c B) : Equation c (fun n => (n:ℤ)*B^n) := by
  intro n
  dsimp only
  rw [Nat.cast_add,pow_add,show ((n:ℤ)+r)*(B^n*B^r) =
    (n:ℤ)*B^n*B^r + B^n*((r:ℤ)*B^r) by ring,h.2,h.1,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_add,pow_add]; ring

theorem index_solution (h : Double c 1) : Equation c (fun n => (n:ℤ)) := by
  simpa using weighted_solution h

theorem square_solution (h : TripleOne c) : Equation c (fun n => (n:ℤ)^2) := by
  have a : (1:ℤ) = ∑ j, c j := by simpa [Root] using h.1.1
  have b : (r:ℤ) = ∑ j, c j * j.val := by simpa using h.1.2
  intro n
  dsimp only
  rw [Nat.cast_add,show ((n:ℤ)+r)^2 = (n:ℤ)^2*1 + 2*n*r + (r:ℤ)^2 by ring]
  conv => lhs; lhs; lhs; rhs; rw [a]
  rw [h.2,b,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_add]; ring

variable (eq : Equation c u) (m : Content.Minimal r u) (g : Growing u)

theorem invariant (eq : Equation c u) (m : Content.Minimal r u) (g : Growing u)
    (ev : Equation c v) (mv : Content.Minimal r v) (gv : Growing v) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) ↔ Nat.RecursiveIn O (truth (observed v))) ∧
    (Jump.Compiles O (holds (observed u)) ↔ Jump.Compiles O (holds (observed v))) := by
  have l := transfer eq m g ev
  have t := transfer ev mv gv eq
  exact ⟨⟨l.decide,t.decide⟩,⟨l.compiler,t.compiler⟩⟩

include eq in
private theorem of_arithmetic (tr : Translates arithmetic (observed u)) :
    Complete (observed u) := by
  exact complete ⟨fun a b => liftForm tr (exponential 2 a b),by
    apply close
    apply Form.ex
    exact liftForm tr (exponential 3 top atTop.up)⟩ (recurrence_upper eq)

include eq m g

theorem triple (h : TripleOne c) : Complete (observed u) := by
  have tr : Translates arithmetic (observed u) := by
    have e : observed (fun n => (n:ℤ)^2) = arithmetic := by
      funext t x
      apply propext
      apply exists_congr
      intro i
      change ((x:ℤ) = (i:ℤ)^2) ↔ x = Arithmetic.sq i
      rw [← Nat.cast_pow,Int.ofNat_inj,pow_two]
      rfl
    rw [← e]
    exact transfer eq m g (square_solution h)
  exact of_arithmetic eq tr

theorem powers (h : Root c B) : Defines (observed u) (power B) := by
  obtain ⟨k,e⟩ := defines eq m g (power_solution h)
  refine ⟨k,fun x => (e x).trans (exists_congr fun j => ?_)⟩
  rw [← Nat.cast_pow,Int.ofNat_inj]

theorem independent (h : Root c 2) (k : Root c 3) : Translates two (observed u) :=
  pair_tr (powers eq m g h) (powers eq m g k)

theorem weighted (h : Double c B) : Translates (single (Numerical.rangeB B)) (observed u) := by
  apply single_tr
  obtain ⟨k,e⟩ := defines eq m g (weighted_solution h)
  refine ⟨k,fun x => (e x).trans (exists_congr fun j => ?_)⟩
  rw [← Nat.cast_pow,← Nat.cast_mul,Int.ofNat_inj]

variable {X : Type} {E a b : X → ℕ}

private theorem graph {f : ℕ → ℕ} (d : Double c 1) (s : Equation c (fun n => (f n:ℤ)))
    (x : Var E a) (y : Var E b) : Form (observed u) E (fun _ z => b z = f (a z)) :=
  (aligned eq m g (index_solution d) s x y).change fun _ _ => by simp

theorem indexed (d : Double c 1) (h : Root c 2) (k : Root c 3) :
    Complete (observed u) := by
  have s : Equation c (fun n => ((2^n:ℕ):ℤ)) := by simpa using power_solution h
  exact (Degrees.recurrence eq ⟨fun x y => graph eq m g d s x y,powers eq m g k⟩).1

private theorem term {f : ℕ → ℕ} (d : Double c 1) (s : Equation c (fun n => (f n:ℤ)))
    (x : Term (observed u) E a) : Term (observed u) E (fun z => f (a z)) :=
  x.comp (num _ _ 0) (op := fun n _ => f n) (fun v _ z => graph eq m g d s v z)

private theorem test (d : Double c 1) (h : Double c B) (hb : 2 ≤ B) (a b j : X → ℕ)
    (ta : Term (observed u) E a) (tb : Term (observed u) E b) (tj : Term (observed u) E j) :
    Form (observed u) E (fun _ z => Drift.Test B (Drift.InRange B) (a z) (b z) (j z)) := by
  have p : Equation c (fun n => ((B^n:ℕ):ℤ)) := by simpa using power_solution h.1
  have w : Equation c (fun n => ((n*B^n:ℕ):ℤ)) := by simpa using weighted_solution h
  have P := fun {x : X → ℕ} (t : Term (observed u) E x) => term eq m g d p t
  have W := fun {x : X → ℕ} (t : Term (observed u) E x) => term eq m g d w t
  have v := W (tj.add ta)
  have l := ((W (tj.add (ta.scale 2))).add (W tj)).add (P tj)
  have r := (v.add v).add (P (tj.add tb))
  apply ((l.eq r).and ((W tb).lt ((P (tb.add ta)).scale 3))).change
  intro _ z
  simp only [Drift.Test,Drift.ShiftEq,Drift.Bound,Drift.read_iff hb,Drift.weighted_iff hb,
    Drift.power_iff hb,and_assoc,exists_and_left,exists_eq_left,mul_comm 2,mul_comm 3]

/-- A double root at one and another at any integer B ≥ 2 suffice.
Shift by three to apply the guarded square identity without exceptions. -/
theorem indexed_weighted (d : Double c 1) (h : Double c B) (hb : 2 ≤ B) :
    Complete (observed u) := by
  let S := observed u
  have tr : Translates arithmetic S := by
    apply single_tr
    apply close
    suffices F : Form S id (fun _ x => ∃ n j, Drift.Test B (Drift.InRange B) (n+3)
        (Tarski.lookup x 0 * 2 + n*12 + 18) j) by
      apply F.change
      intro _ x
      apply exists_congr
      intro n
      simp only [Drift.test_iff hb,Square.guard_iff hb (show 3 ≤ n+3 by omega)]
      unfold Arithmetic.sq
      constructor
      · intro t; nlinarith
      · intro t; rw [t]; ring
    apply Form.ex
    apply Form.ex
    have n := arg S (top (E := id)).up
    exact test eq m g d h hb _ _ _ (n.add (num _ _ 3))
      ((((arg S atTop.up.up).scale 2).add (n.scale 12)).add (num _ _ 18)) (arg S top)
  exact of_arithmetic eq tr

open scoped Classical

/-- Both reductions to the previously checked weighted language and
the upper bound from common divisibility. The separate lower-bound
proof for Tarski.sat is not imported here. -/
theorem weighted_bounds (h : Double c B) {d : ℕ} (hd : 2 ≤ d) (hc : ∀ i, (d:ℤ) ∣ c i)
    (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed u)) →
      Nat.RecursiveIn O (fun z => Part.some (if Tarski.sat B z 0 then 0 else 1))) ∧
    (Jump.Compiles O (holds (observed u)) → Jump.Compiles O (Tarski.sat B)) ∧
    (Nat.RecursiveIn O Jump.infOracle →
      Jump.Compiles O (holds (observed u)) ∧ Nat.RecursiveIn O (truth (observed u))) := by
  have t := weighted eq m g h
  refine ⟨fun a => ?_,fun a => ?_,(Clipping.upper eq (common_factor eq hd hc)).2 O⟩
  · have := t.decide a
    unfold truth at this
    rwa [Masks.standard] at this
  · have := t.compiler a
    rwa [Masks.standard] at this

end Extensions.Factors
