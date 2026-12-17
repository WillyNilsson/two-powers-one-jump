import Extensions.Unary
import Extensions.OneJump
import Extensions.Masked
import Extensions.Logarithms

/-! Exact Turing degrees. The arithmetic proof and the coded compiler
are checked in the same Lean environment. -/
namespace Extensions.Exact
open FixedQuery Jump Substitution Pooling

theorem two_powers (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Nat.RecursiveIn O (truth pool) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds pool) ↔ Nat.RecursiveIn O haltOracle) := by
  obtain ⟨_,h⟩ := Logarithms.gap
  exact OneJump.degree_of_gap h O

theorem fixed_witness (z : ℕ) :
    ∃ k, ∀ x, (∃ y, holds pool z (Nat.pair y x)) →
      ∃ y ≤ Towers.tower k x, holds pool z (Nat.pair y x) := by
  obtain ⟨_,h⟩ := Logarithms.gap
  exact TailGame.witness (fun k => ⟨_,OneJump.estimates_of_gap h k⟩) z

theorem fixed_queries (z : ℕ) :
    (∃ c, Compiler.Decides c (holds two z)) ∧ (∃ c, Compiler.Decides c (holds pool z)) := by
  have oracle : Nat.RecursiveIn {haltOracle} haltOracle :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  obtain ⟨_,_,a⟩ := (two_powers _).2.1.mpr oracle
  obtain ⟨_,_,b⟩ := (two_powers _).2.2.2.mpr oracle
  exact ⟨⟨_,a z⟩,⟨_,b z⟩⟩

theorem finite_union {I : Type} [Fintype I] (f : I → Rays.Ray)
    (bases : ∀ i, (f i).p = 2 ∨ (f i).p = 3)
    (h : ∃ i, (f i).p = 2) (g : ∃ i, (f i).p = 3) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (Rays.sig f)) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds (Rays.sig f)) ↔ Nat.RecursiveIn O haltOracle) := by
  obtain ⟨l,r⟩ := Rays.same_degree f bases h g O
  exact ⟨l.trans (two_powers O).1,r.trans (two_powers O).2.1⟩

theorem slope {a : ℕ} (ha : 0 < a) (c : ℕ) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (Indexed.observed a 0 c)) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds (Indexed.observed a 0 c)) ↔ Nat.RecursiveIn O haltOracle) ∧
    (∀ d : ℕ, 0 < d → Degrees.Complete (Indexed.observed a d c)) := by
  obtain ⟨_,h⟩ := Logarithms.gap
  obtain ⟨l,r⟩ := OneJump.zero_slope h ha c O
  exact ⟨l,r,fun _ hd => Indexed.complete ha hd c⟩

theorem masked {I : Type} [Fintype I] (f : I → Rays.Ray) {M : ℕ → Prop} (m : Masked.Periodic M)
    (bases : ∀ b, Masked.survives f M b → b = 2 ∨ b = 3)
    (a : Masked.survives f M 2) (b : Masked.survives f M 3) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (Masked.observed f M)) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds (Masked.observed f M)) ↔ Nat.RecursiveIn O haltOracle) := by
  obtain ⟨toTwo,fromTwo⟩ := Masked.both f m bases a b
  exact ⟨Iff.trans ⟨fromTwo.decide,toTwo.decide⟩ (two_powers O).1,
    Iff.trans ⟨fromTwo.compiler,toTwo.compiler⟩ (two_powers O).2.1⟩

/-- For an eventually periodic mask and surviving prime bases drawn
from {2,3}, the halting oracle is necessary exactly in the mixed case. -/
theorem classification {I : Type} [Fintype I] (f : I → Rays.Ray)
    {M : ℕ → Prop} (m : Masked.Periodic M)
    (bases : ∀ b, Masked.survives f M b → b = 2 ∨ b = 3) (O : Set (ℕ →. ℕ)) :
    let mixed := Masked.survives f M 2 ∧ Masked.survives f M 3
    (Nat.RecursiveIn O (truth (Masked.observed f M)) ↔ (mixed → Nat.RecursiveIn O haltOracle)) ∧
    (Compiles O (holds (Masked.observed f M)) ↔ (mixed → Nat.RecursiveIn O haltOracle)) := by
  intro mixed
  by_cases h : mixed
  · obtain ⟨l,r⟩ := masked f m bases h.1 h.2 O
    exact ⟨⟨fun q _ => l.mp q,fun q => l.mpr (q h)⟩,⟨fun q _ => r.mp q,fun q => r.mpr (q h)⟩⟩
  · have u (a b) (ha : Masked.survives f M a) (hb : Masked.survives f M b) : a = b := by
      rcases bases a ha with rfl|rfl <;> rcases bases b hb with rfl|rfl
      · rfl
      · exact (h ⟨ha,hb⟩).elim
      · exact (h ⟨hb,ha⟩).elim
      · rfl
    obtain ⟨hc,ht⟩ := Unary.at_most_one f m u O
    exact ⟨⟨fun _ a => (h a).elim,fun _ => ht⟩,⟨fun _ a => (h a).elim,fun _ => hc⟩⟩

end Extensions.Exact
