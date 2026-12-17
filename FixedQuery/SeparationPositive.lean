import FixedQuery.SeparationAtom

/-!
# Compiling arbitrary signed comparisons to the point language

For each finite row support, take the local test or one of finitely many
proper partitions. A partition guard is a word test. At a guarded cut the
high sign wins unless it vanishes. Both row directions are constructed
together, so the zero test requires no additional kind of atom.
-/

namespace FixedQuery.Separation
open Local

variable {X V J : Type} {k : ℕ} [Primcodable X]

namespace Row

private def Written (R : Row X V k) (P : X → (V → Point) → Prop) : Prop :=
  ∃ F : Formula (dyadic R.base) V, F.Effective ∧
    ∀ x ρ, R.Good x ρ → (F.sat x ρ ↔ P x.1 ρ)

variable {R : Row X V k} {P Q : X → (V → Point) → Prop}

private theorem Written.iff (p : Written R P)
    (e : ∀ x ρ, R.Good x ρ → (P x.1 ρ ↔ Q x.1 ρ)) : Written R Q := by
  obtain ⟨F,hF,h⟩ := p
  exact ⟨F,hF,fun x ρ hx => (h x ρ hx).trans (e x ρ hx)⟩

private theorem Written.neg (p : Written R P) : Written R (fun x ρ => ¬P x ρ) := by
  obtain ⟨F,hF,h⟩ := p
  exact ⟨.neg F,hF,fun x ρ hx => not_congr (h x ρ hx)⟩

private theorem Written.both (p : Written R P) (q : Written R Q) :
    Written R (fun x ρ => P x ρ ∧ Q x ρ) := by
  obtain ⟨F,hF,h⟩ := p
  obtain ⟨G,hG,g⟩ := q
  exact ⟨.conj F G,⟨hF,hG⟩,fun x ρ hx => and_congr (h x ρ hx) (g x ρ hx)⟩

private theorem Written.either (p : Written R P) (q : Written R Q) :
    Written R (fun x ρ => P x ρ ∨ Q x ρ) := by
  obtain ⟨F,hF,h⟩ := p
  obtain ⟨G,hG,g⟩ := q
  exact ⟨F.disj G,⟨hF,hG⟩,fun x ρ hx =>
    (F.sat_disj G x ρ).trans (or_congr (h x ρ hx) (g x ρ hx))⟩

private theorem Written.all (S : Finset J) (p : J → X → (V → Point) → Prop)
    (h : ∀ j ∈ S, Written R (p j)) : Written R (fun x ρ => ∀ j ∈ S, p j x ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.word .top,trivial,fun _ _ _ => by simp [Formula.sat,Word.sat]⟩
  | @insert j S _ ih =>
    exact ((h j (by simp)).both (ih fun i hi => h i (by simp [hi]))).iff
      fun _ _ _ => by simp

private theorem Written.any (S : Finset J) (p : J → X → (V → Point) → Prop)
    (h : ∀ j ∈ S, Written R (p j)) : Written R (fun x ρ => ∃ j ∈ S, p j x ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.neg (.word .top),trivial,fun _ _ _ => by simp [Formula.sat,Word.sat]⟩
  | @insert j S _ ih =>
    exact ((h j (by simp)).either (ih fun i hi => h i (by simp [hi]))).iff
      fun _ _ _ => by simp

private theorem written_gap (L G : Finset (Slot k)) :
    Written R (fun _ ρ => Gap (R.bno ρ) L G) := by
  refine Written.all L (fun i _ ρ => ∀ j ∈ G, R.bno ρ i + 1 < R.bno ρ j) ?_
  intro i _
  refine Written.all G (fun j _ ρ => R.bno ρ i + 1 < R.bno ρ j) ?_
  intro j _
  refine ⟨.word (.neg (Word.leAdd (R.name j) (R.name i) 1)),
    Word.effective_leAdd _ _ _,?_⟩
  intro x ρ _
  rw [Formula.sat,Word.sat,Word.sat_leAdd]
  exact Nat.not_le

private theorem lex (d : Bool) (a b : ℤ)
    (h : b ≠ 0 → a.natAbs < b.natAbs) :
    (side d b ∧ (¬ side (!d) b ∨ side d a)) ↔ side d (b+a) := by
  cases d <;> simp [side] <;> omega

private def parts (S : Finset (Slot k)) :=
  S.ssubsets.filter (fun L => L.Nonempty ∧ (S \ L).Nonempty)

private theorem written_rows (hB : 2 ≤ R.B) (hl : Computable R.l) (hr : Computable R.r)
    (S : Finset (Slot k)) (hs : S.Nonempty) (d : Bool) :
    Written R (fun x ρ => side d (R.total S x ρ)) := by
  induction S using Finset.strongInductionOn generalizing d with
  | _ S ih =>
    have near : Written R (fun x ρ => Tight (R.bno ρ) S ∧ side d (R.total S x ρ)) := by
      refine ⟨.atom (R.localRow S hs d),R.localRow_effective hl hr S hs d,?_⟩
      intro x ρ hx
      classical
      refine Iff.trans (decide_eq_true_iff (p := R.localTest S d x ρ)) ?_
      exact and_congr Iff.rfl ⟨And.right,fun p => ⟨fun _ => hx.origin,p⟩⟩
    have far : Written R (fun x ρ => ∃ L ∈ parts S, Gap (R.bno ρ) L (S \ L) ∧
        side d (R.total S x ρ)) := by
      refine Written.any (parts S) (fun L x ρ =>
        Gap (R.bno ρ) L (S \ L) ∧ side d (R.total S x ρ)) ?_
      intro L hL
      obtain ⟨hlow,lo,hi⟩ := Finset.mem_filter.mp hL
      have sub := Finset.mem_ssubsets.mp hlow
      have smaller := Finset.sdiff_ssubset sub.1 lo
      have a := ih L sub lo d
      have b := ih (S \ L) smaller hi d
      have c := ih (S \ L) smaller hi (!d)
      apply ((written_gap L (S \ L)).both (b.both (c.neg.either a))).iff
      intro x ρ hx
      apply and_congr_right
      intro gap
      have e : R.total (S \ L) x.1 ρ + R.total L x.1 ρ = R.total S x.1 ρ :=
        Finset.sum_sdiff sub.1
      rw [← e]
      exact lex d _ _ (R.dominates hB hx lo gap)
    apply (near.either far).iff
    intro x ρ _
    constructor
    · rintro (⟨_,h⟩ | ⟨_,_,_,h⟩) <;> exact h
    · intro h
      by_cases tight : Tight (R.bno ρ) S
      · exact .inl ⟨tight,h⟩
      obtain ⟨L,sub,lo,hi,gap⟩ := Separation.split tight
      exact .inr ⟨L,Finset.mem_filter.mpr ⟨Finset.mem_ssubsets.mpr sub,lo,hi⟩,gap,h⟩

end Row

/-- Uniform in the stage and in all actual point assignments. The origin
need not be a fresh variable. Coefficients and variable names may repeat. -/
theorem positive (base : X) {B : ℕ} (hB : 2 ≤ B) (a : Fin k → ℤ) (v : Fin k → V)
    (o : V) {l r : X → ℕ} (hl : Computable l) (hr : Computable r) :
    ∃ F : Formula (dyadic base) V, F.Effective ∧ ∀ x s ρ,
      (∀ j, (ρ j).index ∈ (dyadic base).cells (x,s) (ρ j).block) →
      (ρ o).block = 0 → Table.width (1 + ∑ j, (a j).natAbs) 1 ≤ s →
      l x + r x ≤ 2 ^ s →
      (F.sat (x,s) ρ ↔ 0 ≤ (l x : ℤ) - r x + Table.linear B a (fun j => (ρ (v j)).index)) := by
  let R : Row X V k := ⟨base,B,a,v,o,l,r⟩
  obtain ⟨F,hF,h⟩ := Row.written_rows (R := R) hB hl hr Finset.univ
    ⟨none,Finset.mem_univ _⟩ true
  refine ⟨F,hF,fun x s ρ hm ho ht hc => ?_⟩
  have e := h (x,s) ρ ⟨hm,ho,ht,hc⟩
  dsimp only at e
  rw [Row.total,Fintype.sum_option] at e
  exact e

end FixedQuery.Separation
