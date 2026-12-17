import Extensions.Intervals
import FixedQuery.SeparationCut
import FixedQuery.Residue
import FixedQuery.SuffixWord
import FixedQuery.Eliminate
import Mathlib.Algebra.BigOperators.Fin

/-! A sequence-parametric version of the fixed-query front end. -/
open Extensions.Intervals
variable [schedule : Schedule]
namespace FixedQuery
structure ScheduledData where
  f : ℕ → ℕ
  comp : Computable f
  start : ℕ → ℕ

namespace ScheduledData
def term (B : ScheduledData) (n : ℕ) : ℤ := B.f n
def linear {k : ℕ} (B : ScheduledData) (a : Fin k → ℤ) (x : Fin k → ℕ) : ℤ :=
  ∑ i, a i * B.term (x i)
def Split (B : ScheduledData) : Prop :=
  ∀ {ι : Type} {H i : ℕ}, 1 ≤ H → B.start H ≤ i →
    ∀ (L G : Finset ι) (a : ι → ℤ) (x : ι → ℕ),
      (∑ j ∈ L, (a j).natAbs) ≤ H → (∑ j ∈ G, (a j).natAbs) ≤ H →
      (∀ j ∈ L, x j < edge (i + 1)) →
      (∀ j ∈ G, edge (i + 2) ≤ x j) →
      (∑ j ∈ G, a j * B.term (x j)) ≠ 0 →
      2 ^ i + (∑ j ∈ L, (a j * B.term (x j)).natAbs) <
        (∑ j ∈ G, a j * B.term (x j)).natAbs
def Cut (B : ScheduledData) := ∃ s : Schedule, @Split s B
end ScheduledData
end FixedQuery

-- From FixedQuery/SeparationCut.lean
namespace FixedQuery.Separation
open Local
variable {X V J : Type} {k : ℕ}
structure ScheduledRow (X V : Type) (k : ℕ) where
  base : X
  B : ScheduledData
  a : Fin k → ℤ
  v : Fin k → V
  o : V
  l : X → ℕ
  r : X → ℕ

namespace ScheduledRow

variable (R : ScheduledRow X V k)

def height := 1 + ∑ j, (R.a j).natAbs

def name : Slot k → V
  | none => R.o
  | some i => R.v i

def wt : Slot k → ℤ
  | none => 0
  | some i => R.a i

def bno (ρ : V → Point) (j : Slot k) := (ρ (R.name j)).block

def val (x : X) (ρ : V → Point) : Slot k → ℤ
  | none => (R.l x : ℤ) - R.r x
  | some i => R.a i * ScheduledData.term R.B (ρ (R.v i)).index

def total (S : Finset (Slot k)) (x : X) (ρ : V → Point) := ∑ j ∈ S, R.val x ρ j

structure Good (x : X × ℕ) (ρ : V → Point) : Prop where
  mem : ∀ j, (ρ j).index ∈ (blocks R.base).cells x (ρ j).block
  origin : (ρ R.o).block = 0
  threshold : R.B.start R.height ≤ x.2
  size : R.l x.1 + R.r x.1 ≤ 2 ^ x.2

omit schedule in
private theorem abs_sum (S : Finset J) (f : J → ℤ) :
    (∑ j ∈ S, f j).natAbs ≤ ∑ j ∈ S, (f j).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The high slots cannot include the constant. Its entire absolute
value fits into the allowance at the chosen cut. -/
theorem dominates (hB : R.B.Split) {x : X × ℕ} {ρ : V → Point} (hx : R.Good x ρ)
    {L G : Finset (Slot k)} (hl : L.Nonempty) (hg : Gap (R.bno ρ) L G)
    (hne : R.total G x.1 ρ ≠ 0) :
    (R.total L x.1 ρ).natAbs < (R.total G x.1 ρ).natAbs := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image L (R.bno ρ) hl
  let i := x.2 + R.bno ρ j
  let n := fun u => (ρ (R.name u)).index
  let f := fun u => R.wt u * ScheduledData.term R.B (n u)
  have he (u) (hu : u ∈ G) : 0 < R.bno ρ u := by have := hg j hj u hu; omega
  have hi : ∑ u ∈ G, f u = R.total G x.1 ρ := by
    apply Finset.sum_congr rfl
    intro u hu
    cases u with
    | none => exact ((he none hu).ne' hx.origin).elim
    | some u => rfl
  have low : (R.total L x.1 ρ).natAbs ≤ 2 ^ i + ∑ u ∈ L, (f u).natAbs := by
    let C : Slot k → ℕ := fun u => if u = none then R.l x.1 + R.r x.1 else 0
    have hC : ∑ u ∈ L, C u ≤ 2 ^ i := by
      refine (Finset.sum_le_sum_of_subset (f := C) (Finset.subset_univ L)).trans ?_
      simpa [C] using hx.size.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right x.2 (R.bno ρ j)))
    refine (abs_sum L _).trans (le_trans ?_ (Nat.add_le_add_right hC _))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    cases u with
    | none => exact le_trans (Int.natAbs_sub_le _ _) (by simp [C])
    | some u => simp [C,val,f,n,name,wt]
  have hw : ∑ u ∈ L, (R.wt u).natAbs ≤ R.height := by
    refine (Finset.sum_le_sum_of_subset (f := fun u => (R.wt u).natAbs)
      (Finset.subset_univ L)).trans ?_
    rw [Fintype.sum_option]
    simp [wt,height]
  have hwG : ∑ u ∈ G, (R.wt u).natAbs ≤ R.height := by
    refine (Finset.sum_le_sum_of_subset (f := fun u => (R.wt u).natAbs)
      (Finset.subset_univ G)).trans ?_
    rw [Fintype.sum_option]
    simp [wt,height]
  rw [← hi] at hne ⊢
  refine low.trans_lt (hB (by unfold height; omega : 1 ≤ R.height)
    (hx.threshold.trans (Nat.le_add_right _ _)) L G R.wt n hw hwG ?_ ?_ hne)
  · intro u hu
    have a := ((interval_iff ..).mp (hx.mem (R.name u))).2
    exact a.trans_le (schedule.mono.monotone
      (Nat.succ_le_succ (Nat.add_le_add_left (hmax u hu) _)))
  · intro u hu
    have a := ((interval_iff ..).mp (hx.mem (R.name u))).1.resolve_left (he u hu).ne'
    have h := hg j hj u hu
    apply le_trans _ a
    apply schedule.mono.monotone
    change x.2 + R.bno ρ j + 2 ≤ x.2 + R.bno ρ u
    omega

end ScheduledRow
end FixedQuery.Separation

-- From FixedQuery/SeparationAtom.lean
namespace FixedQuery.Separation.ScheduledRow
open Local Computable
open scoped Classical

variable {X V Y J : Type} {k : ℕ} [Primcodable Y]

def side (d : Bool) (a : ℤ) := if d then 0 ≤ a else a ≤ 0

omit schedule in
private theorem conjunction {P Q : Y → Prop} (p : ComputablePred P)
    (q : ComputablePred Q) : ComputablePred (fun y => P y ∧ Q y) := by
  refine ⟨inferInstance,(Primrec.and.to_comp.comp p.decide q.decide).of_eq ?_⟩
  intro y
  simp

omit schedule in
private theorem bounded (s : Finset J) (P : J → Y → Prop)
    (h : ∀ i, ComputablePred (P i)) : ComputablePred (fun y => ∀ i ∈ s, P i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨inferInstance,(const true).of_eq (by simp)⟩
  | @insert i t _ ih => exact (conjunction (h i) ih).of_eq fun _ => by simp

private def Difference (f : Y → ℤ) :=
  ∃ l r : Y → ℕ, Computable l ∧ Computable r ∧ ∀ y, f y = (l y : ℤ) - r y

omit schedule in
private theorem Difference.side_test {f : Y → ℤ} (h : Difference f) (d : Bool) :
    ComputablePred (fun y => side d (f y)) := by
  obtain ⟨l,r,hl,hr,e⟩ := h
  cases d
  · have c : ComputablePred (fun y => l y ≤ r y) :=
      ⟨inferInstance,Primrec.nat_le.decide.to_comp.comp hl hr⟩
    exact c.of_eq fun y => by simp [side,e]
  · have c : ComputablePred (fun y => r y ≤ l y) :=
      ⟨inferInstance,Primrec.nat_le.decide.to_comp.comp hr hl⟩
    exact c.of_eq fun y => by simp [side,e]

omit schedule in
private theorem Difference.sum (s : Finset J) {f : J → Y → ℤ} (h : ∀ i, Difference (f i)) :
    Difference (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,const 0,const 0,fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,ha,hb,e⟩ := h i
    obtain ⟨c,d,hc,hd,g⟩ := ih
    refine ⟨_,_,Primrec.nat_add.to_comp.comp ha hc,Primrec.nat_add.to_comp.comp hb hd,?_⟩
    intro y
    simp only [Finset.sum_insert hi,e,g]
    omega

variable (R : ScheduledRow X V k)

omit schedule in
private theorem test_arith [Primcodable X] (hl : Computable R.l) (hr : Computable R.r)
    {x : Y → X × ℕ} {ρ : Y → V → Point} (hx : Computable x) (hρ : Assignment ρ)
    (s : Finset (Slot k)) (d : Bool) :
    ComputablePred (fun y => side d (R.total s (x y).1 (ρ y))) := by
  apply Difference.side_test
  apply Difference.sum (f := fun i y => R.val (x y).1 (ρ y) i)
  rintro (_|i)
  · exact ⟨_,_,hl.comp (fst.comp hx),hr.comp (fst.comp hx),fun _ => rfl⟩
  have n := (hρ (R.v i)).2
  have z := R.B.comp.comp n
  refine ⟨_,_,Primrec.nat_mul.to_comp.comp (const (R.a i).toNat) z,
    Primrec.nat_mul.to_comp.comp (const (-R.a i).toNat) z,fun y => ?_⟩
  simp only [val,ScheduledData.term,Nat.cast_mul,← sub_mul,Int.toNat_sub_toNat_neg]

def localTest (s : Finset (Slot k)) (d : Bool) (x : X × ℕ) (ρ : V → Point) :=
  Tight (R.bno ρ) s ∧ (none ∈ s → (ρ R.o).block = 0) ∧ side d (R.total s x.1 ρ)

omit schedule in
private theorem test_correct [Primcodable X] (hl : Computable R.l) (hr : Computable R.r)
    {x : Y → X × ℕ} {ρ : Y → V → Point} (hx : Computable x) (hρ : Assignment ρ)
    (s : Finset (Slot k)) (d : Bool) :
    ComputablePred (fun y => R.localTest s d (x y) (ρ y)) := by
  apply conjunction
  · unfold Tight
    apply bounded s (fun i y => ∀ j ∈ s, R.bno (ρ y) i ≤ R.bno (ρ y) j + s.card)
    intro i
    apply bounded s (fun j y => R.bno (ρ y) i ≤ R.bno (ρ y) j + s.card)
    exact fun j => ⟨inferInstance,Primrec.nat_le.decide.to_comp.comp (hρ (R.name i)).1
      (Primrec.nat_add.to_comp.comp (hρ (R.name j)).1 (const s.card))⟩
  apply conjunction _ (R.test_arith hl hr hx hρ s d)
  by_cases h : none ∈ s
  · simp only [h,true_implies]
    exact ⟨inferInstance,Primrec.eq.decide.to_comp.comp (hρ R.o).1 (const 0)⟩
  · exact ⟨inferInstance,(const true).of_eq (by simp [h])⟩

omit schedule in
private theorem test_depends (s : Finset (Slot k)) (d : Bool) (x : X × ℕ)
    (ρ σ : V → Point) (h : ∀ j ∈ s, ρ (R.name j) = σ (R.name j)) :
    R.localTest s d x ρ ↔ R.localTest s d x σ := by
  have he : R.total s x.1 ρ = R.total s x.1 σ := by
    apply Finset.sum_congr rfl
    rintro (_|j) hj
    · rfl
    · rw [val,val,show ρ (R.v j) = σ (R.v j) from h _ hj]
  unfold localTest
  rw [he]
  refine and_congr ?_ (and_congr (forall_congr' (fun hj => ?_)) Iff.rfl)
  · exact forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => by rw [bno,bno,h i hi,h j hj]; rfl
  · rw [show ρ R.o = σ R.o from h none hj]

private theorem test_stable (s : Finset (Slot k)) (d : Bool) (x y : X × ℕ)
    (ρ σ : V → Point)
    (h : ∀ j ∈ s, Aligned (blocks R.base) 1 x y (ρ (R.name j)) (σ (R.name j))) :
    R.localTest s d x ρ ↔ R.localTest s d y σ := by
  by_cases hs : none ∈ s
  · have h₁ : 1 ≤ (ρ R.o).block := (h none hs).1
    have h₂ : 1 ≤ (σ R.o).block := (h none hs).2.1
    simp [localTest,hs,show (ρ R.o).block ≠ 0 by omega,show (σ R.o).block ≠ 0 by omega]
  have he : R.total s x.1 ρ = R.total s y.1 σ := by
    apply Finset.sum_congr rfl
    rintro (_|j) hj
    · exact (hs hj).elim
    · rw [val,val,show (ρ (R.v j)).index = (σ (R.v j)).index from (h _ hj).2.2.2]
  simp only [localTest,hs,false_implies,true_and,he]
  refine and_congr (forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => forall_congr' fun hj => ?_) Iff.rfl
  have eq (u) (hu : u ∈ s) : x.2 + R.bno ρ u = y.2 + R.bno σ u := (h u hu).2.2.1
  have := eq i hi
  have := eq j hj
  omega

noncomputable def localRow (s : Finset (Slot k)) (hs : s.Nonempty) (d : Bool) :
    Atom (blocks R.base) V where
  vars := s.toList.map R.name
  used := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨_,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩⟩
  rad := s.card
  height := 1
  test x ρ := decide (R.localTest s d x ρ)
  depends x ρ σ h := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact R.test_depends s d x ρ σ
      fun i hi => h _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
  narrow x ρ t i hi j hj := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    have near := (of_decide_eq_true t).1
    exact ⟨near u (Finset.mem_toList.mp hu) v (Finset.mem_toList.mp hv),
      near v (Finset.mem_toList.mp hv) u (Finset.mem_toList.mp hu)⟩
  stable x y ρ σ h := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    exact R.test_stable s d x y ρ σ
      fun i hi => h _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)

theorem localRow_effective [Primcodable X] (hl : Computable R.l) (hr : Computable R.r)
    (s : Finset (Slot k)) (hs : s.Nonempty) (d : Bool) :
    (R.localRow s hs d).Effective := by
  intro Y _ x ρ hx hρ
  exact (R.test_correct hl hr hx hρ s d).decide

end FixedQuery.Separation.ScheduledRow

-- From FixedQuery/SeparationPositive.lean
namespace FixedQuery.Separation
open Local

variable {X V J : Type} {k : ℕ} [Primcodable X]

namespace ScheduledRow

private def Written (R : ScheduledRow X V k) (P : X → (V → Point) → Prop) : Prop :=
  ∃ F : Formula (blocks R.base) V, F.Effective ∧
    ∀ x ρ, R.Good x ρ → (F.sat x ρ ↔ P x.1 ρ)

variable {R : ScheduledRow X V k} {P Q : X → (V → Point) → Prop}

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

omit schedule in
private theorem lex (d : Bool) (a b : ℤ)
    (h : b ≠ 0 → a.natAbs < b.natAbs) :
    (side d b ∧ (¬ side (!d) b ∨ side d a)) ↔ side d (b+a) := by
  cases d <;> simp [side] <;> omega

private def parts (S : Finset (Slot k)) :=
  S.ssubsets.filter (fun L => L.Nonempty ∧ (S \ L).Nonempty)

private theorem written_rows (hB : R.B.Split) (hl : Computable R.l) (hr : Computable R.r)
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

end ScheduledRow

/-- Uniform in the stage and in all actual point assignments. The origin
need not be a fresh variable. Coefficients and variable names may repeat. -/
theorem scheduled_positive (base : X) {B : ScheduledData} (hB : B.Split) (a : Fin k → ℤ) (v : Fin k → V)
    (o : V) {l r : X → ℕ} (hl : Computable l) (hr : Computable r) :
    ∃ F : Formula (blocks base) V, F.Effective ∧ ∀ x s ρ,
      (∀ j, (ρ j).index ∈ (blocks base).cells (x,s) (ρ j).block) →
      (ρ o).block = 0 → B.start (1 + ∑ j, (a j).natAbs) ≤ s →
      l x + r x ≤ 2 ^ s →
      (F.sat (x,s) ρ ↔ 0 ≤ (l x : ℤ) - r x + ScheduledData.linear B a (fun j => (ρ (v j)).index)) := by
  let R : ScheduledRow X V k := ⟨base,B,a,v,o,l,r⟩
  obtain ⟨F,hF,h⟩ := ScheduledRow.written_rows (R := R) hB hl hr Finset.univ
    ⟨none,Finset.mem_univ _⟩ true
  refine ⟨F,hF,fun x s ρ hm ho ht hc => ?_⟩
  have e := h (x,s) ρ ⟨hm,ho,ht,hc⟩
  dsimp only at e
  rw [ScheduledRow.total,Fintype.sum_option] at e
  exact e

end FixedQuery.Separation

-- From FixedQuery/ToPoints.lean
namespace FixedQuery.ScheduledFront
open Local Separation Eliminate
variable {X A I V U : Type} [Primcodable X] {B : ScheduledData}

def seq (B : ScheduledData) (_ : Unit) (n : ℕ) : ℤ := ↑(B.f n)

def Good (b : X) (x : X) (s : ℕ) (ρ : V → Local.Point) :=
  ∀ j, (ρ j).index ∈ (blocks b).cells (x,s) (ρ j).block

def Translates (b : X) (f : X → (V → Local.Point) → Prop) (o : V) : Prop :=
  ∃ (l : X → ℕ) (p : Formula (blocks b) V), Computable l ∧ p.Effective ∧
    ∀ x s, l x ≤ s → ∀ ρ, Good b x s ρ → (ρ o).block = 0 →
      (p.sat (x,s) ρ ↔ f x ρ)

private theorem unary (b : X) (o i : V) {g : ℕ → Prop} (hg : ComputablePred g) :
    Translates b (fun _ ρ => g (ρ i).index) o := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hg
  let a : Atom (blocks b) V := {
    vars := [i]
    used := ⟨i, by simp⟩
    rad := 0
    height := 0
    test := fun _ ρ => f (ρ i).index
    depends := fun _ _ _ h => by rw [h i (by simp)]
    narrow := by
      intro _ ρ _ j hj k hk
      simp only [List.mem_singleton] at hj hk
      simp [hj,hk,Near]
    stable := fun _ _ _ _ h => congrArg f (h i (by simp)).2.2.2 }
  exact ⟨fun _ => 0,.atom a,Computable.const 0,fun _ h => hf.comp (h i).2,
    fun _ _ _ _ _ _ => Iff.rfl⟩

private theorem next (b : X) (o : V) {g : X → ℕ → (V → Local.Point) → Prop}
    (h : Translates b (fun x ρ => g x (ρ none).index (ρ ∘ some)) (some o)) :
    Translates b (fun x ρ => ∃ n, g x n ρ) o := by
  obtain ⟨l,p,hl,hp,e⟩ := h
  refine ⟨l,.ex p,hl,hp,?_⟩
  intro x s hs ρ hr ho
  have eq (k n : ℕ) (hm : n ∈ (blocks b).cells (x,s) k) :=
    e x s hs (Local.push ⟨k,n⟩ ρ) (by rintro (_|j); exact hm; exact hr j) ho
  unfold Formula.sat ExistsPoint
  constructor
  · rintro ⟨k,n,hm,hw⟩
    exact ⟨n,(eq k n hm).mp hw⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := cover_index b (x,s) n
    exact ⟨k,n,hk,(eq k n hk).mpr hn⟩

variable {g : U → ℕ → Prop} {u : X → A → ℕ}

def Represents (B : ScheduledData) (g : U → ℕ → Prop) (u : X → A → ℕ) (b : X)
    (p : Form Unit U A I) : Prop :=
  ∀ {V : Type} (o : V) (j : I → V), Translates b
    (fun x ρ => p.sat (seq B) g (fun a => (u x a : ℤ)) (fun i => (ρ (j i)).index)) o

/-- Only the atomic cases require new arithmetic. -/
theorem lift_atoms (b : X) (hg : ∀ a, ComputablePred (g a))
    (hpos : ∀ {J : Type} (t : Term Unit A J), Represents B g u b (.pos t))
    (hdvd : ∀ {J : Type} (d : ℕ) (hd : 0 < d) (t : Term Unit A J),
      Represents B g u b (.dvd d hd t)) (p : Form Unit U A I) : Represents B g u b p := by
  induction p with
  | pos t => exact hpos t
  | dvd d hd t => exact hdvd d hd t
  | test a i => exact fun o j => unary b o (j i) (hg a)
  | neg p ih =>
    intro V o j
    obtain ⟨l,q,hl,hq,e⟩ := ih o j
    exact ⟨l,.neg q,hl,hq,fun x s h ρ hr ho => not_congr (e x s h ρ hr ho)⟩
  | conj p r ih jh =>
    intro V o j
    obtain ⟨l,q,hl,hq,e⟩ := ih o j
    obtain ⟨m,w,hm,hw,e'⟩ := jh o j
    refine ⟨fun x => max (l x) (m x),.conj q w,
      Primrec.nat_max.to_comp.comp hl hm,⟨hq,hw⟩,?_⟩
    intro x s h ρ hr ho
    exact and_congr (e x s (le_of_max_le_left h) ρ hr ho)
      (e' x s (le_of_max_le_right h) ρ hr ho)
  | @ex J p ih =>
    intro V o j
    apply next (g := fun x n ρ => p.sat (seq B) g (fun a => (u x a : ℤ))
      (Eliminate.push n (fun i => (ρ (j i)).index))) b o
    have e (ρ : Option V → Local.Point) :
        Eliminate.push (ρ none).index (fun i => ((ρ ∘ some) (j i)).index) =
        fun i => (ρ (Option.map j i)).index := by funext i; cases i <;> rfl
    simp_rw [e]
    exact ih (some o) (Option.map j)

private def zeroBlock (b : X) : Formula (blocks b) (Option Empty) :=
  .word (.neg (.ex (.neg (.le (some none) none))))

omit [Primcodable X] in
private theorem zero_iff (b : X) (i : X × ℕ) (ρ : Option Empty → Local.Point) :
    (zeroBlock b).sat i ρ ↔ (ρ none).block = 0 := by
  change (¬∃ k : ℕ, ¬ (ρ none).block ≤ k) ↔ _
  exact ⟨fun h => Nat.eq_zero_of_le_zero (by by_contra hn; exact h ⟨0,hn⟩),
    fun h ⟨k,hk⟩ => hk (h ▸ Nat.zero_le _)⟩

theorem decide_form (b : X) {p : Form Unit U A Empty}
    (h : Represents B g u b p) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) := by
  obtain ⟨l,q,hl,hq,e⟩ := h (V := Option Empty) none Empty.elim
  have he : (zeroBlock b).Effective := trivial
  apply Suffix.point (.ex (.conj (zeroBlock b) q)) ⟨he,hq⟩ (cells_comp b) Computable.snd
    (choose := fun x => (x,l x)) (Computable.id.pair hl)
  intro x
  have eq (n) (hn : n ∈ (blocks b).cells (x,l x) 0) :
      q.sat (x,l x) (Local.push ⟨0,n⟩ Empty.elim) ↔
      p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim := by
    refine (e x (l x) le_rfl _ ?_ rfl).trans ?_
    · rintro (_|a)
      · exact hn
      · exact nomatch a
    · exact Iff.of_eq (congrArg (fun ν => p.sat (seq B) g (fun a => (u x a : ℤ)) ν)
        (funext fun a => nomatch a))
  constructor
  · intro hx
    have h0 := at_zero b (x,l x)
    exact ⟨0,0,h0,(zero_iff b _ _).mpr rfl,(eq 0 h0).mpr hx⟩
  · rintro ⟨k,n,hn,hk,hx⟩
    have h0 : k = 0 := (zero_iff b _ _).mp hk
    subst k
    exact (eq n hn).mp hx

end FixedQuery.ScheduledFront

-- From FixedQuery/Flatten.lean
namespace FixedQuery.Eliminate
omit schedule

private theorem linear_append {I : Type} {k m : ℕ} (B : ScheduledData)
    (a : Fin k → ℤ) (b : Fin m → ℤ) (v : Fin k → I) (w : Fin m → I) (ν : I → ℕ) :
    ScheduledData.linear B (Fin.append a b) (ν ∘ Fin.append v w) =
      ScheduledData.linear B a (ν ∘ v) + ScheduledData.linear B b (ν ∘ w) := by
  unfold ScheduledData.linear
  rw [Fin.sum_univ_add]
  simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem linear_scale {k : ℕ} (B : ScheduledData) (z : ℤ)
    (a : Fin k → ℤ) (x : Fin k → ℕ) :
    ScheduledData.linear B (fun i => z * a i) x = z * ScheduledData.linear B a x := by
  simp only [ScheduledData.linear, Finset.mul_sum, mul_assoc]

/-- Every term is an ordinary offset plus a fixed integer row. The offset
can be computed as two naturals even when ordinary variables are signed. -/
theorem Term.scheduled_flatten_of_difference {X A I : Type} [Primcodable X]
    (t : Term Unit A I) (B : ScheduledData) {u : X → A → ℤ}
    (hu : ∀ a, ∃ l r : X → ℕ, Computable l ∧ Computable r ∧
      ∀ x, u x a = (l x : ℤ) - r x) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (v : Fin k → I) (l r : X → ℕ),
      Computable l ∧ Computable r ∧ ∀ x ν,
        t.eval (fun _ n => (↑(B.f n) : ℤ)) (u x) ν =
          (l x : ℤ) - r x + ScheduledData.linear B a (ν ∘ v) := by
  induction t with
  | lit z =>
    refine ⟨0, Fin.elim0, Fin.elim0, _, _, Computable.const z.toNat,
      Computable.const (-z).toNat, fun x ν => ?_⟩
    simp only [Term.eval, ScheduledData.linear, Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | var i =>
    obtain ⟨l, r, hl, hr, h⟩ := hu i
    exact ⟨0, Fin.elim0, Fin.elim0, l, r, hl, hr,
      fun x ν => by simp [Term.eval, ScheduledData.linear, h]⟩
  | seq s i =>
    exact ⟨1, fun _ => 1, fun _ => i, _, _, Computable.const 0, Computable.const 0,
      fun x ν => by simp [Term.eval, ScheduledData.linear, ScheduledData.term]⟩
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
theorem Term.scheduled_flatten_signed {X A I : Type} [Primcodable X]
    (t : Term Unit A I) (B : ScheduledData) {u w : X → A → ℕ}
    (hu : ∀ a, Computable (fun x => u x a)) (hw : ∀ a, Computable (fun x => w x a)) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (v : Fin k → I) (l r : X → ℕ),
      Computable l ∧ Computable r ∧ ∀ x ν,
        t.eval (fun _ n => (↑(B.f n) : ℤ)) (fun i => (u x i : ℤ) - w x i) ν =
          (l x : ℤ) - r x + ScheduledData.linear B a (ν ∘ v) :=
  t.scheduled_flatten_of_difference B (u := fun x i => (u x i : ℤ) - w x i)
    (fun i => ⟨_, _, hu i, hw i, fun _ => rfl⟩)

/-- Flatten a fixed term on a computable natural-valued environment. -/
theorem Term.scheduled_flatten {X A I : Type} [Primcodable X] (t : Term Unit A I) (B : ScheduledData)
    {u : X → A → ℕ} (hu : ∀ a, Computable (fun x => u x a)) :
    ∃ (k : ℕ) (a : Fin k → ℤ) (v : Fin k → I) (l r : X → ℕ),
      Computable l ∧ Computable r ∧ ∀ x ν,
        t.eval (fun _ n => (↑(B.f n) : ℤ)) (fun i => (u x i : ℤ)) ν =
          (l x : ℤ) - r x + ScheduledData.linear B a (ν ∘ v) :=
  t.scheduled_flatten_of_difference B (u := fun x i => (u x i : ℤ))
    (fun i => ⟨_, _, hu i, Computable.const 0, fun _ => by simp⟩)

end FixedQuery.Eliminate

-- From FixedQuery/Residue.lean
namespace FixedQuery.Separation
open Local Computable
variable {X V : Type} [Primcodable X] {k : ℕ}
/-- The arithmetic congruence atom on the blocks point structure. -/
theorem scheduled_congruence (base : X) (B : ScheduledData) (a : Fin k → ℤ) (v : Fin k → V) (o : V)
    {l r : X → ℕ} (hl : Computable l) (hr : Computable r) (d : ℕ) (hd : 0 < d) :
    ∃ F : Formula (blocks base) V, F.Effective ∧ ∀ x s ρ, (ρ o).block = 0 →
      (F.sat (x,s) ρ ↔ (d : ℤ) ∣ (l x : ℤ) - r x +
        ScheduledData.linear B a (fun j => (ρ (v j)).index)) := by
  have hf : Computable (fun n : ℕ => B.f n) :=
    B.comp
  simpa only [ScheduledData.linear,ScheduledData.term] using
    congruence_family (blocks base) a v o hl hr (f := fun _ n => B.f n)
      (fun _ => hf) d hd

end FixedQuery.Separation

-- From FixedQuery/IndexForm.lean
namespace FixedQuery.ScheduledFront
open Local Separation Eliminate
variable {X A I U : Type} [Primcodable X] {B : ScheduledData}
    {g : U → ℕ → Prop} {u : X → A → ℕ}

theorem compare (b : X) (hB : B.Split) (hu : ∀ a, Computable (fun x => u x a))
    (t : Term Unit A I) : Represents B g u b (.pos t) := by
  intro V o j
  obtain ⟨k,a,v,l,r,hl,hr,e⟩ := t.scheduled_flatten B hu
  obtain ⟨F,hF,h⟩ := scheduled_positive b hB a (j ∘ v) o hl hr
  let c := B.start (1 + ∑ i, (a i).natAbs)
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
  obtain ⟨k,a,v,l,r,hl,hr,e⟩ := t.scheduled_flatten B hu
  obtain ⟨F,hF,h⟩ := scheduled_congruence b B a (j ∘ v) o hl hr d hd
  refine ⟨fun _ => 0,F,Computable.const 0,hF,?_⟩
  intro x s _ ρ _ ho
  refine (h x s ρ ho).trans ?_
  exact Iff.of_eq (congrArg (fun z : ℤ => (d : ℤ) ∣ z) (e x (fun i => (ρ (j i)).index)).symm)

theorem fixed_form (b : X) (hB : B.Split) (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a)) (p : Form Unit U A Empty) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) :=
  decide_form b (lift_atoms b hg (compare b hB hu) (divisible b hu) p)

end FixedQuery.ScheduledFront

-- From FixedQuery/FixedDecider.lean
namespace FixedQuery.ScheduledFront
open Eliminate
variable {X A U : Type} [Primcodable X] {B : ScheduledData} {g : U → ℕ → Prop} {u : X → A → ℕ}

theorem scheduled_query (b : X) (hB : B.Split) (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a)) (p : Query Unit U A Empty) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) := by
  apply (fixed_form b hB hg hu p.compile).of_eq
  exact fun _ => Query.sat_compile _ _ _ _ _

omit schedule in
theorem fixed_query (b : X) (hB : B.Cut) (hg : ∀ a, ComputablePred (g a))
    (hu : ∀ a, Computable (fun x => u x a)) (p : Query Unit U A Empty) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) := by
  obtain ⟨s,h⟩ := hB
  let : Schedule := s
  exact scheduled_query b h hg hu p

omit schedule in
theorem every_fixed_query (B : ScheduledData) (hB : B.Cut) {n : ℕ}
    (p : Query Unit Empty (Fin n) Empty) :
    ComputablePred (fun x : Fin n → ℕ =>
      p.sat (fun _ i => (↑(B.f i) : ℤ)) Empty.elim (fun a => (x a : ℤ)) Empty.elim) := by
  have coord (a : Fin n) : Computable (fun x : Fin n → ℕ => x a) := by
    exact (Primrec.vector_get.to_comp.comp Primrec.vector_ofFn'.to_comp
      (Computable.const a)).of_eq fun _ => List.Vector.get_ofFn _ _
  exact fixed_query (fun _ => 0) hB (fun a => nomatch a) coord p

end FixedQuery.ScheduledFront
