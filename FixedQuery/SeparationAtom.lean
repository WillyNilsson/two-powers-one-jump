import FixedQuery.SeparationCut

/-! Local row tests are stable away from the first block. The test for
a row involving the distinguished slot is guarded by its block being zero.
Signed arithmetic is evaluated with two ordinary computable natural sums. -/
namespace FixedQuery.Separation.Row
open Local Computable
open scoped Classical

variable {X V Y J : Type} {k : ℕ} [Primcodable Y]

def side (d : Bool) (a : ℤ) := if d then 0 ≤ a else a ≤ 0

private theorem conjunction {P Q : Y → Prop} (p : ComputablePred P)
    (q : ComputablePred Q) : ComputablePred (fun y => P y ∧ Q y) := by
  refine ⟨inferInstance,(Primrec.and.to_comp.comp p.decide q.decide).of_eq ?_⟩
  intro y
  simp

private theorem bounded (s : Finset J) (P : J → Y → Prop)
    (h : ∀ i, ComputablePred (P i)) : ComputablePred (fun y => ∀ i ∈ s, P i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨inferInstance,(const true).of_eq (by simp)⟩
  | @insert i t _ ih => exact (conjunction (h i) ih).of_eq fun _ => by simp

private def Difference (f : Y → ℤ) :=
  ∃ l r : Y → ℕ, Computable l ∧ Computable r ∧ ∀ y, f y = (l y : ℤ) - r y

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

variable (R : Row X V k)

private theorem test_arith [Primcodable X] (hl : Computable R.l) (hr : Computable R.r)
    {x : Y → X × ℕ} {ρ : Y → V → Point} (hx : Computable x) (hρ : Assignment ρ)
    (s : Finset (Slot k)) (d : Bool) :
    ComputablePred (fun y => side d (R.total s (x y).1 (ρ y))) := by
  apply Difference.side_test
  apply Difference.sum (f := fun i y => R.val (x y).1 (ρ y) i)
  rintro (_|i)
  · exact ⟨_,_,hl.comp (fst.comp hx),hr.comp (fst.comp hx),fun _ => rfl⟩
  have n := (hρ (R.v i)).2
  have z := Primrec.nat_mul.to_comp.comp n ((primrec_power R.B).to_comp.comp n)
  refine ⟨_,_,Primrec.nat_mul.to_comp.comp (const (R.a i).toNat) z,
    Primrec.nat_mul.to_comp.comp (const (-R.a i).toNat) z,fun y => ?_⟩
  simp only [val,Table.term,Nat.cast_mul,Nat.cast_pow,← sub_mul,Int.toNat_sub_toNat_neg]

def localTest (s : Finset (Slot k)) (d : Bool) (x : X × ℕ) (ρ : V → Point) :=
  Tight (R.bno ρ) s ∧ (none ∈ s → (ρ R.o).block = 0) ∧ side d (R.total s x.1 ρ)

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
    (h : ∀ j ∈ s, Aligned (dyadic R.base) 1 x y (ρ (R.name j)) (σ (R.name j))) :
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
    Atom (dyadic R.base) V where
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

end FixedQuery.Separation.Row
