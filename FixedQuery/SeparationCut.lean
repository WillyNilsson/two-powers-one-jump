import FixedQuery.Separation

/-! Every nonlocal row splits into two smaller rows separated by at least
one unused block. The input contribution travels with the distinguished
slot, even when its numerical value is zero. -/
namespace FixedQuery.Separation
open Local

variable {X V J : Type} {k : ℕ}

def Tight (p : J → ℕ) (S : Finset J) :=
  ∀ i ∈ S, ∀ j ∈ S, p i ≤ p j + S.card

def Gap (p : J → ℕ) (L G : Finset J) :=
  ∀ i ∈ L, ∀ j ∈ G, p i + 1 < p j

theorem split [DecidableEq J] {p : J → ℕ} {S : Finset J} (h : ¬Tight p S) :
    ∃ L, L ⊂ S ∧ L.Nonempty ∧ (S \ L).Nonempty ∧ Gap p L (S \ L) := by
  unfold Tight at h
  push Not at h
  obtain ⟨i,hi,j,hj,hij⟩ := h
  have empty : ∃ t ≤ S.card, p j + t ∉ S.image p := by
    by_contra he
    have hc : (Finset.range (S.card+1)).card ≤ (S.image p).card :=
      Finset.card_le_card_of_injOn (fun t => p j + t) (by
        intro t ht
        exact by_contra fun no => he ⟨t,Nat.le_of_lt_succ (Finset.mem_range.mp ht),no⟩)
        (by intro a _ b _ heq; exact Nat.add_left_cancel heq)
    rw [Finset.card_range] at hc
    exact (Nat.not_succ_le_self _) (hc.trans Finset.card_image_le)
  obtain ⟨t,ht,he⟩ := empty
  have nz : 0 < t := Nat.pos_of_ne_zero (fun hh => he (Finset.mem_image.mpr ⟨j,hj,by simp [hh]⟩))
  let L := S.filter fun a => p a < p j + t
  have il : i ∉ L := by simp [L,show ¬ p i < p j + t by omega]
  exact ⟨L,Finset.filter_ssubset.mpr ⟨i,hi,by omega⟩,
    ⟨j,Finset.mem_filter.mpr ⟨hj,by omega⟩⟩,⟨i,Finset.mem_sdiff.mpr ⟨hi,il⟩⟩,by
      intro a ha b hb
      have lo := (Finset.mem_filter.mp ha).2
      obtain ⟨bs,bl⟩ := Finset.mem_sdiff.mp hb
      have eq : p b ≠ p j + t := fun e => he (Finset.mem_image.mpr ⟨b,bs,e⟩)
      have ge : ¬ p b < p j + t := fun e => bl (Finset.mem_filter.mpr ⟨bs,e⟩)
      omega⟩

abbrev Slot (k : ℕ) := Option (Fin k)

structure Row (X V : Type) (k : ℕ) where
  base : X
  B : ℕ
  a : Fin k → ℤ
  v : Fin k → V
  o : V
  l : X → ℕ
  r : X → ℕ

namespace Row

variable (R : Row X V k)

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
  | some i => R.a i * Table.term R.B (ρ (R.v i)).index

def total (S : Finset (Slot k)) (x : X) (ρ : V → Point) := ∑ j ∈ S, R.val x ρ j

structure Good (x : X × ℕ) (ρ : V → Point) : Prop where
  mem : ∀ j, (ρ j).index ∈ (dyadic R.base).cells x (ρ j).block
  origin : (ρ R.o).block = 0
  threshold : Table.width R.height 1 ≤ x.2
  size : R.l x.1 + R.r x.1 ≤ 2 ^ x.2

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
theorem dominates (hB : 2 ≤ R.B) {x : X × ℕ} {ρ : V → Point} (hx : R.Good x ρ)
    {L G : Finset (Slot k)} (hl : L.Nonempty) (hg : Gap (R.bno ρ) L G)
    (hne : R.total G x.1 ρ ≠ 0) :
    (R.total L x.1 ρ).natAbs < (R.total G x.1 ρ).natAbs := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image L (R.bno ρ) hl
  let i := x.2 + R.bno ρ j
  let n := fun u => (ρ (R.name u)).index
  let f := fun u => R.wt u * Table.term R.B (n u)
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
  rw [← hi] at hne ⊢
  refine low.trans_lt (Table.dyadic_separation hB (by unfold height; omega : 1 ≤ R.height)
    (hx.threshold.trans (Nat.le_add_right _ _)) L G R.wt n hw ?_ ?_ hne)
  · intro u hu
    have a := ((cells_iff ..).mp (hx.mem (R.name u))).2
    exact a.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (Nat.add_le_add_left (hmax u hu) _)))
  · intro u hu
    have a := ((cells_iff ..).mp (hx.mem (R.name u))).1.resolve_left (he u hu).ne'
    have h := hg j hj u hu
    apply le_trans _ a
    apply Nat.pow_le_pow_right (by decide)
    change x.2 + R.bno ρ j + 2 ≤ x.2 + R.bno ρ u
    omega

end Row
end FixedQuery.Separation
