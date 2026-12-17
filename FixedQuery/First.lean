import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size

/-! Selection, including ties between differently tagged candidates, and the
diagonal argument on a stream. The type α denotes whole tagged raw tuples.
The arithmetic construction of a stream is a separate problem. -/
namespace FixedQuery.First

structure System (α : Type) where
  valid : α → Prop
  tag : α → Bool
  anchor : α → ℕ

namespace System

variable {α : Type} (S : System α)

def Separated : Prop :=
  ∀ x y, S.valid x → S.valid y → S.anchor x = S.anchor y → x = y

def Cofinal : Prop := ∀ b, ∃ x, S.valid x ∧ b ≤ S.anchor x

def Eligible (b : ℕ) (x : α) : Prop := S.valid x ∧ b ≤ S.anchor x

def Least (b : ℕ) (x : α) : Prop :=
  S.Eligible b x ∧ ∀ y, S.Eligible b y → S.anchor x ≤ S.anchor y

/-- The original earlier-opposite-tag test. -/
def Old (j : Bool) (b : ℕ) (x : α) : Prop :=
  S.tag x = j ∧ S.Eligible b x ∧
  ∀ z, S.tag z ≠ j → S.Eligible b z → S.anchor x < S.anchor z

/-- The two universal guards of the proposed corollary. -/
def Guards (j : Bool) (b : ℕ) (x : α) : Prop :=
  S.Old j b x ∧ ∀ y, S.tag y = j → S.Eligible b y → S.anchor x ≤ S.anchor y

theorem guards_iff (hs : S.Separated) (j : Bool) (b : ℕ) (x : α) :
    S.Guards j b x ↔ S.tag x = j ∧ S.Least b x := by
  constructor
  · rintro ⟨⟨ht,hx,ho⟩,hm⟩
    refine ⟨ht,hx,fun y hy => ?_⟩
    by_cases h : S.tag y = j
    · exact hm y h hy
    · exact Nat.le_of_lt (ho y h hy)
  · rintro ⟨ht,hx,hm⟩
    refine ⟨⟨ht,hx,fun y hne hy => ?_⟩, fun y _ hy => hm y hy⟩
    apply Nat.lt_of_le_of_ne (hm y hy)
    exact fun eq => hne ((congrArg S.tag (hs x y hx.1 hy.1 eq)).symm.trans ht)

theorem least_of_exists {b : ℕ} (h : ∃ x, S.Eligible b x) : ∃ x, S.Least b x := by
  classical
  have he : ∃ n, ∃ x, S.Eligible b x ∧ S.anchor x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,heq⟩ := Nat.find_spec he
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [heq]
  exact Nat.find_min' he ⟨y,hy,rfl⟩

theorem least_unique (hs : S.Separated) {b : ℕ} {x y : α}
    (hx : S.Least b x) (hy : S.Least b y) : x = y :=
  hs x y hx.1.1 hy.1.1 (Nat.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

theorem same_answer (hs : S.Separated) (j : Bool) (b : ℕ) :
    (∃ x, S.Guards j b x) ↔ ∃ x, S.Old j b x := by
  constructor
  · exact fun ⟨x,hx⟩ => ⟨x,hx.1⟩
  · rintro ⟨x,_,hx,ho⟩
    obtain ⟨w,hw⟩ := S.least_of_exists ⟨x,hx⟩
    refine ⟨w,(S.guards_iff hs j b w).mpr ⟨?_,hw⟩⟩
    by_contra hne
    exact (Nat.not_lt_of_ge (hw.2 x hx)) (ho w hne hw.1)

/-- Exactly one full leading tuple and one winning tag, at every threshold. -/
theorem both_answers (hs : S.Separated) (hc : S.Cofinal) (b : ℕ) :
    ∃! p : Bool × α, S.Guards p.1 b p.2 := by
  obtain ⟨w,hw⟩ := S.least_of_exists (hc b)
  refine ⟨(S.tag w,w),(S.guards_iff hs _ b w).mpr ⟨rfl,hw⟩,?_⟩
  rintro ⟨j,x⟩ h
  obtain ⟨ht,hx⟩ := (S.guards_iff hs j b x).mp h
  have hX := S.least_unique hs hx hw
  exact Prod.ext (ht.symm.trans (congrArg S.tag hX)) hX

theorem complement (hs : S.Separated) (hc : S.Cofinal) (b : ℕ) :
    (∃ x, S.Guards true b x) ↔ ¬ ∃ x, S.Guards false b x := by
  obtain ⟨⟨j,x⟩,hx,hu⟩ := S.both_answers hs hc b
  constructor
  · rintro ⟨a,ha⟩ ⟨d,hd⟩
    exact Bool.noConfusion (congrArg Prod.fst ((hu (true,a) ha).trans (hu (false,d) hd).symm))
  · intro hn
    cases j
    · exact (hn ⟨x,hx⟩).elim
    · exact ⟨x,hx⟩

/-- A canonical sentinel when no eligible tuple exists. -/
def Pick (b : ℕ) : Option α → Prop
  | none => ∀ x, ¬S.Eligible b x
  | some x => S.Least b x

theorem pick_unique (hs : S.Separated) (b : ℕ) : ∃! x, S.Pick b x := by
  by_cases h : ∃ x, S.Eligible b x
  · obtain ⟨x,hx⟩ := S.least_of_exists h
    refine ⟨some x,hx,?_⟩
    rintro (_|y) hy
    · exact (hy x hx.1).elim
    · exact congrArg some (S.least_unique hs hy hx)
  · refine ⟨none, fun x hx => h ⟨x,hx⟩, ?_⟩
    rintro (_|y) hy
    · rfl
    · exact (h ⟨y, (show S.Least b y from hy).1⟩).elim

def Next : Option α → Option α → Prop
  | none, y => y = none
  | some x, y => S.Pick (S.anchor x + 1) y

def Pair (b : ℕ) (p : Option α × Option α) : Prop :=
  S.Pick b p.1 ∧ S.Next p.1 p.2

theorem pair_unique (hs : S.Separated) (b : ℕ) : ∃! p, S.Pair b p := by
  have hn : ∀ x, ∃! y, S.Next x y := by
    rintro (_|x)
    · exact ⟨none,rfl,fun _ h => h⟩
    · exact S.pick_unique hs _
  obtain ⟨x,hx,hu⟩ := S.pick_unique hs b
  obtain ⟨y,hy,hv⟩ := hn x
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  have he : z = x := hu _ hz
  subst z
  exact Prod.ext rfl (hv w hw)

end System
end FixedQuery.First
