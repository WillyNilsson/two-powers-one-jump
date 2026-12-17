import FixedQuery.Diagonal
import FixedQuery.Compiler

/-! Section 8. Uniform first-two selection on all coefficients, including the
empty system, equal anchors of different tags and a last event.
An Option is the canonical tagged record with unused fields set to zero.
The syntax translation into raw matrix constraints is outside this module. -/
namespace FixedQuery.First
namespace System
variable {α : Type} (S : System α)

def PerTag : Prop := ∀ x y, S.valid x → S.valid y → S.tag x = S.tag y →
    S.anchor x = S.anchor y → x = y

def keyed : System α where
  valid := S.valid
  tag := S.tag
  anchor := fun x => 2 * S.anchor x + (S.tag x).toNat

theorem keyed_sep (h : S.PerTag) : S.keyed.Separated := by
  intro x y hx hy he
  change 2 * S.anchor x + (S.tag x).toNat = 2 * S.anchor y + (S.tag y).toNat at he
  apply h x y hx hy
  · cases h₁ : S.tag x <;> cases h₂ : S.tag y <;> simp [h₁,h₂] at he <;> first | rfl | omega
  · cases h₁ : S.tag x <;> cases h₂ : S.tag y <;> simp [h₁,h₂] at he <;> omega

theorem order_key {x y : α} (h : S.anchor x < S.anchor y) :
    S.keyed.anchor x < S.keyed.anchor y := by
  simp only [keyed]
  cases S.tag x <;> cases S.tag y <;> simp <;> omega

theorem eligible_key {b : ℕ} {x : α} :
    S.keyed.Eligible (2*b) x ↔ S.Eligible b x := by
  simp only [Eligible, keyed]
  apply and_congr_right
  intro _
  cases S.tag x <;> simp
  omega

/-- Presence, default and lower bound in the quantifier-free part, exclusions
tested one raw competitor at a time. -/
def test (u : ℕ) (x : Option α) (w : α) : Prop :=
  match x with
  | none => ¬S.Eligible u w
  | some a => S.Eligible u a ∧ (S.Eligible u w → S.anchor a ≤ S.anchor w)

theorem pick_test [Nonempty α] (u : ℕ) (x : Option α) :
    S.Pick u x ↔ ∀ w, S.test u x w := by
  cases x with
  | none => rfl
  | some a =>
    obtain ⟨w⟩ := ‹Nonempty α›
    exact ⟨fun h z => ⟨h.1,h.2 z⟩,fun h => ⟨(h w).1,fun z => (h z).2⟩⟩

abbrev Records (α : Type) := Option α × Option α

def result (p : Records α) : Bool := p.1.elim false S.tag

def matrix (j : Bool) (b : ℕ) (p : Records α) (w : α) : Prop :=
  S.result p = j ∧ S.keyed.test (2*b) p.1 w ∧
  match p.1 with
  | none => p.2 = none
  | some a => S.keyed.test (S.keyed.anchor a + 1) p.2 w

def answer (j : Bool) (b : ℕ) := ∃ p, ∀ w, S.matrix j b p w

theorem matrix_iff [Nonempty α] (j : Bool) (b : ℕ) (p : Records α) :
    (∀ w, S.matrix j b p w) ↔ S.result p = j ∧ S.keyed.Pair (2*b) p := by
  obtain ⟨w⟩ := ‹Nonempty α›
  rcases p with ⟨_|x,y⟩
  · exact ⟨fun h => ⟨(h w).1,fun z => (h z).2.1,(h w).2.2⟩,
      fun h z => ⟨h.1,h.2.1 z,h.2.2⟩⟩
  · exact ⟨fun h => ⟨(h w).1,(pick_test _ _ _).mpr (fun z => (h z).2.1),
        (pick_test _ _ _).mpr (fun z => (h z).2.2)⟩,
      fun h z => ⟨h.1,(pick_test _ _ _).mp h.2.1 z,(pick_test _ _ _).mp h.2.2 z⟩⟩

/-- Unique winning bit and unique leading records for every system having
distinct anchors within each tag, including systems with no valid rows. -/
theorem total [Nonempty α] (hs : S.PerTag) (b : ℕ) :
    ∃! q : Bool × Records α, ∀ w, S.matrix q.1 b q.2 w := by
  obtain ⟨p,hp,hu⟩ := S.keyed.pair_unique (S.keyed_sep hs) (2*b)
  refine ⟨(S.result p,p),(S.matrix_iff _ _ _).mpr ⟨rfl,hp⟩,?_⟩
  rintro ⟨j,r⟩ h
  obtain ⟨he,hr⟩ := (S.matrix_iff j b r).mp h
  have eq := hu r hr
  exact Prod.ext (he.symm.trans (congrArg S.result eq)) eq

theorem dual [Nonempty α] (hs : S.PerTag) (b : ℕ) :
    S.answer true b ↔ ∀ p, ∃ w, ¬S.matrix false b p w := by
  classical
  obtain ⟨⟨j,r⟩,hr,hu⟩ := S.total hs b
  constructor
  · rintro ⟨p,hp⟩ t
    by_contra! h
    exact Bool.noConfusion (congrArg Prod.fst ((hu (true,p) hp).trans (hu (false,t) h).symm))
  · intro hn
    cases j
    · obtain ⟨w,hw⟩ := hn r
      exact (hw (hr w)).elim
    · exact ⟨r,hr⟩

theorem only_positive [Nonempty α] (hs : S.PerTag) (pos : ∀ x, S.valid x → S.tag x = true)
    (b : ℕ) : S.answer true b ↔ Compiler.Line S b := by
  obtain ⟨p,hp,hu⟩ := S.keyed.pair_unique (S.keyed_sep hs) (2*b)
  constructor
  · rintro ⟨⟨_|x,y⟩,h⟩
    · have h' : false = true := ((S.matrix_iff _ _ _).mp h).1
      contradiction
    · exact ⟨x,S.eligible_key.mp (((S.matrix_iff _ _ _).mp h).2.1).1⟩
  · rintro ⟨x,hx⟩
    refine ⟨p,(S.matrix_iff _ _ _).mpr ⟨?_,hp⟩⟩
    rcases p with ⟨_|a,y⟩
    · exact (hp.1 x (S.eligible_key.mpr hx)).elim
    · exact pos a hp.1.1.1

theorem keys_first (hs : S.Separated) {b : ℕ} {x : α} (h : S.Least b x) :
    S.keyed.Least (2*b) x := by
  refine ⟨S.eligible_key.mpr h.1,fun y hy => ?_⟩
  have he := S.eligible_key.mp hy
  rcases Nat.eq_or_lt_of_le (h.2 y he) with e|e
  · rw [hs x y h.1.1 he.1 e]
  · exact Nat.le_of_lt (S.order_key e)

theorem keys_second (hs : S.Separated) {x y : α} (hx : S.valid x)
    (h : S.Least (S.anchor x + 1) y) : S.keyed.Least (S.keyed.anchor x + 1) y := by
  refine ⟨⟨h.1.1,S.order_key h.1.2⟩,fun z hz => ?_⟩
  have hlt : S.anchor x < S.anchor z := by
    rcases Nat.lt_trichotomy (S.anchor x) (S.anchor z) with e|e|e
    · exact e
    · have he := hs x z hx hz.1 e
      subst z
      exact (Nat.not_succ_le_self _ hz.2).elim
    · exact (Nat.not_lt_of_ge (Nat.le_of_succ_le hz.2) (S.order_key e)).elim
  rcases Nat.eq_or_lt_of_le (h.2 z ⟨hz.1,hlt⟩) with e|e
  · rw [hs y z h.1.1 hz.1 e]
  · exact Nat.le_of_lt (S.order_key e)

end System
namespace Trace
variable {α : Type} [Nonempty α] {S : System α} (e : Trace S)
include e

omit [Nonempty α] in
theorem per_tag : S.PerTag := fun x y hx hy _ => e.separated x y hx hy

theorem actual (b : ℕ) :
    ∃ x y, S.Least b x ∧ S.Least (S.anchor x + 1) y ∧
      ∀ w, S.matrix (S.tag x) b (some x,some y) w := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,_⟩ := e.unique_next b
  exact ⟨x,y,hx,hy,(S.matrix_iff _ _ _).mpr ⟨rfl,S.keys_first e.separated hx,
    S.keys_second e.separated hx.1.1 hy⟩⟩

theorem preserves (j : Bool) (b : ℕ) :
    S.answer j b ↔ ∃ x, S.Guards j b x := by
  obtain ⟨x,y,hx,_,hw⟩ := e.actual b
  obtain ⟨_,_,u⟩ := S.total e.per_tag b
  constructor
  · rintro ⟨p,hp⟩
    have eq := (u (j,p) hp).trans (u (S.tag x, (some x,some y)) hw).symm
    exact ⟨x,(S.guards_iff e.separated _ _ _).mpr ⟨(congrArg Prod.fst eq).symm,hx⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨ht,hl⟩ := (S.guards_iff e.separated j b z).mp hz
    rw [← ht,S.least_unique e.separated hl hx]
    exact ⟨_,hw⟩

/-- All input sizes including b=0. The large value is an actual anchor of
the second tuple. No claim concerns minimal size over other presentations. -/
theorem winning_large (f : ℕ → ℕ)
    (hg : ∀ i, e.input (i+1) = advance f (S.anchor (e.row i)))
    (j : Bool) (b : ℕ) (p : System.Records α) (h : ∀ w, S.matrix j b p w) :
    ∃ x y, p = (some x,some y) ∧ f (bits b) < (S.anchor y).size := by
  obtain ⟨x,y,hx,hy,hw⟩ := e.actual b
  obtain ⟨_,_,u⟩ := S.total e.per_tag b
  have eq := (u (j,p) h).trans (u (S.tag x, (some x,some y)) hw).symm
  exact ⟨x,y,congrArg Prod.snd eq,e.every_next_is_large f hg hx hy⟩

omit [Nonempty α] e in
theorem schedule_often (k n : ℕ) : ∃ i, n ≤ i ∧ (Nat.unpair i).1 = k :=
  ⟨Nat.pair k n,Nat.right_le_pair _ _,by simp⟩

/-- No machine has correct outputs within a constant times 1+f(L) on every
sufficiently large input. The supplied simulator must report any output
within its allowance. -/
theorem no_bound (sim : Simulator) (f : ℕ → ℕ)
    (chosen : ∀ i, S.tag (e.row i) =
      flipOutput (sim (Nat.unpair i).1 (e.input i) (allowance f (e.input i))))
    (k c n : ℕ) :
    ¬∀ b, n ≤ b → c * (1 + f (bits b)) ≤ allowance f b →
      ∃ bit, sim k b (allowance f b) = some bit ∧ (S.answer true b ↔ bit = true) := by
  intro good
  obtain ⟨b,hb,hc,fail⟩ := e.counterstage sim f (fun i => (Nat.unpair i).1)
    schedule_often chosen k c n
  obtain ⟨bit,hbit,hans⟩ := good b hb hc
  have h := hans.symm.trans ((e.preserves _ _).trans (fail bit hbit))
  cases bit <;> simp at h

end Trace
end FixedQuery.First

namespace FixedQuery.First
open Nat.Partrec
/-- Transfer to that very same two-record syntax for a computable
specialization to programs with positive events only. The coefficient is
the parameter of the shared family, including on the second call. -/
theorem family_reduction {α X : Type} [Nonempty α] [Primcodable X]
    (F : ℕ → System α) (key : Code → ℕ) (hk : Computable key)
    (hs : ∀ z, (F z).PerTag)
    (marks : ∀ c, Compiler.Marked c (F (key c)))
    (pos : ∀ c x, (F (key c)).valid x → (F (key c)).tag x = true)
    (compile : ℕ → Code) (ok : ∀ z, Compiler.Decides (compile z) ((F z).answer true))
    {R : X × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    ∃ g : X → ℕ, Computable g ∧ ∀ x,
      (∀ i, ∃ t, R (x,i) t = true) ↔
      0 ∈ Code.eval (compile (key (Compiler.reject (compile (g x))))) 0 := by
  have hline : ∀ c, Compiler.Decides (compile (key c)) (Compiler.Line (F (key c))) := by
    intro c
    refine ⟨(ok _).total,fun n => ?_⟩
    rw [(ok _).spec,(F _).only_positive (hs _) (pos c)]
  obtain ⟨g,hg,h⟩ := Compiler.arbitrary_matrix (fun c => F (key c)) marks
    (fun c => compile (key c)) hline hr
  exact ⟨_,hk.comp hg,h⟩

end FixedQuery.First
