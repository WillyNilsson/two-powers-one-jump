import FixedQuery.Raw
import FixedQuery.Wiring
import Mathlib.Data.Fintype.EquivFin

/-!
# From indices to positive recurrence systems

Every index is stored as the adjacent pair of recurrence values at the
predecessor and at the index itself. All tests are compiled to homogeneous
comparisons between sums of the raw variables. When a reading determines a
nonnegative remainder, its use in a later row is justified relative to the
earlier tests. This keeps truncated subtraction out of the syntax.
-/
namespace FixedQuery.Wiring
open Anchor Raw

variable {X I J : Type} {B : ℕ}

/-- The only literal in a homogeneous linear term is zero. -/
inductive Hom : Term I → Prop
  | var (i : I) : Hom (.var i)
  | zero : Hom (.lit 0)
  | add {a b} (ha : Hom a) (hb : Hom b) : Hom (.add a b)

/-- A positive system uses strict order, equality and positive memberships
of individual variables. Negation only encodes strict order. -/
inductive Positive : Form I → Prop
  | eq {a b} (ha : Hom a) (hb : Hom b) : Positive (.eq a b)
  | lt {a b} (ha : Hom a) (hb : Hom b) : Positive (.neg (.le b a))
  | mem (i : I) : Positive (.mem (.var i))
  | both {F G} (hF : Positive F) (hG : Positive G) : Positive (.both F G)
  | block {k : ℕ} {F : Fin k → Form I} (h : ∀ i, Positive (F i)) : Positive (.block k F)

theorem Hom.ren {t : Term I} (h : Hom t) (f : I → J) : Hom (t.ren f) := by
  induction h with
  | var i => exact .var (f i)
  | zero => exact .zero
  | add _ _ a b => exact .add a b

theorem Positive.ren {F : Form I} (h : Positive F) (f : I → J) : Positive (F.ren f) := by
  induction h with
  | eq a b => exact .eq (a.ren f) (b.ren f)
  | lt a b => exact .lt (a.ren f) (b.ren f)
  | mem i => exact .mem (f i)
  | both _ _ a b => exact .both a b
  | block _ ih => exact .block ih

def repeatTerm (t : Term I) : ℕ → Term I
  | 0 => .lit 0
  | n+1 => .add (repeatTerm t n) t

theorem repeatTerm_val (t : Term I) (n : ℕ) (y : I → ℕ) :
    (repeatTerm t n).val y = n * t.val y := by
  induction n with
  | zero => simp [repeatTerm, Term.val]
  | succ n ih => rw [repeatTerm, Term.val, ih, Nat.succ_mul]

theorem Hom.repeatTerm {t : Term I} (h : Hom t) (n : ℕ) :
    Hom (Wiring.repeatTerm t n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact .add ih h

/-- Two terms implement the difference by moving the negative part to
the other side of a comparison. The identity only has to hold on D. -/
def Signed (ρ : X → I → ℕ) (D : X → Prop) (f : X → ℕ) : Prop :=
  ∃ l u : Term I, Hom l ∧ Hom u ∧ ∀ x, D x → f x + l.val (ρ x) = u.val (ρ x)

variable {ρ : X → I → ℕ} {D P Q : X → Prop} {S : Set (X → ℕ)}

private theorem Signed.zero : Signed ρ D (fun _ => 0) :=
  ⟨_, _, .zero, .zero, fun _ _ => rfl⟩

private theorem Signed.add {f g : X → ℕ} (a : Signed ρ D f) (b : Signed ρ D g) :
    Signed ρ D (fun x => f x + g x) := by
  obtain ⟨l,u,hl,hu,h⟩ := a
  obtain ⟨m,v,hm,hv,k⟩ := b
  refine ⟨_, _, .add hl hm, .add hu hv, fun x hx => ?_⟩
  rw [Term.val, Term.val, ← h x hx, ← k x hx]
  exact add_add_add_comm _ _ _ _

private theorem Signed.scale {f : X → ℕ} (a : Signed ρ D f) (n : ℕ) :
    Signed ρ D (fun x => n * f x) := by
  obtain ⟨l,u,hl,hu,h⟩ := a
  refine ⟨_, _, hl.repeatTerm n, hu.repeatTerm n, fun x hx => ?_⟩
  rw [repeatTerm_val, repeatTerm_val, ← Nat.mul_add, h x hx]

private theorem Signed.sum {k : ℕ} {f : Fin k → X → ℕ} (a : ∀ i, Signed ρ D (f i)) :
    Signed ρ D (fun x => ∑ i, f i x) := by
  induction k with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact .zero
  | succ k ih =>
    simp only [Fin.sum_univ_succ]
    exact (a 0).add (ih (f := fun i => f i.succ) fun i => a i.succ)

theorem signed_span (base : ∀ f ∈ S, Signed ρ D f)
    {f : X → ℕ} (hf : Span S f) : Signed ρ D f := by
  induction hf with
  | base h => exact base _ h
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale n _ h => exact h.scale n
  | sum _ h => exact .sum h

theorem signed_extra (base : ∀ f ∈ S, Signed ρ D f) :
    ∀ f ∈ Extra S P, Signed ρ (fun x => D x ∧ P x) f := by
  rintro f ⟨a,b,ha,hb,e⟩
  obtain ⟨l,u,hl,hu,h⟩ := signed_span base ha
  obtain ⟨m,v,hm,hv,k⟩ := signed_span base hb
  refine ⟨_, _, .add hu hm, .add hv hl, ?_⟩
  rintro x ⟨hx,px⟩
  rw [Term.val, Term.val, ← h x hx, ← k x hx, ← e x px]
  omega

/-- Comparisons of differences become comparisons of sums. -/
theorem compiled (U : ℕ → Prop) (base : ∀ f ∈ S, Signed ρ D f)
    (test : Checks S P) :
    ∃ F : Form I, Positive F ∧ ∀ x, D x → (F.holds U (ρ x) ↔ P x) := by
  induction test with
  | eq a b =>
    obtain ⟨l,u,hl,hu,h⟩ := signed_span base a
    obtain ⟨m,v,hm,hv,k⟩ := signed_span base b
    refine ⟨_, .eq (.add hu hm) (.add hv hl), fun x hx => ?_⟩
    rw [Form.holds, Term.val, Term.val, ← h x hx, ← k x hx]
    omega
  | lt a b =>
    obtain ⟨l,u,hl,hu,h⟩ := signed_span base a
    obtain ⟨m,v,hm,hv,k⟩ := signed_span base b
    refine ⟨_, .lt (.add hu hm) (.add hv hl), fun x hx => ?_⟩
    rw [Form.holds, Form.holds, Nat.not_le, Term.val, Term.val, ← h x hx, ← k x hx]
    omega
  | both _ _ h k =>
    obtain ⟨F,hF,a⟩ := h
    obtain ⟨G,hG,b⟩ := k
    exact ⟨_, .both hF hG, fun x hx => and_congr (a x hx) (b x hx)⟩
  | all _ h =>
    choose F hF hs using h
    exact ⟨_, .block hF, fun x hx => forall_congr' fun i => hs i x hx⟩
  | iff _ e h =>
    obtain ⟨F,hF,a⟩ := h
    exact ⟨F, hF, fun x hx => (a x hx).trans (e x)⟩

/-- The two positive memberships and three strict inequalities for one pair. -/
private def adjacent (B : ℕ) (j : J) : Form (J × Bool) :=
  let p := Term.var (j,false)
  let q := Term.var (j,true)
  .both (.mem p) (.both (.mem q) (.both (.neg (.le p (.lit 0)))
    (.both (.neg (.le q (repeatTerm p B))) (.neg (.le (repeatTerm p (2*B)) q)))))

private theorem adjacent_positive (B : ℕ) (j : J) : Positive (adjacent B j) :=
  .both (.mem _) (.both (.mem _) (.both (.lt .zero (.var _))
    (.both (.lt ((Hom.var _).repeatTerm _) (.var _))
      (.lt (.var _) ((Hom.var _).repeatTerm _)))))

private theorem adjacent_iff (B : ℕ) (j : J) (y : J × Bool → ℕ) :
    (adjacent B j).holds (fun t => ∃ k, t = term B k) y ↔
      PairRows B (y (j,false)) (y (j,true)) := by
  simp only [adjacent, Form.holds, repeatTerm_val, Term.val, Nat.not_le]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩, fun h => ⟨h.left,h.right,h.pos,h.lower,h.upper⟩⟩

theorem adjacent_block [Fintype J] (hB : 1 < B)
    (r : X → J → ℕ) (sur : Function.Surjective r) :
    ∃ F : Form (J × Bool), Positive F ∧ ∀ y,
      F.holds (fun t => ∃ k, t = term B k) y ↔
      ∃ x, y = packed B r x ∧ ∀ j, 3 ≤ r x j := by
  let e := (Fintype.equivFin J).symm
  refine ⟨.block _ (fun j => adjacent B (e j)), .block (fun _ => adjacent_positive _ _),
    fun y => ?_⟩
  rw [Form.holds, Equiv.forall_congr_right
    (q := fun j => (adjacent B j).holds (fun t => ∃ k, t = term B k) y) e]
  simp only [adjacent_iff, pair_iff hB]
  constructor
  · intro rows
    choose v hv using fun j => (rows j).exists
    obtain ⟨x, rfl⟩ := sur v
    refine ⟨x, ?_, fun j => (hv j).1⟩
    funext ⟨j,b⟩
    cases b
    · exact (hv j).2.1
    · exact (hv j).2.2
  · rintro ⟨x,rfl,hx⟩ j
    refine ⟨r x j, ⟨hx j, rfl, rfl⟩, fun m hm => ?_⟩
    exact (term_strictMono hB).injective hm.2.2.symm

theorem signed_basic (B : ℕ) (r : X → J → ℕ) :
    ∀ f ∈ Basic B r, Signed (packed B r) (fun x => ∀ j, 3 ≤ r x j) f := by
  rintro f ⟨i,rfl|rfl⟩
  · exact ⟨_, _, .zero, .var (i,true), fun _ _ => rfl⟩
  · refine ⟨_, _, (Hom.var (i,false)).repeatTerm B, .var (i,true), fun x hx => ?_⟩
    rw [repeatTerm_val, Term.val, Term.val]
    change B ^ r x i + B * term B (r x i - 1) = term B (r x i)
    generalize hm : r x i = m
    have hg : 3 ≤ m := hm ▸ hx i
    cases m with
    | zero => omega
    | succ k => rw [term_step, Nat.succ_sub_one, Nat.add_comm]

/-- Every variable is constrained to be a recurrence value and receives
an adjacent-pair guard. The two levels of linear tests give one fixed
positive system. The varying coefficient occurs in one additional equality. -/
theorem rows_positive [Fintype J] (hB : 1 < B) (r : X → J → ℕ) (sur : Function.Surjective r)
    (hp : Checks (Basic B r) P) (hq : Checks (Extra (Basic B r) P) Q)
    (i : J) {m : X → ℕ} (hm : Span (Basic B r) m) :
    ∃ (F : Raw.Form (J × Bool)) (l u : Raw.Term (J × Bool)),
      Positive F ∧ Hom l ∧ Hom u ∧ ∀ z (y : J × Bool → ℕ),
      (F.holds (fun t => ∃ k, t = term B k) y ∧ z * y (i,true) + l.val y = u.val y) ↔
      ∃ x, y = packed B r x ∧ (∀ j, 3 ≤ r x j) ∧ P x ∧ Q x ∧ z * term B (r x i) = m x := by
  let U := fun t => ∃ k, t = term B k
  have base := signed_basic B r
  obtain ⟨A,hA,a⟩ := adjacent_block hB r sur
  obtain ⟨F,hF,f⟩ := compiled U base hp
  obtain ⟨G,hG,g⟩ := compiled U (signed_extra base) hq
  obtain ⟨l,u,hl,hu,b⟩ := signed_span base hm
  refine ⟨_, l, u, .both hA (.both hF hG), hl, hu, fun z y => ?_⟩
  rw [Form.holds, Form.holds, a]
  constructor
  · rintro ⟨⟨⟨x,rfl,hx⟩,hf,hg⟩,hz⟩
    have px := (f x hx).mp hf
    refine ⟨x, rfl, hx, px, (g x ⟨hx,px⟩).mp hg, ?_⟩
    exact Nat.add_right_cancel (hz.trans (b x hx).symm)
  · rintro ⟨x,rfl,hx,px,qx,hz⟩
    refine ⟨⟨⟨x,rfl,hx⟩,(f x hx).mpr px,(g x ⟨hx,px⟩).mpr qx⟩, ?_⟩
    rw [← b x hx, ← hz]
    rfl

theorem rows [Fintype J] (hB : 1 < B) (r : X → J → ℕ) (sur : Function.Surjective r)
    (hp : Checks (Basic B r) P) (hq : Checks (Extra (Basic B r) P) Q)
    (i : J) {m : X → ℕ} (hm : Span (Basic B r) m) :
    ∃ (F : Raw.Form (J × Bool)) (l u : Raw.Term (J × Bool)), ∀ z (y : J × Bool → ℕ),
      (F.holds (fun t => ∃ k, t = term B k) y ∧ z * y (i,true) + l.val y = u.val y) ↔
      ∃ x, y = packed B r x ∧ (∀ j, 3 ≤ r x j) ∧ P x ∧ Q x ∧ z * term B (r x i) = m x := by
  obtain ⟨F,l,u,_,_,_,h⟩ := rows_positive hB r sur hp hq i hm
  exact ⟨F,l,u,h⟩

end FixedQuery.Wiring
