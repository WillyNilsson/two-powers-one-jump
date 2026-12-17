import FixedQuery.Emission
import FixedQuery.Asymptotic

/-!
# One arithmetic interface for the two fixed tagged systems

A row in `α` is a whole tagged raw tuple. The semantic hypothesis is the
marked construction of Section 6 for the two self-input emission relations.
All specializations below use the same coefficient family, including the
second compiler call. No representation theorem for arbitrary enumerable
relations is assumed as a Lean axiom.
-/

namespace FixedQuery.Interface

open Nat.Partrec (Code)
open First Emission Computable
open Encodable (encode)

/-- The transformation to label programs is effective, uniformly in c. -/
structure Specialization where
  program : Code → Code
  computable : Computable program
  exact : ∀ c v, Emitted (program c) v ↔ v.1 = true ∧ (c.eval v.2).Dom

theorem specialization_exists : Nonempty Specialization := by
  obtain ⟨p, hp, he⟩ := Emission.positive_programs
  exact ⟨⟨p, hp, he⟩⟩

def coefficient (B : ℕ) (p : Code) := B ^ encode p

theorem coefficient_computable (B : ℕ) : Computable (coefficient B) := by
  have hp : Computable (fun n : ℕ => B ^ n) := by
    let step (_ : ℕ) (u : ℕ × ℕ) := u.2 * B
    have h : Computable₂ step := Primrec.nat_mul.to_comp.comp (snd.comp snd) (const B)
    apply (Computable.nat_rec Computable.id (const 1) h).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change _ * B = B ^ (n + 1)
      rw [Nat.pow_succ]
      exact congrArg (· * B) ih
  exact hp.comp Computable.encode

/-- The two systems are collected in a tagged disjoint union F z.
The inherited presentation supplies computable testing and anchor access,
exact coverage, uniqueness for each (tag,label), and the anchor lower bound.
The digit argument supplies recovery of the label from the anchor within
a tag. Growth concerns every active raw coordinate, including the anchor. -/
structure Representation (B : ℕ) (α : Type) [Primcodable α] extends Presentation α where
  base : 2 ≤ B
  F : ℕ → System α
  at_power : ∀ p, system p = F (coefficient B p)
  supported : ∀ z x, (F z).valid x → ∃ p, z = coefficient B p
  decode : Computable₂ label
  anchor_label : ∀ p x y, (system p).valid x → (system p).valid y →
    (system p).tag x = (system p).tag y → (system p).anchor x = (system p).anchor y →
    label p x = label p y
  raw : α → List ℕ
  restricted : ∀ p x, (system p).valid x → ∀ v ∈ raw x, ∃ i : ℕ, v = i * B ^ i
  contains_anchor : ∀ p x, (system p).valid x → (system p).anchor x ∈ raw x
  growth : ∀ p k, ∃ t, ∀ x, (system p).valid x → t ≤ label p x →
    ∀ v ∈ raw x, ∃ i : ℕ, k ≤ i ∧ v = i * B ^ i

namespace Representation

variable {B : ℕ} {α : Type} [Primcodable α] (M : Representation B α)

theorem event_of_valid (p : Code) (x : α) (hx : (M.system p).valid x) :
    Emitted p ((M.system p).tag x, M.label p x) :=
  (M.hit _ _).mpr ⟨x, (M.spec _ _ _).mpr ⟨hx, rfl⟩⟩

theorem label_unique (p : Code) (x y : α) (hx : (M.system p).valid x)
    (hy : (M.system p).valid y) (ht : (M.system p).tag x = (M.system p).tag y)
    (hl : M.label p x = M.label p y) : x = y :=
  M.single (p, (M.system p).tag y, M.label p y) x y
    ((M.spec _ _ _).mpr ⟨hx, Prod.ext ht hl⟩) ((M.spec _ _ _).mpr ⟨hy, rfl⟩)

theorem perTag (z : ℕ) : (M.F z).PerTag := by
  intro x y hx hy ht ha
  obtain ⟨p, rfl⟩ := M.supported z x hx
  rw [← M.at_power] at hx hy ht ha
  exact M.label_unique p x y hx hy ht (M.anchor_label p x y hx hy ht ha)

variable (S : Specialization)

def key (B : ℕ) (S : Specialization) (c : Code) := coefficient B (S.program c)

theorem key_computable (B : ℕ) : Computable (key B S) :=
  (coefficient_computable B).comp S.computable

theorem positive (c : Code) (x : α) (hx : (M.F (key B S c)).valid x) :
    (M.F (key B S c)).tag x = true := by
  unfold key at *
  rw [← M.at_power] at hx ⊢
  exact ((S.exact c _).mp (M.event_of_valid _ _ hx)).1

def marked (c : Code) : Compiler.Marked c (M.F (key B S c)) := by
  unfold key
  rw [← M.at_power]
  refine ⟨M.label (S.program c), ?_, ?_, ?_⟩
  · intro t
    constructor
    · intro hd
      obtain ⟨x, hx⟩ := (M.hit _ _).mp ((S.exact c (true, t)).mpr ⟨rfl, hd⟩)
      obtain ⟨hv, he⟩ := (M.spec _ _ _).mp hx
      exact ⟨x, hv, congrArg Prod.snd he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((S.exact c _).mp (M.event_of_valid _ _ hx)).2
  · intro x y hx hy hl
    have h₁ := ((S.exact c _).mp (M.event_of_valid _ _ hx)).1
    have h₂ := ((S.exact c _).mp (M.event_of_valid _ _ hy)).1
    exact M.label_unique _ _ _ hx hy (h₁.trans h₂.symm) hl
  · intro x hx
    exact M.floor (S.program c, (M.system (S.program c)).tag x, M.label (S.program c) x) x
      ((M.spec _ _ _).mpr ⟨hx, rfl⟩)

/-- For the same two systems, the high-column condition of Section 7 is
equivalent to infinitude. Only the finite domain direction uses uniqueness. -/
theorem high_iff (c : Code) :
    (∀ k, ∃ x, (M.F (key B S c)).valid x ∧
      ∀ v ∈ M.raw x, ∃ i : ℕ, k ≤ i ∧ v = i * B ^ i) ↔ Runs.InfDomain c := by
  constructor
  · intro h
    apply (Compiler.all_iff (M.marked S c)).mp
    intro b
    obtain ⟨x, hx, hg⟩ := h b
    refine ⟨x, hx, ?_⟩
    unfold key at hx ⊢
    rw [← M.at_power] at hx ⊢
    obtain ⟨i, hi, he⟩ := hg _ (M.contains_anchor _ _ hx)
    rw [he]
    exact hi.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) M.base)))
  · intro h k
    unfold key
    rw [← M.at_power]
    obtain ⟨t, ht⟩ := M.growth (S.program c) k
    obtain ⟨i, hi, hd⟩ := h t
    obtain ⟨x, hx⟩ := (M.hit _ _).mp ((S.exact c (true, i)).mpr ⟨rfl, hd⟩)
    obtain ⟨hv, he⟩ := (M.spec _ _ _).mp hx
    exact ⟨x, hv, ht x hv (hi.trans_eq (congrArg Prod.snd he).symm)⟩

/-- Fix one effective transformation independently of all arithmetic data. -/
noncomputable def standard : Specialization := Classical.choice specialization_exists

noncomputable def specialize (B : ℕ) := key B standard

theorem specialize_computable (B : ℕ) : Computable (specialize B) :=
  key_computable standard B

variable [Nonempty α]

theorem line (c : Code) (b : ℕ) :
    (M.F (specialize B c)).answer true b ↔ Compiler.Line (M.F (specialize B c)) b :=
  (M.F _).only_positive (M.perTag _) (M.positive standard c) b

/-- Two compiler calls on coefficients of this one fixed family. -/
theorem two_calls (compile : ℕ → Code)
    (ok : ∀ z, Compiler.Decides (compile z) ((M.F z).answer true)) (c : Code) :
    0 ∈ Code.eval (compile (specialize B (Compiler.reject (compile (specialize B c))))) 0 ↔
      Runs.InfDomain c := by
  refine Compiler.two_calls (fun d => M.F (specialize B d)) (M.marked standard)
    (fun d => compile (specialize B d)) (fun d => ?_) c
  exact ⟨(ok _).total, fun n => ((ok _).spec n).trans (not_congr (M.line d n))⟩

open Filter Asymptotic

/-- Exact error rate on the same positive-only coefficients. -/
theorem minimax {length : ℕ → ℕ → ℕ} (hl : Computable₂ length)
    (grow : ∀ c, Tendsto (length (specialize B c)) atTop atTop) :
    (∀ A : Proposal, ∃ c, 1 / 2 ≤ rate M.F length A (specialize B c)) ∧
    (⨅ A : Proposal, worst M.F (specialize B) length A) = (1 : ℝ) / 2 ∧
    ∃ c : Code, (∀ b : ℕ, c.eval b = Part.some (1 - b % 2)) ∧
      worst M.F (specialize B) length (constant c) = 1 / 2 :=
  Asymptotic.minimax M.F _ (specialize_computable B) M.perTag (M.marked standard)
    (M.positive standard) hl grow

/-- The finite-prefix estimate also locates the bad coefficient in the
image of the effective specialization, without assuming growing lengths. -/
theorem family_lower {propose : ℕ → ℕ → Code} (hp : Computable₂ propose)
    {length : ℕ → ℕ → ℕ} (hl : Computable₂ length) :
    ∃ z C, (∃ e, z = specialize B e) ∧
      (∀ i j, i ≤ j → (M.F z).answer true j → (M.F z).answer true i) ∧
      ∀ N, ∃ s ≥ N, length z s ≤
        2 * Half.errors (Minimax.rejection (propose z s)) ((M.F z).answer true)
          (length z s) + C :=
  Minimax.family_lower M.F _ (specialize_computable B) M.perTag (M.marked standard)
    (M.positive standard) hp hl

end Representation

end FixedQuery.Interface
