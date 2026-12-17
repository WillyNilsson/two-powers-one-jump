import FixedQuery.Raw
import FixedQuery.Interface

/-! All three consequences on the very same pair of numerical templates.
The arithmetic representation and its link to input formulas are hypotheses.
The choice of coefficient for a time bound is internal to the theorem. -/
namespace FixedQuery.Numerical
open First Raw Interface Interface.Representation Asymptotic Filter Nat.Partrec

variable {B n m : ℕ}

def rangeB (B t : ℕ) := ∃ i : ℕ, t = i * B ^ i

/-- The outstanding arithmetic construction supplies one family of pairs of
quantifier-free systems with fixed arities and designated anchor positions.
The bridge does not assert an effective compiler for finding those systems. -/
structure Realization (B n m : ℕ) extends Representation B (Event n m) where
  data : ℕ → Input n m
  link : ∀ z, F z = sys (data z) (rangeB B)

namespace Realization
variable (M : Realization B n m)

def win (z : ℕ) (j : Bool) (b : ℕ) (w : Bool → Fields n m) :=
  works (M.data z) (rangeB B) j b w

def yes (z b : ℕ) := ∃ w, M.win z true b w

theorem agrees (z : ℕ) : M.yes z = (M.F z).answer true := by
  rw [M.link z]
  exact funext fun b => propext (raw_iff _ _ _ b)

theorem every_coefficient (z b : ℕ) :
    (∃! q : Bool × (Bool → Fields n m), M.win z q.1 b q.2) ∧
    (M.yes z b ↔ ∀ w, ∃ x y,
      ¬ (matrix (M.data z) false).holds (rangeB B) (env b w x y)) := by
  have h := M.perTag z
  rw [M.link z] at h
  exact ⟨unique_raw _ _ h b, dual_raw _ _ h b⟩

theorem compile_lower (compiler : ℕ → Code)
    (ok : ∀ z, Compiler.Decides (compiler z) (M.yes z)) (e : Code) :
    0 ∈ Code.eval (compiler (specialize B (Compiler.reject (compiler (specialize B e))))) 0 ↔
      Runs.InfDomain e :=
  M.two_calls compiler (fun z => M.agrees z ▸ ok z) e

theorem hard_coefficient {sim : Simulator} {f : ℕ → ℕ}
    (hs : Computable₂ (fun p : ℕ × ℕ => sim p.1 p.2)) (hf : Computable f) :
    ∃ z, (∃ p : Code, z = coefficient B p) ∧
      (∀ j b w, M.win z j b w →
        f (bits b) < ((w true).l (M.data z).a).size ∨
        f (bits b) < ((w true).r (M.data z).d).size) ∧
      (∀ k c n₀ : ℕ, ¬∀ b, n₀ ≤ b → c * (1 + f (bits b)) ≤ allowance f b →
        ∃ bit, sim k b (allowance f b) = some bit ∧ (M.yes z b ↔ bit = true)) := by
  obtain ⟨p,_,_,size,cost⟩ := syntax_diagonal (rangeB B) M.toPresentation
    (fun p => M.data (coefficient B p))
    (fun p => (M.at_power p).trans (M.link _)) hs hf
  exact ⟨_,⟨p,rfl⟩,size,cost⟩

noncomputable def loss (length : ℕ → ℕ → ℕ) (A : Proposal) (z : ℕ) : ℝ :=
  limsup (fraction (fun s =>
    Half.errors (Minimax.rejection (A.val z s)) (M.yes z) (length z s))
    (length z)) atTop

noncomputable def risk (length : ℕ → ℕ → ℕ) (A : Proposal) : ℝ :=
  ⨆ e : Code, M.loss length A (specialize B e)

theorem sharp {length : ℕ → ℕ → ℕ} (hl : Computable₂ length)
    (grow : ∀ e, Tendsto (length (specialize B e)) atTop atTop) :
    (∀ A : Proposal, ∃ e, 1 / 2 ≤ M.loss length A (specialize B e)) ∧
    (⨅ A : Proposal, M.risk length A) = (1 : ℝ) / 2 ∧
    ∃ c : Code, (∀ b : ℕ, c.eval b = Part.some (1 - b % 2)) ∧
      M.risk length (constant c) = 1 / 2 := by
  have h : M.loss length = rate M.F length := by
    funext A z
    unfold loss rate
    rw [M.agrees z]
    rfl
  unfold risk
  rw [h]
  exact M.minimax hl grow

end Realization
end FixedQuery.Numerical
