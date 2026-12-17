import FixedQuery.Minimax
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Sharp asymptotic error on the positive specialization

The stage length may depend on the coefficient and may fluctuate. It only
has to tend to infinity separately at each coefficient in the subfamily.
Real division gives rate zero for a zero length, which eventually disappears.
-/

namespace FixedQuery.Asymptotic

open Filter Nat.Partrec
open scoped Classical

noncomputable def fraction (E L : ℕ → ℕ) (s : ℕ) : ℝ := (E s : ℝ) / L s

variable {E L : ℕ → ℕ}

private theorem lower_bound (E L : ℕ → ℕ) :
    atTop.IsCoboundedUnder (· ≤ ·) (fraction E L) :=
  (isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall
    (fun s => div_nonneg (Nat.cast_nonneg (E s)) (Nat.cast_nonneg (L s))))).isCoboundedUnder_le

private theorem upper_bound (h : ∀ s, E s ≤ L s) :
    atTop.IsBoundedUnder (· ≤ ·) (fraction E L) :=
  isBoundedUnder_of_eventually_le (a := (1 : ℝ)) (Eventually.of_forall
    (fun s => div_le_one_of_le₀ (Nat.cast_le.mpr (h s)) (Nat.cast_nonneg (L s))))

private theorem large (grow : Tendsto L atTop atTop) {d : ℝ} (hd : 0 < d) (c : ℝ) :
    ∀ᶠ s in atTop, 0 < (L s : ℝ) ∧ c < L s * d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c / d)
  apply (grow.eventually (eventually_gt_atTop n)).mono
  intro s hs
  exact ⟨Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs),
    (div_lt_iff₀ hd).mp (hn.trans (Nat.cast_lt.mpr hs))⟩

/-- A fixed additive loss on cofinally many prefixes vanishes in the limsup. -/
theorem cofinal_lower (h : ∀ s, E s ≤ L s) (grow : Tendsto L atTop atTop)
    {C : ℕ} (hits : ∀ N, ∃ s ≥ N, L s ≤ 2 * E s + C) :
    1 / 2 ≤ limsup (fraction E L) atTop := by
  apply (le_limsup_iff (lower_bound E L) (upper_bound h)).mpr
  intro y hy
  have late := large grow (show 0 < 1 - 2 * y by linarith) C
  have freq : ∃ᶠ s in atTop, L s ≤ 2 * E s + C := frequently_atTop.mpr hits
  apply (freq.and_eventually late).mono
  rintro s ⟨hs, hp, hd⟩
  have he : (L s : ℝ) ≤ 2 * (E s : ℝ) + C := by exact_mod_cast hs
  exact (lt_div_iff₀ hp).mpr (by linarith only [he, hd])

theorem eventual_upper (h : ∀ s, E s ≤ L s) (grow : Tendsto L atTop atTop)
    (bound : ∀ s, 2 * E s ≤ L s + 1) :
    limsup (fraction E L) atTop ≤ 1 / 2 := by
  apply (limsup_le_iff (lower_bound E L) (upper_bound h)).mpr
  intro y hy
  apply (large grow (show 0 < 2 * y - 1 by linarith) 1).mono
  rintro s ⟨hp, hd⟩
  have he : 2 * (E s : ℝ) ≤ (L s : ℝ) + 1 := by exact_mod_cast bound s
  exact (div_lt_iff₀ hp).mpr (by linarith only [he, hd])

/-- The parity program returns one on even inputs and zero on odd inputs. -/
theorem parity_code :
    ∃ c : Code, ∀ b : ℕ, c.eval b = Part.some (1 - b % 2) := by
  have p : Primrec (fun b : ℕ => 1 - b % 2) :=
    Primrec.nat_sub.comp (Primrec.const 1) (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp p.to_comp.partrec)
  exact ⟨c, fun b => congrFun hc b⟩


/-- The proposer is total and computable. Its guesses may be partial. -/
abbrev Proposal := { A : ℕ → ℕ → Code // Computable₂ A }

def constant (c : Code) : Proposal :=
  ⟨fun _ _ => c, Computable₂.mk (Computable.const c)⟩

variable {α : Type}

noncomputable def mistakes (F : ℕ → First.System α) (length : ℕ → ℕ → ℕ)
    (A : Proposal) (z s : ℕ) : ℕ :=
  Half.errors (Minimax.rejection (A.val z s)) ((F z).answer true) (length z s)

noncomputable def rate (F : ℕ → First.System α) (length : ℕ → ℕ → ℕ)
    (A : Proposal) (z : ℕ) : ℝ :=
  limsup (fraction (mistakes F length A z) (length z)) atTop

/-- Supremum over the image of the computable coefficient specialization.
No injectivity of the specialization is needed. -/
noncomputable def worst (F : ℕ → First.System α) (key : Code → ℕ)
    (length : ℕ → ℕ → ℕ) (A : Proposal) : ℝ :=
  ⨆ e : Code, rate F length A (key e)

private theorem mistakes_le (F : ℕ → First.System α) (length : ℕ → ℕ → ℕ)
    (A : Proposal) (z s : ℕ) : mistakes F length A z s ≤ length z s := by
  have aux (T : ℕ → Prop) (n : ℕ) : Half.count T n ≤ n :=
    (Finset.card_filter_le (Finset.range n) T).trans_eq (Finset.card_range n)
  exact aux _ _

private theorem rate_le_one (F : ℕ → First.System α) (length : ℕ → ℕ → ℕ)
    (A : Proposal) (z : ℕ) : rate F length A z ≤ 1 := by
  apply limsup_le_of_le (lower_bound _ _)
  exact Eventually.of_forall fun s =>
    div_le_one_of_le₀ (Nat.cast_le.mpr (mistakes_le F length A z s)) (Nat.cast_nonneg _)

variable [Nonempty α]

/-- Every proposer has a single specialized coefficient witnessing the lower bound. -/
theorem witness (F : ℕ → First.System α) (key : Code → ℕ) (hk : Computable key)
    (hs : ∀ z, (F z).PerTag)
    (marks : ∀ e, Compiler.Marked e (F (key e)))
    (pos : ∀ e x, (F (key e)).valid x → (F (key e)).tag x = true)
    {length : ℕ → ℕ → ℕ} (hl : Computable₂ length)
    (grow : ∀ e, Tendsto (length (key e)) atTop atTop) (A : Proposal) :
    ∃ e, 1 / 2 ≤ rate F length A (key e) := by
  have ha : Computable₂ (fun e => A.val (key e)) :=
    A.property.comp (hk.comp Computable.fst) Computable.snd
  have hL : Computable₂ (fun e => length (key e)) :=
    hl.comp (hk.comp Computable.fst) Computable.snd
  obtain ⟨e, C, hits⟩ := Minimax.lower (fun e => F (key e)) marks ha hL
  have eq : (F (key e)).answer true = Compiler.Line (F (key e)) :=
    funext fun b => propext ((F _).only_positive (hs _) (pos e) b)
  refine ⟨e, cofinal_lower (mistakes_le F length A (key e)) (grow e) (C := C) ?_⟩
  unfold mistakes
  rw [eq]
  exact hits

/-- The same parity guess attains the upper bound at every specialization. -/
theorem parity_upper (F : ℕ → First.System α) (key : Code → ℕ)
    (hs : ∀ z, (F z).PerTag)
    (pos : ∀ e x, (F (key e)).valid x → (F (key e)).tag x = true)
    {length : ℕ → ℕ → ℕ} (grow : ∀ e, Tendsto (length (key e)) atTop atTop)
    {c : Code} (hc : ∀ b : ℕ, c.eval b = Part.some (1 - b % 2)) :
    worst F key length (constant c) ≤ 1 / 2 := by
  have rej : Minimax.rejection c = fun b => b % 2 = 1 := by
    funext b
    apply propext
    rw [Minimax.rejection, hc, Part.mem_some_iff]
    omega
  apply ciSup_le
  intro e
  have eq : (F (key e)).answer true = Compiler.Line (F (key e)) :=
    funext fun b => propext ((F _).only_positive (hs _) (pos e) b)
  apply eventual_upper (mistakes_le F length (constant c) (key e)) (grow e)
  intro s
  change 2 * Half.errors (Minimax.rejection c) ((F (key e)).answer true) _ ≤ _
  rw [eq, rej]
  exact Minimax.upper _ _

/-- The sharp minimax value is attained by a constant computable proposer.
Lengths tend to infinity pointwise on the designated subfamily. -/
theorem minimax (F : ℕ → First.System α) (key : Code → ℕ) (hk : Computable key)
    (hs : ∀ z, (F z).PerTag)
    (marks : ∀ e, Compiler.Marked e (F (key e)))
    (pos : ∀ e x, (F (key e)).valid x → (F (key e)).tag x = true)
    {length : ℕ → ℕ → ℕ} (hl : Computable₂ length)
    (grow : ∀ e, Tendsto (length (key e)) atTop atTop) :
    (∀ A : Proposal, ∃ e, 1 / 2 ≤ rate F length A (key e)) ∧
    (⨅ A : Proposal, worst F key length A) = (1 : ℝ) / 2 ∧
    ∃ c : Code, (∀ b : ℕ, c.eval b = Part.some (1 - b % 2)) ∧
      worst F key length (constant c) = 1 / 2 := by
  have lower (A : Proposal) : 1 / 2 ≤ worst F key length A := by
    obtain ⟨e, he⟩ := witness F key hk hs marks pos hl grow A
    refine he.trans (le_ciSup (f := fun d => rate F length A (key d)) ?_ e)
    refine ⟨1, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact rate_le_one F length A (key d)
  obtain ⟨c, hc⟩ := parity_code
  have hupper := parity_upper F key hs pos grow hc
  have : Nonempty Proposal := ⟨constant c⟩
  refine ⟨witness F key hk hs marks pos hl grow,
    le_antisymm ((ciInf_le (f := worst F key length) ?_ (constant c)).trans hupper)
      (le_ciInf lower),
    c, hc, le_antisymm hupper (lower _)⟩
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact lower A

end FixedQuery.Asymptotic
