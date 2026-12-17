import FixedQuery.Family
import FixedQuery.Half
import FixedQuery.Majority

/-! Half the prefix is the sharp asymptotic worst-case error for proposing
solvers of the initial-segment subfamily. In the lower bound even nonhalting
guesses are allowed. A missing rejection counts as success on a positive
input, making the error convention weaker than ordinary total correctness. -/
namespace FixedQuery.Minimax
open Nat.Partrec
open Computable
open scoped Classical

/-- The diagonal program halts on b if a stage at least b has a finite
certificate of the designated event. The matrix need not be monotone. -/
theorem cofinal_diagonal {M : Code × ℕ → ℕ → Bool} (h : Computable₂ M) :
    ∃ e : Code, Runs.InfDomain e ↔ ∀ n, ∃ s ≥ n, ∃ k, M (e,s) k = true := by
  let T (p : Code × ℕ) (u : ℕ) :=
    decide (p.2 ≤ u.unpair.1) && M (p.1,u.unpair.1) u.unpair.2
  have ht : Computable₂ T := by
    apply Computable₂.mk
    exact Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) (fst.comp (unpair.comp snd)))
      (h.comp ((fst.comp fst).pair (fst.comp (unpair.comp snd))) (snd.comp (unpair.comp snd)))
  have hp : Partrec₂ (fun e b => Runs.witness T (e,b)) := Runs.witness_partrec ht
  obtain ⟨e,he⟩ := Code.fixed_point₂ hp
  refine ⟨e,?_⟩
  have eq (b : ℕ) : (Code.eval e b).Dom ↔ ∃ s ≥ b, ∃ k, M (e,s) k = true := by
    rw [he]
    change (Runs.witness T (e,b)).Dom ↔ _
    rw [Runs.witness_dom]
    constructor
    · rintro ⟨u,hu⟩
      simp only [T,Bool.and_eq_true,decide_eq_true_iff] at hu
      exact ⟨_,hu.1,_,hu.2⟩
    · rintro ⟨s,hs,k,hk⟩
      exact ⟨Nat.pair s k,by simp [T,hs,hk]⟩
  constructor
  · intro inf n
    obtain ⟨b,hb,hd⟩ := inf n
    obtain ⟨s,hs,hk⟩ := (eq b).mp hd
    exact ⟨s,hb.trans hs,hk⟩
  · intro hits b
    exact ⟨b,le_rfl,(eq b).mpr (hits b)⟩

abbrev rejection (c : Code) (b : ℕ) := 0 ∈ Code.eval c b

/-- At one fixed program, there is a constant loss independent of stage.
For arbitrarily late stages at least (length - loss)/2 inputs have errors.
If the line is all positive the loss can be taken to be zero. -/
theorem lower {α : Type} (F : Code → First.System α)
    (marks : ∀ e, Compiler.Marked e (F e))
    {a : Code → ℕ → Code} {L : Code → ℕ → ℕ}
    (ha : Computable₂ a) (hL : Computable₂ L) :
    ∃ e C, ∀ N, ∃ s ≥ N, L e s ≤
      2 * Half.errors (rejection (a e s)) (Compiler.Line (F e)) (L e s) + C := by
  obtain ⟨e,diag⟩ := cofinal_diagonal (Majority.matrix_computable ha hL)
  refine ⟨e,?_⟩
  by_cases inf : Runs.InfDomain e
  · refine ⟨0,fun N => ?_⟩
    obtain ⟨s,hs,hm⟩ := diag.mp inf N
    exact ⟨s,hs,Half.many ((Majority.matrix_iff a L e s).mp hm)
      ((Compiler.all_iff (marks e)).mpr inf)⟩
  · have cut : ¬∀ b, Compiler.Line (F e) b := fun h =>
      inf ((Compiler.all_iff (marks e)).mp h)
    obtain ⟨n,hn⟩ := not_forall.mp cut
    have cap : ∀ b, Compiler.Line (F e) b → b < n := by
      rintro b ⟨x,hx,hb⟩
      exact Nat.lt_of_not_ge (fun h => hn ⟨x,hx,h.trans hb⟩)
    obtain ⟨m,hm⟩ := not_forall.mp (mt diag.mpr inf)
    refine ⟨2*n,fun N => ?_⟩
    let s := max m N
    refine ⟨s,le_max_right _ _,Half.few (Nat.lt_of_not_ge (fun h => ?_)) cap⟩
    exact hm ⟨s,le_max_left _ _,(Majority.matrix_iff a L e s).mpr h⟩

theorem upper {α : Type} (S : First.System α) (L : ℕ) :
    2 * Half.errors (fun b => b % 2 = 1) (Compiler.Line S) L ≤ L+1 := by
  apply Half.parity
  rintro i j h ⟨x,hx,hj⟩
  exact ⟨x,hx,h.trans hj⟩

/-- The lower bound survives on coefficients where the positive query
in the fixed two-answer family is an initial segment. -/
theorem family_lower {α : Type} [Nonempty α]
    (F : ℕ → First.System α) (key : Code → ℕ) (hk : Computable key)
    (hs : ∀ z, (F z).PerTag)
    (marks : ∀ c, Compiler.Marked c (F (key c)))
    (pos : ∀ c x, (F (key c)).valid x → (F (key c)).tag x = true)
    {propose : ℕ → ℕ → Code} (hp : Computable₂ propose)
    {length : ℕ → ℕ → ℕ} (hl : Computable₂ length) :
    ∃ z C, (∃ e, z = key e) ∧ (∀ i j, i ≤ j → (F z).answer true j → (F z).answer true i) ∧
      ∀ N, ∃ s ≥ N, length z s ≤
        2 * Half.errors (rejection (propose z s)) ((F z).answer true) (length z s) + C := by
  have hp' : Computable₂ (fun e => propose (key e)) := hp.comp (hk.comp fst) snd
  have hl' : Computable₂ (fun e => length (key e)) := hl.comp (hk.comp fst) snd
  obtain ⟨e,C,h⟩ := lower (fun e => F (key e)) marks hp' hl'
  refine ⟨key e,C,⟨e,rfl⟩,?_⟩
  have eq : (F (key e)).answer true = Compiler.Line (F (key e)) :=
    funext fun b => propext ((F _).only_positive (hs _) (pos e) b)
  rw [eq]
  refine ⟨?_,h⟩
  rintro i j hij ⟨x,hx,hj⟩
  exact ⟨x,hx,hij.trans hj⟩

end FixedQuery.Minimax
