import FixedQuery.First
import FixedQuery.Runs

/-! A compiler returning ordinary program codes can be used twice, adaptively,
to test infinitude. Program codes, partial evaluation and the second query
are concrete. The input hypothesis is a single-fold marked representation of
the halting domains. No computability assumption on the compiler is needed. -/
namespace FixedQuery.Compiler
open Nat.Partrec
open Code

abbrev INF := Runs.InfDomain

/-- 0 is rejection, every other output is acceptance. -/
structure Decides (c : Code) (P : ℕ → Prop) : Prop where
  total : ∀ n, (eval c n).Dom
  spec : ∀ n, 0 ∈ eval c n ↔ ¬P n

/-- Ignore the input and search the compiled code for its first rejection. -/
def reject (c : Code) : Code := .comp (.rfind' (.comp c .right)) .zero

theorem primitive_reject : Primrec reject :=
  primrec₂_comp.comp (primrec_rfind'.comp
    (primrec₂_comp.comp Primrec.id (Primrec.const Code.right))) (Primrec.const Code.zero)

theorem reject_iff {c : Code} {P : ℕ → Prop} (d : Decides c P) (k : ℕ) :
    (eval (reject c) k).Dom ↔ ∃ n, ¬P n := by
  let p : ℕ →. Bool := fun n => (fun m => decide (m = 0)) <$> eval c n
  have he : (eval (reject c) k).Dom ↔ (Nat.rfind p).Dom := by
    rw [reject, eval, eval]
    simp [eval, Nat.unpaired, p, pure, PFun.pure]
    have hb (n : ℕ) : (Part.some n >>= c.eval) = c.eval n := Part.bind_some n (fun k => c.eval k)
    simp only [hb]
  rw [he, Nat.rfind_dom]
  apply exists_congr
  intro n
  have ht : ∀ {m : ℕ}, m < n → (p m).Dom := fun {m} _ => d.total m
  rw [and_iff_left (@ht), ← d.spec]
  simp [p]

variable {α : Type}

/-- Labels are decoded values t. No assumption on how quickly the frame
is found is required, and no monotonicity of anchors as functions of t. -/
structure Marked (e : Code) (S : First.System α) where
  label : α → ℕ
  hit : ∀ t, (eval e t).Dom ↔ ∃ x, S.valid x ∧ label x = t
  single : ∀ x y, S.valid x → S.valid y → label x = label y → x = y
  floor : ∀ x, S.valid x → label x ≤ S.anchor x

def Line (S : First.System α) (b : ℕ) := ∃ x, S.Eligible b x

variable {e : Code} {S : First.System α} (M : Marked e S)
include M

theorem at_zero : Line S 0 ↔ ∃ t, (eval e t).Dom := by
  constructor
  · rintro ⟨x,hx,_⟩
    exact ⟨_,(M.hit _).mpr ⟨x,hx,rfl⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨x,hx,_⟩ := (M.hit t).mp ht
    exact ⟨x,hx,Nat.zero_le _⟩

theorem all_iff : (∀ b, Line S b) ↔ INF e := by
  classical
  constructor
  · intro h n
    by_contra hn
    have cap : ∀ k : ℕ, ∃ a, ∀ x, S.valid x → M.label x < k → S.anchor x ≤ a := by
      intro k
      induction k with
      | zero => exact ⟨0,fun _ _ hlt => (Nat.not_lt_zero _ hlt).elim⟩
      | succ k ih =>
        obtain ⟨a,ha⟩ := ih
        by_cases hit : (eval e k).Dom
        · obtain ⟨x,hx,he⟩ := (M.hit _).mp hit
          refine ⟨max a (S.anchor x),fun y hy hl => ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with eq|lt
          · rw [M.single y x hy hx (eq.trans he.symm)]
            exact le_max_right _ _
          · exact Nat.le_trans (ha y hy lt) (le_max_left _ _)
        · refine ⟨a,fun y hy hl => ha y hy ?_⟩
          have hne : M.label y ≠ k := fun he => hit ((M.hit _).mpr ⟨y,hy,he⟩)
          omega
    obtain ⟨a,ha⟩ := cap n
    obtain ⟨x,hx,hb⟩ := h (a+1)
    have hlt : M.label x < n :=
      Nat.lt_of_not_ge (fun hle => hn ⟨_,hle,(M.hit _).mpr ⟨x,hx,rfl⟩⟩)
    exact (Nat.not_lt_of_ge (ha x hx hlt)) hb
  · intro h b
    obtain ⟨t,ht,hv⟩ := h b
    obtain ⟨x,hx,rfl⟩ := (M.hit t).mp hv
    exact ⟨x,hx,Nat.le_trans ht (M.floor x hx)⟩

omit M in
/-- The second compiler call is on the code returned by the first call
after a primitive recursive transformation. Evaluate its result only at 0. -/
theorem two_calls (F : Code → First.System α)
    (marked : ∀ c, Marked c (F c)) (compile : Code → Code)
    (ok : ∀ c, Decides (compile c) (Line (F c))) (c : Code) :
    0 ∈ eval (compile (reject (compile c))) 0 ↔ INF c := by
  rw [(ok _).spec, at_zero (marked _), ← all_iff (marked c)]
  simp [reject_iff (ok c)]

omit M in
/-- Uniform preprocessing of any computable Π₂ matrix, followed by two
adaptive compiler queries. No uniformity of the auxiliary marks is used. -/
theorem arbitrary_matrix {X : Type} [Primcodable X]
    (F : Code → First.System α) (marked : ∀ c, Marked c (F c))
    (compile : Code → Code) (ok : ∀ c, Decides (compile c) (Line (F c)))
    {R : X × ℕ → ℕ → Bool} (hr : Computable₂ R) :
    ∃ g : X → Code, Computable g ∧ ∀ x,
      (∀ i, ∃ t, R (x,i) t = true) ↔
      0 ∈ eval (compile (reject (compile (g x)))) 0 := by
  obtain ⟨g,hg,h⟩ := Runs.piTwo_to_inf hr
  exact ⟨g,hg,fun x => (h x).trans (two_calls F marked compile ok _).symm⟩

end FixedQuery.Compiler
