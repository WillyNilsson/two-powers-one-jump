import Extensions.Recurrences
import Extensions.Pooling

/-! Distinguish filtering the sequence at zero from replacing every
negative observation by a zero. The flag is fixed before compilation. -/
namespace Extensions.Clipping

open FixedQuery Substitution Recurrences Divisors Pooling Tarski Primrec
open scoped Classical

def observed (u : ℕ → ℤ) := single (fun x => ∃ n, (x : ℤ) = u n)
def padded (u : ℕ → ℤ) := single (fun x => ∃ n, x = clipped u n)

theorem filter_negative (u : ℕ → ℤ) : Translates (observed u) (padded u) := by
  let flag := decide (∃ i, u i = 0)
  let f (_ i : ℕ) := cond flag (mem 3 i) (Emit.conj (mem 3 i) (neg (Emit.const i 0)))
  have literal : Primrec (fun i => Emit.const i 0) :=
    code_pr.comp (const 2) (Primrec₂.natPair.comp Primrec.id (const 0))
  have hf : Primrec₂ f :=
    ((Primrec.const flag).cond (mem_pr 3) (Emit.conj_comp.comp (mem_pr 3) (neg_pr.comp literal))).comp snd
  apply translate hf
  intro t i x _ _ _ _
  have one : holds (padded u) (Emit.const i 0) x ↔ lookup x i = 0 := by
    rw [Emit.const,holds]
    simp [atomic]
  by_cases z : ∃ n, u n = 0
  · simp only [f,flag,decide_eq_true z,cond_true,mem3,padded,single,clipped,observed]
    constructor
    · rintro ⟨n,e⟩
      by_cases pos : 0 ≤ u n
      · exact ⟨n,by omega⟩
      obtain ⟨k,hk⟩ := z
      exact ⟨k,by omega⟩
    · rintro ⟨n,e⟩
      exact ⟨n,by omega⟩
  · simp only [f,flag,decide_eq_false z,cond_false,conj,mem3,not_hold,one]
    dsimp only [padded,single,clipped,observed]
    constructor
    · rintro ⟨⟨n,e⟩,ne⟩
      exact ⟨n,by omega⟩
    · rintro ⟨n,e⟩
      have ne : u n ≠ 0 := fun h => z ⟨n,h⟩
      exact ⟨⟨n,by omega⟩,by omega⟩

private theorem agrees (u : ℕ → ℤ) (hc : Computable (clipped u)) :
    holds (padded u) = ScheduledCode.sat (data (clipped u) hc) := by
  funext z x
  induction z using Nat.strong_induction_on generalizing x with
  | ind z ih =>
    cases z with
    | zero => rw [holds,ScheduledCode.sat]
    | succ k =>
      have hd := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have hi := (Nat.unpair_left_le k.unpair.2).trans_lt hd
      have hj := (Nat.unpair_right_le k.unpair.2).trans_lt hd
      rw [holds,ScheduledCode.sat]
      simp only [ih _ hd,ih _ hi,ih _ hj]
      rfl

/-- Every formula is decidable on all assignments. Truth and the compiler
for the exact nonnegative range are both bounded by the infinitude oracle. -/
theorem upper {r : ℕ} {u : ℕ → ℤ} {c : Fin r → ℤ} (h : Equation c u) (big : Content r u) :
    (∀ z, ∃ d, Compiler.Decides d (holds (observed u) z)) ∧
    ∀ O : Set (ℕ →. ℕ), Nat.RecursiveIn O Jump.infOracle →
      Jump.Compiles O (holds (observed u)) ∧ Nat.RecursiveIn O (truth (observed u)) := by
  have bounds (O : Set (ℕ →. ℕ)) (ho : Nat.RecursiveIn O Jump.infOracle) :
      Jump.Compiles O (holds (observed u)) ∧ Nat.RecursiveIn O (truth (observed u)) := by
    obtain ⟨a,b⟩ := (content_upper h big).2 O ho
    refine ⟨(filter_negative u).compiler ?_,(filter_negative u).decide ?_⟩
    · rwa [agrees u (clip_comp h)]
    · unfold truth
      rw [agrees u (clip_comp h)]
      exact b
  obtain ⟨d,_,ok⟩ := (bounds {Jump.infOracle} (.oracle _ (Set.mem_singleton _))).1
  exact ⟨fun z => ⟨d z,ok z⟩,bounds⟩

end Extensions.Clipping
