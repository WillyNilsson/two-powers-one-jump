import Extensions.Substitution
import Extensions.Diagrams

/-! No labels, parity tags or separate index sort are needed to recover
the two power predicates from their union. The same translators work
for any two predicates satisfying the pullback identities. -/
namespace Extensions.Pooling

open Substitution FixedQuery Tarski Primrec

def paired (P Q : ℕ → Prop) : Signature := fun t x => if t = 3 then P x else Q x
def single (U : ℕ → Prop) : Signature := fun _ => U
def power (b x : ℕ) := ∃ i : ℕ, x = b^i
def two : Signature := paired (power 2) (power 3)

def weave (a b : ℕ → ℕ) (n : ℕ) :=
  if n % 2 = 0 then a (n/2) else b (n/2)

theorem even (a b : ℕ → ℕ) (n : ℕ) : weave a b (2*n) = a n := by
  simp [weave]

theorem odd (a b : ℕ → ℕ) (n : ℕ) : weave a b (2*n+1) = b n := by
  rw [weave,if_neg (by omega),show (2*n+1)/2=n by omega]

theorem union_range (a b : ℕ → ℕ) (x : ℕ) :
    (∃ i, x = weave a b i) ↔ (∃ i, x = a i) ∨ (∃ i, x = b i) := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold weave
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,(even a b i).symm⟩
    · exact ⟨_,(odd a b i).symm⟩

def sequence := weave (fun i => 2^i) (fun i => 3^i)
def pool : Signature := single (fun x => ∃ n, x = sequence n)

/-- An order-four integral recurrence, with values 1,1,2,3,4,9,... -/
theorem recurrence (n : ℕ) :
    sequence (n+4) + 6*sequence n = 5*sequence (n+2) := by
  obtain ⟨i,h⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
  rcases h with rfl | rfl
  · rw [show 2*i+4 = 2*(i+2) by omega,show 2*i+2 = 2*(i+1) by omega]
    simp only [sequence,even,pow_add]
    ring
  · rw [show 2*i+1+4 = 2*(i+2)+1 by omega,show 2*i+1+2 = 2*(i+1)+1 by omega]
    simp only [sequence,odd,pow_add]
    ring

private theorem pull {a b : ℕ} (ha : 1 < a) (cp : a.Coprime b) (x : ℕ) :
    (power a (a*x) ∨ power b (a*x)) ↔ power a x := by
  constructor
  · rintro (⟨_|i,e⟩ | ⟨i,e⟩)
    · have h : a ∣ 1 := ⟨x,by simpa using e.symm⟩
      have := Nat.eq_one_of_dvd_one h
      omega
    · rw [pow_succ'] at e
      exact ⟨i,Nat.eq_of_mul_eq_mul_left (by omega) e⟩
    · have := (cp.pow_right i).eq_one_of_dvd (show a ∣ b^i from ⟨x,e.symm⟩)
      omega
  · rintro ⟨i,rfl⟩
    exact Or.inl ⟨i+1,(pow_succ' _ _).symm⟩

theorem read_two (x : ℕ) : pool 3 (2*x) ↔ power 2 x := by
  dsimp only [pool,single,sequence]
  rw [union_range]
  exact pull (b := 3) (by decide) (by decide) x

theorem read_three (x : ℕ) : pool 3 (3*x) ↔ power 3 x := by
  dsimp only [pool,single,sequence]
  rw [union_range,or_comm]
  exact pull (b := 2) (by decide) (by decide) x

def twice (i : ℕ) :=
  Emit.ex (Emit.conj (Emit.add (i+1) (i+1) 0) (mem 3 0))

def thrice (i : ℕ) :=
  Emit.ex (Emit.conj (Emit.add (i+1) (i+1) 0)
    (Emit.ex (Emit.conj (Emit.add 1 (i+2) 0) (mem 3 0))))

theorem twice_pr : Primrec twice :=
  Emit.ex_comp.comp (Emit.conj_comp.comp (add_pr succ succ (const 0)) (const _))

theorem thrice_pr : Primrec thrice :=
  Emit.ex_comp.comp (Emit.conj_comp.comp (add_pr succ succ (const 0))
    (Emit.ex_comp.comp (Emit.conj_comp.comp
      (add_pr (const 1) (succ.comp succ) (const 0)) (const _))))

theorem twice_spec (R : Signature) (x i : ℕ) :
    holds R (twice i) x ↔ R 3 (2*lookup x i) := by
  simp [twice,ex,conj,add,mem3,two_mul]

theorem thrice_spec (R : Signature) (x i : ℕ) :
    holds R (thrice i) x ↔ R 3 (3*lookup x i) := by
  simp [thrice,ex,conj,add,mem3,show 3*lookup x i = lookup x i+lookup x i+lookup x i by omega]

theorem to_pool : Translates two pool := by
  let f (t i : ℕ) := cond (decide (t = 3)) (twice i) (thrice i)
  have hc : Primrec₂ f :=
    (Primrec.eq.decide.comp fst (const 3)).cond (twice_pr.comp snd) (thrice_pr.comp snd)
  apply translate hc
  intro t i x _ _ _ _
  by_cases h : t = 3
  · simp [f,h,twice_spec,read_two,two,paired]
  · simp [f,h,thrice_spec,read_three,two,paired]

theorem from_pool : Translates pool two := by
  let f (_ i : ℕ) := either (mem 3 i) (mem 7 i)
  have hc : Primrec₂ f := either_pr.comp ((mem_pr 3).comp snd) ((mem_pr 7).comp snd)
  apply translate hc
  intro t i x _ _ _ _
  rw [show f t i = _ from rfl,or_hold,mem3,mem7]
  dsimp only [pool,single,sequence]
  rw [union_range]
  simp [two,paired,power]

theorem same_degree (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth pool) ↔ Nat.RecursiveIn O (truth two)) ∧
    (Jump.Compiles O (holds pool) ↔ Jump.Compiles O (holds two)) :=
  ⟨⟨to_pool.decide,from_pool.decide⟩,⟨to_pool.compiler,from_pool.compiler⟩⟩

end Extensions.Pooling
