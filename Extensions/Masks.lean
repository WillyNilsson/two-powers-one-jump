import Extensions.Pooling
import Extensions.Recurrences

/-! Masking by one affine progression can hide or preserve information.
All comparisons concern oracle computations on natural codes. -/
namespace Extensions.Masks

open FixedQuery Tarski Substitution Pooling Primrec
open scoped Classical

variable (P : ℕ → Prop)

def masked : Signature := single (fun x => (∃ i, P i ∧ i+i = x) ∨ ∃ i, i+i+1 = x)

theorem read_mask : Translates (single P) (masked P) := by
  apply translate (f := fun _ i => twice i) (twice_pr.comp snd)
  intro t i x _ _ _ _
  rw [twice_spec]
  simp only [masked,single]
  constructor
  · rintro (⟨j,hj,e⟩|⟨j,hj⟩)
    · rwa [show lookup x i = j by omega]
    · omega
  · exact fun h => Or.inl ⟨_,h,by omega⟩

private def oddCode (i : ℕ) :=
  Emit.ex (Emit.ex (Emit.ex (Emit.conj (Emit.add 2 2 1)
    (Emit.conj (Emit.const 0 1) (Emit.add 1 0 (i+3))))))

private theorem odd_spec (R : Signature) (x i : ℕ) :
    holds R (oddCode i) x ↔ ∃ n, n+n+1 = lookup x i := by
  have one (y) : holds R (Emit.const 0 1) y ↔ lookup y 0 = 1 := by
    rw [Emit.const,holds]
    simp [atomic]
  simp [oddCode,ex,conj,add,one]

theorem write_mask : Translates (masked P) (single P) := by
  let f (_ i : ℕ) :=
    either (Emit.ex (Emit.conj (mem 3 0) (Emit.add 0 0 (i+1)))) (oddCode i)
  have hc : Primrec oddCode := Emit.ex_comp.comp (Emit.ex_comp.comp (Emit.ex_comp.comp
    (Emit.conj_comp.comp (const _) (Emit.conj_comp.comp (const _)
      (add_pr (const 1) (const 0) (succ.comp (succ.comp succ)))))))
  have hf : Primrec₂ f := (either_pr.comp
    (Emit.ex_comp.comp (Emit.conj_comp.comp (const _) (add_pr (const 0) (const 0) succ))) hc).comp snd
  apply translate hf
  intro t i x _ _ _ _
  simp [f,or_hold,ex,conj,add,mem3,odd_spec,masked,single]

theorem mask_degree (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (masked P)) ↔ Nat.RecursiveIn O (truth (single P))) ∧
    (Jump.Compiles O (holds (masked P)) ↔ Jump.Compiles O (holds (single P))) :=
  ⟨⟨(read_mask P).decide,(write_mask P).decide⟩,⟨(read_mask P).compiler,(write_mask P).compiler⟩⟩

/-- An arithmetic progression woven with a repeated root. -/
def weighted (b : ℕ) := weave (fun i => 2*(i*b^i)) (fun i => 2*i+1)

theorem weighted_range (b : ℕ) :
    single (fun x => ∃ n, x = weighted b n) = masked (Numerical.rangeB b) := by
  funext t x
  apply propext
  dsimp only [single,weighted,masked,Numerical.rangeB]
  rw [union_range]
  apply or_congr
  · constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,by omega⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,by omega⟩
  · exact exists_congr fun _ => by omega

/-- (E²-b)²(E²-1)² annihilates both components. -/
theorem weighted_recurrence (b n : ℕ) :
    weighted b (n+8) + (b^2+4*b+1)*weighted b (n+4) + b^2*weighted b n =
      (2*b+2)*weighted b (n+6) + (2*b^2+2*b)*weighted b (n+2) := by
  obtain ⟨i,h⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
  rcases h with rfl | rfl
  · rw [show 2*i+8 = 2*(i+4) by omega,show 2*i+6 = 2*(i+3) by omega,
      show 2*i+4 = 2*(i+2) by omega,show 2*i+2 = 2*(i+1) by omega]
    simp only [weighted,even,pow_add]
    ring
  · rw [show 2*i+1+8 = 2*(i+4)+1 by omega,show 2*i+1+6 = 2*(i+3)+1 by omega,
      show 2*i+1+4 = 2*(i+2)+1 by omega,show 2*i+1+2 = 2*(i+1)+1 by omega]
    simp only [weighted,odd]
    ring

theorem standard (b : ℕ) : holds (single (Numerical.rangeB b)) = Tarski.sat b := by
  funext z x
  induction z using Nat.strong_induction_on generalizing x with
  | ind z ih =>
    cases z with
    | zero => rw [holds,Tarski.sat]
    | succ k =>
      have hd := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have hi := (Nat.unpair_left_le k.unpair.2).trans_lt hd
      have hj := (Nat.unpair_right_le k.unpair.2).trans_lt hd
      rw [holds,Tarski.sat]
      simp only [ih _ hd,ih _ hi,ih _ hj,atomic,single,Tarski.atom]

theorem weighted_degree (b : ℕ) (O : Set (ℕ →. ℕ)) :
    let R := single (fun x => ∃ n, x = weighted b n)
    (Nat.RecursiveIn O (truth R) ↔
      Nat.RecursiveIn O (fun z => Part.some (if Tarski.sat b z 0 then 0 else 1))) ∧
    (Jump.Compiles O (holds R) ↔ Jump.Compiles O (Tarski.sat b)) := by
  rw [weighted_range]
  have h := mask_degree (Numerical.rangeB b) O
  unfold truth at *
  rw [standard] at h
  exact h

end Extensions.Masks
