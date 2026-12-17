import Extensions.Degrees

/-! A minimal solution generates the whole solution space after clearing
denominators. This includes solutions with negative terms or transients. -/
namespace Extensions.Solutions

open Recurrences Content

variable {r : ℕ} {u v : ℕ → ℤ} {c : Fin r → ℤ}

private theorem fit (m : Content.Minimal r u) (v : ℕ → ℤ) (j : ℕ) (hj : j ≤ r) :
    ∃ (a : ℤ) (w : ℕ → ℤ), a ≠ 0 ∧ Span u (fun _ => True) w ∧
      ∀ i < j, w i = a*v i := by
  induction j with
  | zero => exact ⟨1,_,by decide,.nil,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    obtain ⟨a,w,na,hw,matchw⟩ := ih (by omega)
    have earlier : Content.Minimal (j+1) u := fun k hk => m k (hk.trans_le hj)
    obtain ⟨f,hf,z,nz⟩ := impulse earlier (Nat.succ_pos j)
    let w' (i : ℕ) := f j*w i - (w j - a*v j)*f i
    refine ⟨f j*a,w',mul_ne_zero nz na,.sub (.scale _ hw) (.scale _ hf),?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [w',z i (by omega),matchw i h,mul_assoc]
    · unfold w'; ring

theorem generate (eq : Equation c u) (m : Content.Minimal r u) (sol : Equation c v) :
    ∃ a : ℤ, a ≠ 0 ∧ Span u (fun _ => True) (fun n => a*v n) := by
  obtain ⟨a,w,na,hw,h⟩ := fit m v r le_rfl
  have ew := inherit_eq eq hw
  have e (i : ℕ) : w i = a*v i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < r
      · exact h i hi
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hi)
      rw [ew k,sol k,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih _ (Nat.add_lt_add_left j.isLt k),mul_left_comm]
  exact ⟨a,na,show Span u _ _ from (funext e : w = fun i => a*v i) ▸ hw⟩

/-- All sufficiently late terms are nonnegative new records. -/
def Records (u : ℕ → ℤ) (N : ℕ) :=
  ∀ i ≥ N, 0 ≤ u i ∧ ∀ j < i, u j < u i

def Growing (u : ℕ → ℤ) :=
  ∃ k, ∀ i ≥ k, u i < u (i+1)

theorem records (g : Growing u) : ∃ N, Records u N := by
  obtain ⟨k,h⟩ := g
  have bd (j : ℕ) : ∃ a : ℤ, 0 ≤ a ∧ ∀ i < j, u i ≤ a := by
    induction j with
    | zero => exact ⟨0,le_rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ j ih =>
      obtain ⟨a,b,c⟩ := ih
      refine ⟨max a (u j),by omega,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · exact (c i lt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨a,b,c⟩ := bd k
  have grow (i j : ℕ) (hi : k ≤ i) (hj : i ≤ j) :
      u i + (j:ℤ) ≤ u j + (i:ℤ) := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => have := h n (by omega); omega
  refine ⟨k+(a-u k).toNat+1,fun i hi => ?_⟩
  have := grow k i le_rfl (by omega)
  refine ⟨by omega,fun j hj => ?_⟩
  by_cases hk : j < k
  · have := c j hk; omega
  · have := grow j i (by omega) hj.le; omega

end Extensions.Solutions
