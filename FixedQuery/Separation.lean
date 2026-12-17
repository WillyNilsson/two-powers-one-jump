import FixedQuery.Table
import FixedQuery.LocalComputable

/-! Dyadic point blocks, with an independent stage coordinate on each input. -/
namespace FixedQuery.Separation
open Local

variable {X : Type}

private def chunk (s k : ℕ) : List ℕ :=
  let n := if k = 0 then 0 else 2 ^ (s+k)
  (List.range (2 ^ (s+k+1) - n)).map (fun j => n+j)

def dyadic (base : X) : Blocks (X × ℕ) where
  start := Prod.snd
  cells i k := chunk i.2 k
  base := (base,0)
  base_zero := rfl
  align i j k l hk hl h := by
    change i.2 + k = j.2 + l at h
    simp [chunk,show k ≠ 0 by omega,show l ≠ 0 by omega,h]

theorem cells_iff (base : X) (x : X × ℕ) (k n : ℕ) :
    n ∈ (dyadic base).cells x k ↔
      (k = 0 ∨ 2 ^ (x.2+k) ≤ n) ∧ n < 2 ^ (x.2+k+1) := by
  change n ∈ chunk x.2 k ↔ _
  simp only [chunk, List.mem_map, List.mem_range]
  split <;> constructor
  all_goals first | (rintro ⟨i,hi,he⟩; omega) | (intro h; exact ⟨n,by omega,by omega⟩) |
    (intro h; exact ⟨n - 2 ^ (x.2+k),by omega,by omega⟩)

theorem cells_zero (base : X) (x : X × ℕ) : 0 ∈ (dyadic base).cells x 0 :=
  (cells_iff ..).mpr ⟨.inl rfl,Nat.pow_pos (by decide)⟩

theorem cells_cover (base : X) (x : X × ℕ) (n : ℕ) : ∃ k, n ∈ (dyadic base).cells x k := by
  have ex : ∃ k, n < 2 ^ (x.2 + k + 1) :=
    ⟨n,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let k := Nat.find ex
  refine ⟨k,(cells_iff ..).mpr ⟨?_,Nat.find_spec ex⟩⟩
  by_cases hk : k = 0
  · exact .inl hk
  · right
    have := Nat.find_min ex (show k-1 < k by omega)
    rw [show x.2 + (k-1) + 1 = x.2 + k by omega] at this
    exact le_of_not_gt this

theorem primrec_power (B : ℕ) : Primrec (fun n : ℕ => B ^ n) := by
  open Primrec in
    have h : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 * B) :=
      nat_mul.comp (snd.comp snd) (const B)
    refine (((const 1).nat_rec h).comp Primrec.id Primrec.id).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change _ * B = B ^ (n + 1)
      rw [Nat.pow_succ]
      exact congrArg (· * B) ih

theorem dyadic_cells [Primcodable X] (base : X) : Computable₂ (dyadic base).cells := by
  open Primrec in
    have k : Primrec (fun p : (X × ℕ) × ℕ => p.2) := snd
    have i := nat_add.comp (snd.comp fst) k
    have n : Primrec (fun p : (X × ℕ) × ℕ =>
        if p.2 = 0 then 0 else 2 ^ (p.1.2 + p.2)) :=
      ((Primrec.eq.decide.comp k (const 0)).cond (const 0) ((primrec_power 2).comp i)).of_eq
        fun _ => by simp [Bool.cond_decide]
    have m := nat_sub.comp ((primrec_power 2).comp (succ.comp i)) n
    have step : Primrec₂ (fun p : (X × ℕ) × ℕ => fun j : ℕ =>
        (if p.2 = 0 then 0 else 2 ^ (p.1.2 + p.2)) + j) := nat_add.comp (n.comp fst) snd
    exact ((list_range.comp m).list_map step).to_comp

end FixedQuery.Separation
