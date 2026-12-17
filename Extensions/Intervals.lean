import FixedQuery.SeparationCut
import Extensions.Batch

/-! The index cells need only be successive intervals of a computable
strictly increasing schedule. The allowance for the input remains 2^i. -/
namespace Extensions.Intervals

open FixedQuery Local Computable

class Schedule where
  edge : ℕ → ℕ
  comp : Computable edge
  mono : StrictMono edge

export Schedule (edge)

variable [S : Schedule] {X : Type}

private def chunk (s k : ℕ) : List ℕ :=
  let a := if k = 0 then 0 else edge (s+k)
  Batch.tab (edge (s+k+1)-a) (fun j => a+j)

def blocks (base : X) : Blocks (X × ℕ) where
  start := Prod.snd
  cells i k := chunk i.2 k
  base := (base,0)
  base_zero := rfl
  align i j k l hk hl h := by
    change i.2 + k = j.2 + l at h
    simp [chunk,show k ≠ 0 by omega,show l ≠ 0 by omega,h]

theorem interval_iff (base : X) (x : X × ℕ) (k n : ℕ) :
    n ∈ (blocks base).cells x k ↔
      (k = 0 ∨ edge (x.2+k) ≤ n) ∧ n < edge (x.2+k+1) := by
  change n ∈ chunk x.2 k ↔ _
  simp only [chunk, Batch.tab, List.mem_map, List.mem_range]
  split <;> constructor
  all_goals first | (rintro ⟨i,hi,he⟩; omega) | (intro h; exact ⟨n,by omega,by omega⟩) |
    (intro h; exact ⟨n - edge (x.2+k),by omega,by omega⟩)

theorem at_zero (base : X) (x : X × ℕ) : 0 ∈ (blocks base).cells x 0 :=
  (interval_iff ..).mpr ⟨.inl rfl,lt_of_lt_of_le (by simp only [id_eq]; omega) (S.mono.id_le _)⟩

theorem cover_index (base : X) (x : X × ℕ) (n : ℕ) :
    ∃ k, n ∈ (blocks base).cells x k := by
  have ex : ∃ k, n < edge (x.2+k+1) := ⟨n,lt_of_lt_of_le (by simp only [id_eq]; omega) (S.mono.id_le _)⟩
  let k := Nat.find ex
  refine ⟨k,(interval_iff ..).mpr ⟨?_,Nat.find_spec ex⟩⟩
  by_cases hk : k = 0
  · exact .inl hk
  · right
    have := Nat.find_min ex (show k-1 < k by omega)
    rw [show x.2 + (k-1) + 1 = x.2 + k by omega] at this
    exact le_of_not_gt this

theorem cells_comp [Primcodable X] (base : X) : Computable₂ (blocks base).cells := by
  have k : Computable (fun p : (X × ℕ) × ℕ => p.2) := snd
  have i := Primrec.nat_add.to_comp.comp (snd.comp fst) k
  have n : Computable (fun p : (X × ℕ) × ℕ =>
      if p.2 = 0 then 0 else edge (p.1.2 + p.2)) :=
    ((Primrec.eq.decide.to_comp.comp k (const 0)).cond (const 0) (S.comp.comp i)).of_eq
      fun _ => by simp [Bool.cond_decide]
  have m := Primrec.nat_sub.to_comp.comp (S.comp.comp (succ.comp i)) n
  exact Batch.tab_comp m (Primrec.nat_add.to_comp.comp (n.comp fst) snd)

end Extensions.Intervals
