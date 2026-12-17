import Extensions.Anchors

namespace Extensions.Towers

def step (x : ℕ) := (x+1)*(x+1)+3^x
def tower : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => step (tower k x)

theorem step_mono : Monotone step := fun _ _ h =>
  Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))
    (Nat.pow_le_pow_right (by decide) h)

theorem inc (x : ℕ) : x < step x :=
  (Nat.lt_succ_self _).trans_le ((Nat.le_mul_of_pos_right _ (Nat.succ_pos x)).trans
    (Nat.le_add_right _ _))

theorem heights (x : ℕ) : Monotone (fun k => tower k x) :=
  monotone_nat_of_le_succ (fun i => (inc (tower i x)).le)

theorem mono (k : ℕ) : Monotone (tower k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => step_mono (ih h)

theorem base (k x : ℕ) : x ≤ tower k x := heights x (Nat.zero_le k)

theorem compose (k l x : ℕ) : tower k (tower l x) = tower (l+k) x := by
  induction k <;> simp [tower, *]

def Dom (f : ℕ → ℕ) := ∃ k, ∀ x, f x ≤ tower k x

theorem input : Dom (fun x => x) := ⟨0,fun _ => le_rfl⟩
theorem const (a : ℕ) : Dom (fun _ => a) := by
  refine ⟨a,fun x => ?_⟩
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih => exact Nat.succ_le_of_lt (ih.trans_lt (inc _))

variable {f g : ℕ → ℕ}

theorem Dom.pair (hf : Dom f) (hg : Dom g) :
    ∃ k, ∀ x, f x ≤ tower k x ∧ g x ≤ tower k x := by
  obtain ⟨i,h⟩ := hf
  obtain ⟨j,l⟩ := hg
  exact ⟨i+j,fun x => ⟨(h x).trans (heights x (by omega)),(l x).trans (heights x (by omega))⟩⟩

theorem Dom.add (hf : Dom f) (hg : Dom g) : Dom (fun x => f x + g x) := by
  obtain ⟨k,h⟩ := hf.pair hg
  refine ⟨k+1,fun x => (Nat.add_le_add (h x).1 (h x).2).trans ?_⟩
  rw [tower,step]
  exact (by nlinarith : tower k x + tower k x ≤ (tower k x+1)*(tower k x+1)).trans
    (Nat.le_add_right _ _)

theorem Dom.mul (hf : Dom f) (hg : Dom g) : Dom (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := hf.pair hg
  exact ⟨k+1,fun x => (Nat.mul_le_mul (Nat.le_succ_of_le (h x).1)
    (Nat.le_succ_of_le (h x).2)).trans (Nat.le_add_right _ _)⟩

theorem Dom.exp (hf : Dom f) {b : ℕ} (p : 0 < b) (e : b ≤ 3) : Dom (fun x => b^(f x)) := by
  obtain ⟨k,h⟩ := hf
  exact ⟨k+1,fun x => ((Nat.pow_le_pow_right p (h x)).trans
    (Nat.pow_le_pow_left e _)).trans (Nat.le_add_left _ _)⟩

theorem Dom.comp (hf : Dom f) (hg : Dom g) : Dom (fun x => f (g x)) := by
  obtain ⟨i,h⟩ := hf
  obtain ⟨j,l⟩ := hg
  exact ⟨j+i,fun x => ((h _).trans (mono i (l x))).trans_eq (compose i j x)⟩

end Extensions.Towers
