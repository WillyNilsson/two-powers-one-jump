import FixedQuery.EliminateSubst

/-!
# Candidate values from changing comparisons

The modulus product is a common period for every congruence atom.
If a comparison with coefficient a changes between y-q and y, its
signed value k at y has absolute value at most |a|q. Thus we can use
the candidate a(k-D)/a² for a term ay+D, avoiding a rounding operation.
-/

namespace FixedQuery.Eliminate.Form

variable {S U A I : Type} (f : S → ℕ → ℤ) (g : U → ℕ → Prop) (ρ : A → ℤ)

def disj (p r : Form S U A I) : Form S U A I := .neg (.conj (.neg p) (.neg r))

theorem sat_disj (ν : I → ℕ) (p r : Form S U A I) :
    (disj p r).sat f g ρ ν ↔ p.sat f g ρ ν ∨ r.sat f g ρ ν := by
  classical
  simp [disj,sat,Classical.or_iff_not_imp_left]

def upto (p : ℕ → Form S U A I) : ℕ → Form S U A I
  | 0 => p 0
  | k+1 => disj (upto p k) (p (k+1))

theorem sat_upto (ν : I → ℕ) (p : ℕ → Form S U A I) (k : ℕ) :
    (upto p k).sat f g ρ ν ↔ ∃ i ≤ k, (p i).sat f g ρ ν := by
  induction k with
  | zero => simp [upto]
  | succ k ih =>
    rw [upto,sat_disj,ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,Nat.le_succ_of_le hi,h⟩
      · exact ⟨_,le_rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · exact Or.inr h
      · exact Or.inl ⟨_,Nat.le_of_lt_succ lt,h⟩

def period {I : Type} : Form S U A I → ℕ
  | .pos _ | .test _ _ => 1
  | .dvd d _ _ => d
  | .neg r => period r
  | .conj r s => period r * period s
  | .ex r => period r

theorem period_pos (p : Form S U A I) : 0 < p.period := by
  induction p with
  | pos | test => exact Nat.zero_lt_one
  | dvd _ hd _ => exact hd
  | neg _ ih | ex _ ih => exact ih
  | conj _ _ ih ih' => exact Nat.mul_pos ih ih'

def candidate (t : Term S (Option A) I) (p : Form S U (Option A) I) (k : ℤ) :
    Form S U A I :=
  let d := t.coeff.natAbs * t.coeff.natAbs
  tryAt (max 1 d) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (.scale t.coeff (.add (.lit k) (.scale (-1) t.rest))) p

theorem candidate_sound (ν : I → ℕ) (t : Term S (Option A) I) (p : Form S U (Option A) I)
    (k : ℤ) (h : (candidate t p k).sat f g ρ ν) : ∃ y : ℕ, p.sat f g (push (y : ℤ) ρ) ν := by
  unfold candidate at h
  obtain ⟨y,_,hp⟩ := (sat_tryAt f g ρ ν _ _ _ _).mp h
  exact ⟨y,hp⟩

theorem candidate_complete (ν : I → ℕ) (t : Term S (Option A) I) (p : Form S U (Option A) I)
    (y : ℕ) (ha : t.coeff ≠ 0) (hp : p.sat f g (push (y : ℤ) ρ) ν) :
    (candidate t p (t.eval f (push (y : ℤ) ρ) ν)).sat f g ρ ν := by
  have ha' := Int.natAbs_pos.mpr ha
  have hd : 1 ≤ t.coeff.natAbs * t.coeff.natAbs := Nat.mul_pos ha' ha'
  unfold candidate
  apply (sat_tryAt f g ρ ν _ _ _ _).mpr
  refine ⟨y,?_,hp⟩
  simp only [Term.eval,max_eq_right hd,Int.natAbs_mul_self]
  rw [t.split]
  ring

def near (q : ℕ) (t : Term S (Option A) I) (p : Form S U (Option A) I) : Form S U A I :=
  upto (fun k => disj (candidate t p k) (candidate t p (-(k : ℤ)))) (t.coeff.natAbs * q)

theorem near_sound (ν : I → ℕ) (q : ℕ) (t : Term S (Option A) I) (p : Form S U (Option A) I)
    (h : (near q t p).sat f g ρ ν) : ∃ y : ℕ, p.sat f g (push (y : ℤ) ρ) ν := by
  rw [near,sat_upto] at h
  obtain ⟨k,_,hk⟩ := h
  rw [sat_disj] at hk
  exact hk.elim (candidate_sound f g ρ ν t p _) (candidate_sound f g ρ ν t p _)

theorem shifted (ν : I → ℕ) (q y : ℕ) (t : Term S (Option A) I) :
    t.eval f (push ((y : ℤ) - q) ρ) ν =
      t.eval f (push (y : ℤ) ρ) ν - t.coeff * (q : ℤ) := by
  rw [t.split,t.split f ρ ν (y : ℤ)]
  ring

theorem near_complete (ν : I → ℕ) (q y : ℕ) (t : Term S (Option A) I)
    (p : Form S U (Option A) I) (hp : p.sat f g (push (y : ℤ) ρ) ν)
    (h : ¬ (0 ≤ t.eval f (push ((y : ℤ) - q) ρ) ν ↔ 0 ≤ t.eval f (push (y : ℤ) ρ) ν)) :
    (near q t p).sat f g ρ ν := by
  rw [shifted] at h
  have ha : t.coeff ≠ 0 := by
    intro he
    simp [he] at h
  let k := t.eval f (push (y : ℤ) ρ) ν
  have hk : k.natAbs ≤ (t.coeff * (q : ℤ)).natAbs := by
    change ¬ (0 ≤ k - t.coeff * (q : ℤ) ↔ 0 ≤ k) at h
    omega
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hk
  rw [near,sat_upto]
  refine ⟨k.natAbs,hk,?_⟩
  rw [sat_disj]
  have good : (candidate t p k).sat f g ρ ν := candidate_complete f g ρ ν t p y ha hp
  rcases Int.natAbs_eq k with hk | hk
  · exact Or.inl (hk ▸ good)
  · exact Or.inr (hk ▸ good)

end FixedQuery.Eliminate.Form
