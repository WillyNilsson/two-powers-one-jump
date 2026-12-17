import FixedQuery.EliminateSyntax

/-! Renaming under index quantifiers and substitution of a rational
candidate after clearing denominators in every comparison and modulus. -/

namespace FixedQuery.Eliminate

variable {S U A I J : Type} (f : S → ℕ → ℤ) (g : U → ℕ → Prop) (ρ : A → ℤ)

def Term.ren (r : I → J) : Term S A I → Term S A J
  | .lit z => .lit z
  | .var a => .var a
  | .seq s i => .seq s (r i)
  | .add t u => .add (t.ren r) (u.ren r)
  | .scale z t => .scale z (t.ren r)

theorem Term.eval_ren (ν : J → ℕ) (r : I → J) (t : Term S A I) :
    (t.ren r).eval f ρ ν = t.eval f ρ (ν ∘ r) := by
  induction t <;> simp_all [ren,eval]

def Form.ren {I J : Type} (r : I → J) : Form S U A I → Form S U A J
  | .pos t => .pos (t.ren r)
  | .dvd d hd t => .dvd d hd (t.ren r)
  | .test u i => .test u (r i)
  | .neg p => .neg (ren r p)
  | .conj p q => .conj (ren r p) (ren r q)
  | .ex p => .ex (ren (Option.map r) p)

theorem Form.sat_ren (ν : J → ℕ) (r : I → J) (p : Form S U A I) :
    (p.ren r).sat f g ρ ν ↔ p.sat f g ρ (ν ∘ r) := by
  induction p generalizing J with
  | pos t | dvd _ _ t => simp only [ren,sat,Term.eval_ren]
  | test => rfl
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _) (ih' _ _)
  | ex p ih =>
    simp only [ren,sat]
    apply exists_congr
    intro k
    rw [ih]
    have eq : push k ν ∘ Option.map r = push k (ν ∘ r) := by
      funext i
      cases i <;> rfl
    rw [eq]

theorem Term.eval_up (ν : I → ℕ) (k : ℕ) (t : Term S A I) :
    (t.ren some).eval f ρ (push k ν) = t.eval f ρ ν :=
  eval_ren f ρ (push k ν) some t

theorem Form.sat_up (ν : I → ℕ) (k : ℕ) (p : Form S U A I) :
    (p.ren some).sat f g ρ (push k ν) ↔ p.sat f g ρ ν :=
  sat_ren f g ρ (push k ν) some p

def Term.coeff : Term S (Option A) I → ℤ
  | .var none => 1
  | .add t u => t.coeff + u.coeff
  | .scale z t => z * t.coeff
  | _ => 0

def Term.rest : Term S (Option A) I → Term S A I
  | .lit z => .lit z
  | .var none => .lit 0
  | .var (some a) => .var a
  | .seq s i => .seq s i
  | .add t u => .add t.rest u.rest
  | .scale z t => .scale z t.rest

theorem Term.split (ν : I → ℕ) (y : ℤ) (t : Term S (Option A) I) :
    t.eval f (push y ρ) ν = t.coeff * y + t.rest.eval f ρ ν := by
  induction t with
  | lit z | seq => simp [eval,coeff,rest]
  | var a => cases a <;> simp [eval,coeff,rest,push]
  | add t u ih ih' => simp only [eval,coeff,rest,ih,ih']; ring
  | scale z t ih => simp only [eval,coeff,rest,ih]; ring

/-- After substitution of N/d this is d times the original term. -/
def Term.clear (d : ℕ) (N : Term S A I) (t : Term S (Option A) I) : Term S A I :=
  .add (.scale t.coeff N) (.scale d t.rest)

theorem Term.eval_clear (ν : I → ℕ) (d : ℕ) (N : Term S A I) {y : ℤ}
    (h : N.eval f ρ ν = d * y) (t : Term S (Option A) I) :
    (Term.clear d N t).eval f ρ ν = d * t.eval f (push y ρ) ν := by
  rw [clear,eval,eval,eval,h,t.split]
  ring

def Form.clear (d : ℕ) (hd : 0 < d) {I : Type} (N : Term S A I) :
    Form S U (Option A) I → Form S U A I
  | .pos t => .pos (Term.clear d N t)
  | .dvd m hm t => .dvd (d*m) (Nat.mul_pos hd hm) (Term.clear d N t)
  | .test u i => .test u i
  | .neg p => .neg (clear d hd N p)
  | .conj p q => .conj (clear d hd N p) (clear d hd N q)
  | .ex p => .ex (clear d hd (N.ren some) p)

theorem Form.sat_clear (ν : I → ℕ) (d : ℕ) (hd : 0 < d) (N : Term S A I) {y : ℤ}
    (h : N.eval f ρ ν = d * y) (p : Form S U (Option A) I) :
    (p.clear d hd N).sat f g ρ ν ↔ p.sat f g (push y ρ) ν := by
  have hd' : 0 < (d : ℤ) := by omega
  induction p with
  | pos t =>
    rw [clear,sat,sat,Term.eval_clear f ρ ν d N h t]
    exact mul_nonneg_iff_of_pos_left hd'
  | dvd m hm t =>
    rw [clear,sat,sat,Term.eval_clear f ρ ν d N h t,Int.natCast_mul]
    exact Int.mul_dvd_mul_iff_left hd'.ne'
  | test => rfl
  | neg _ ih => exact not_congr (ih _ _ h)
  | conj _ _ ih ih' => exact and_congr (ih _ _ h) (ih' _ _ h)
  | ex p ih =>
    simp only [clear,sat]
    exact exists_congr fun k => ih (push k ν) (N.ren some) ((N.eval_up f ρ ν k).trans h)

/-- The guards enforce a nonnegative integral candidate. The original
body is rechecked in full at that value, including all index quantifiers. -/
def Form.tryAt (d : ℕ) (hd : 0 < d) (N : Term S A I) (p : Form S U (Option A) I) :
    Form S U A I := .conj (.pos N) (.conj (.dvd d hd N) (p.clear d hd N))

theorem Form.sat_tryAt (ν : I → ℕ) (d : ℕ) (hd : 0 < d) (N : Term S A I)
    (p : Form S U (Option A) I) :
    (p.tryAt d hd N).sat f g ρ ν ↔
      ∃ y : ℕ, N.eval f ρ ν = d * (y : ℤ) ∧ p.sat f g (push (y : ℤ) ρ) ν := by
  simp only [tryAt,sat]
  constructor
  · rintro ⟨hn,⟨k,hk⟩,hp⟩
    have hk' : 0 ≤ k := Int.nonneg_of_mul_nonneg_right (hk ▸ hn) (by omega : 0 < (d : ℤ))
    refine ⟨k.toNat,?_⟩
    rw [Int.toNat_of_nonneg hk']
    exact ⟨hk,(p.sat_clear f g ρ ν d hd N hk).mp hp⟩
  · rintro ⟨y,hy,hp⟩
    exact ⟨hy.symm ▸ Int.mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg y),
      ⟨_,hy⟩,(p.sat_clear f g ρ ν d hd N hy).mpr hp⟩

end FixedQuery.Eliminate
