import FixedQuery.EliminateJump

/-!
# Ordinary-variable elimination with arbitrary index alternation

Each recursive descent through a quantified index makes a fresh copy for
the candidate comparison. The body being rechecked is lifted through the
new binder, so its original quantifiers still have their full scope.
The transformation is defined on syntax and requires no decision oracle
or sequence evaluations.
-/

namespace FixedQuery.Eliminate

variable {S U A I : Type} (f : S → ℕ → ℤ) (g : U → ℕ → Prop) (ρ : A → ℤ)

namespace Form

/-- Search every comparison of r, including those beneath negations.
At each candidate, recheck p, which is the entire original body. -/
def search (q : ℕ) {I : Type} : Form S U (Option A) I → Form S U (Option A) I → Form S U A I
  | .pos t, p => near q t p
  | .dvd _ _ _, _ | .test _ _, _ => .neg (.pos (.lit 0))
  | .neg r, p => search q r p
  | .conj r s, p => disj (search q r p) (search q s p)
  | .ex r, p => .ex (search q r (p.ren some))

theorem search_sound (ν : I → ℕ) (q : ℕ) (r p : Form S U (Option A) I)
    (h : (search q r p).sat f g ρ ν) : ∃ y : ℕ, p.sat f g (push (y : ℤ) ρ) ν := by
  induction r with
  | pos t => exact near_sound f g ρ ν q t p h
  | dvd | test => simp [search,sat,Term.eval] at h
  | neg _ ih => exact ih _ _ h
  | conj _ _ ih ih' =>
    rw [search,sat_disj] at h
    exact h.elim (ih _ _) (ih' _ _)
  | ex _ ih =>
    rw [search,sat] at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨y,hy⟩ := ih _ _ hk
    exact ⟨y,(p.sat_up f g _ ν k).mp hy⟩

theorem search_complete (ν : I → ℕ) (q y : ℕ) (r p : Form S U (Option A) I)
    (hp : p.sat f g (push (y : ℤ) ρ) ν)
    (hd : r.period ∣ q)
    (h : ¬ (r.sat f g (push ((y : ℤ) - q) ρ) ν ↔ r.sat f g (push (y : ℤ) ρ) ν)) :
    (search q r p).sat f g ρ ν := by
  induction r with
  | pos t => exact near_complete f g ρ ν q y t p hp h
  | dvd d _ t =>
    apply False.elim
    apply h
    rw [sat,sat,shifted]
    have hm : (d : ℤ) ∣ t.coeff * (q : ℤ) :=
      Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd)
    rw [sub_eq_add_neg]
    exact Int.dvd_add_left (Int.dvd_neg.mpr hm)
  | test => exact (h Iff.rfl).elim
  | neg _ ih => exact ih _ _ hp hd (fun he => h (not_congr he))
  | conj r s ih ih' =>
    rw [search,sat_disj]
    by_cases hr : r.sat f g (push ((y : ℤ) - q) ρ) ν ↔ r.sat f g (push (y : ℤ) ρ) ν
    · exact Or.inr (ih' _ _ hp (dvd_trans (Nat.dvd_mul_left s.period r.period) hd)
        (fun hs => h (and_congr hr hs)))
    · exact Or.inl (ih _ _ hp (dvd_trans (Nat.dvd_mul_right r.period s.period) hd) hr)
  | ex r ih =>
    rw [search,sat]
    have diff : ∃ i : ℕ, ¬ (r.sat f g (push ((y : ℤ) - q) ρ) (push i ν) ↔
        r.sat f g (push (y : ℤ) ρ) (push i ν)) := by
      by_contra hn
      apply h
      rw [sat,sat]
      apply exists_congr
      intro i
      exact Classical.byContradiction fun hi => hn ⟨i,hi⟩
    obtain ⟨k,hk⟩ := diff
    exact ⟨k,ih (push k ν) (p.ren some) ((p.sat_up f g _ ν k).mpr hp) hd hk⟩

/-- Use all small natural numbers as well as comparison-derived candidates.
Including the endpoint of the finite interval duplicates at most one trial. -/
def eliminate (p : Form S U (Option A) I) : Form S U A I :=
  disj (upto (fun y => p.tryAt 1 Nat.zero_lt_one (.lit y)) p.period)
    (search p.period p p)

theorem sat_eliminate (ν : I → ℕ) (p : Form S U (Option A) I) :
    p.eliminate.sat f g ρ ν ↔ ∃ y : ℕ, p.sat f g (push (y : ℤ) ρ) ν := by
  classical
  rw [eliminate,sat_disj,sat_upto]
  constructor
  · rintro (⟨k,_,hk⟩ | h)
    · obtain ⟨y,_,hp⟩ := (sat_tryAt f g ρ ν _ _ _ _).mp hk
      exact ⟨y,hp⟩
    · exact search_sound f g ρ ν _ _ _ h
  · intro h
    let y := Nat.find h
    have hp : p.sat f g (push (y : ℤ) ρ) ν := Nat.find_spec h
    by_cases hy : y ≤ p.period
    · refine Or.inl ⟨y,hy,(sat_tryAt f g ρ ν _ _ _ _).mpr ⟨y,?_,hp⟩⟩
      simp [Term.eval]
    · refine Or.inr (search_complete f g ρ ν p.period y p p hp (dvd_refl _) ?_)
      intro he
      have hq := p.period_pos
      have hl : y - p.period < y := by omega
      apply Nat.find_min h hl
      rw [Int.natCast_sub (by omega : p.period ≤ y)]
      exact he.mpr hp

end Form

namespace Query

def compile {A I : Type} : Query S U A I → Form S U A I
  | .pos t => .pos t
  | .dvd d hd t => .dvd d hd t
  | .test u i => .test u i
  | .range s t =>
    let v := t.ren some
    let r := Term.seq s none
    .conj (.pos t) (.ex (.conj (.pos (.add v (.scale (-1) r)))
      (.pos (.add r (.scale (-1) v)))))
  | .neg p => .neg (compile p)
  | .conj p q => .conj (compile p) (compile q)
  | .ex p => .ex (compile p)
  | .value p => (compile p).eliminate

/-- Lemma 2.1, with arbitrary functions and predicates on indices.
There is no computability or separation hypothesis on these interpretations. -/
theorem sat_compile (ν : I → ℕ) (p : Query S U A I) :
    p.compile.sat f g ρ ν ↔ p.sat f g ρ ν := by
  induction p with
  | pos | dvd | test => rfl
  | range s t =>
    simp only [compile,Form.sat,sat,Term.eval,Term.eval_up,push]
    apply and_congr_right
    intro _
    apply exists_congr
    intro k
    omega
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _) (ih' _ _)
  | ex _ ih => exact exists_congr fun _ => ih _ _
  | value p ih =>
    rw [compile,Form.sat_eliminate,sat]
    exact exists_congr fun _ => ih _ _

end Query
end FixedQuery.Eliminate
