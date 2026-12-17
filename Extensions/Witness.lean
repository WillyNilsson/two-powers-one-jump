import Extensions.IndexBound
import Extensions.ScheduledCode

/-! Recover elementary numerical witnesses from the comparison trials in
ordinary-variable elimination, including trials below index quantifiers. -/
namespace Extensions.TailGame
open Pooling Substitution FixedQuery Eliminate Towers
variable {I A : Type}

def Trial (p : Form Unit Empty (Option A) I) (ρ : A → ℤ) (ν : I → ℕ) (b : ℕ) :=
  ∃ y : ℕ, y ≤ b ∧ p.sat seq Empty.elim (push (y : ℤ) ρ) ν

theorem try_bound {p : Form Unit Empty (Option A) I} {ρ : A → ℤ} {ν : I → ℕ} {x d : ℕ}
    (h : Bounded ρ ν x) (t : Term Unit A I) (hd : 0 < d)
    (e : (Form.tryAt d hd t p).sat seq Empty.elim ρ ν) :
    Trial p ρ ν (size t * (x+1)) := by
  obtain ⟨y,eq,hy⟩ := (Form.sat_tryAt _ _ _ _ _ _ _ _).mp e
  have b := term_bound h t
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at b
  exact ⟨y,(Nat.le_mul_of_pos_left _ hd).trans b,hy⟩

theorem Trial.up {p : Form Unit Empty (Option A) I} {ρ : A → ℤ} {ν : I → ℕ} {b c : ℕ}
    (h : Trial p ρ ν b) (e : b ≤ c) : Trial p ρ ν c := by
  obtain ⟨y,l,m⟩ := h
  exact ⟨y,l.trans e,m⟩

theorem search_bound (a : Supply) (q : ℕ) (r p : Form Unit Empty (Option A) I) :
    ∃ k, ∀ ρ ν x, Bounded ρ ν x → (Form.search q r p).sat seq Empty.elim ρ ν →
      Trial p ρ ν (tower k x) := by
  induction r with
  | pos t =>
    let c := (t.coeff.natAbs+1)*(t.coeff.natAbs*q+2*size t.rest)
    obtain ⟨k,g⟩ := (const c).mul (input.add (const 1))
    refine ⟨k,fun ρ ν x h f => ?_⟩
    rw [Form.search,Form.near,Form.sat_upto] at f
    obtain ⟨j,l,w⟩ := f
    rw [Form.sat_disj] at w
    have cand (z : ℤ) (hz : z.natAbs ≤ t.coeff.natAbs*q)
        (e : (Form.candidate t p z).sat seq Empty.elim ρ ν) : Trial p ρ ν (tower k x) := by
      unfold Form.candidate at e
      apply (try_bound h _ _ e).up
      apply le_trans _ (g x)
      simp only [c,size,Int.natAbs_neg,Int.natAbs_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hz _))
    exact w.elim (cand _ (by simpa)) (cand _ (by simpa))
  | dvd | test =>
    exact ⟨0,fun _ _ _ _ h => by simp [Form.search,Form.sat,Term.eval] at h⟩
  | neg _ ih => exact ih p
  | conj r t ir it =>
    obtain ⟨k,hk⟩ := ir p
    obtain ⟨j,hj⟩ := it p
    refine ⟨k+j,fun ρ ν x h e => ?_⟩
    rw [Form.search,Form.sat_disj] at e
    exact e.elim (fun f => (hk _ _ _ h f).up (heights x (by omega)))
      (fun f => (hj _ _ _ h f).up (heights x (by omega)))
  | ex r ih =>
    obtain ⟨k,hk⟩ := ih (p.ren some)
    obtain ⟨j,hj⟩ := index_bound a (Form.search q r (p.ren some))
    refine ⟨j+k,fun ρ ν x h e => ?_⟩
    rw [Form.search,Form.sat] at e
    obtain ⟨i,l,f⟩ := hj _ _ _ h e
    have b : Bounded ρ (push i ν) (tower j x) := by
      refine ⟨fun z => (h.1 z).trans (base j x),?_⟩
      rintro (_|z)
      · exact l
      · exact (h.2 z).trans (base j x)
    obtain ⟨y,w,g⟩ := hk _ _ _ b f
    exact ⟨y,w.trans_eq (compose k j x),(p.sat_up _ _ _ ν i).mp g⟩

theorem numerical (a : Supply) (p : Form Unit Empty (Option A) I) :
    ∃ k, ∀ ρ ν x, Bounded ρ ν x → (∃ y : ℕ, p.sat seq Empty.elim (push (y : ℤ) ρ) ν) →
      Trial p ρ ν (tower k x) := by
  obtain ⟨k,hk⟩ := search_bound a p.period p p
  obtain ⟨j,hj⟩ := (const p.period).mul (input.add (const 1))
  refine ⟨k+j,fun ρ ν x h e => ?_⟩
  rw [← Form.sat_eliminate,Form.eliminate,Form.sat_disj,Form.sat_upto] at e
  rcases e with ⟨z,l,f⟩|f
  · apply (try_bound h _ _ f).up
    simp only [size,Int.natAbs_natCast]
    exact ((Nat.mul_le_mul_right _ l).trans (hj x)).trans (heights x (by omega))
  · exact (hk _ _ _ h f).up (heights x (by omega))

theorem sequence_pr : Primrec Pooling.sequence := by
  open Primrec in
    have n := nat_div.comp Primrec.id (const 2)
    have h := Primrec.eq.decide.comp (nat_mod.comp Primrec.id (const 2)) (const 0)
    apply (h.cond ((Separation.primrec_power 2).comp n) ((Separation.primrec_power 3).comp n)).of_eq
    intro x
    simp [Bool.cond_decide,Pooling.sequence,weave]

def data : ScheduledData := ⟨Pooling.sequence,sequence_pr.to_comp,id⟩

theorem agrees : holds pool = ScheduledCode.sat data := by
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

open Tarski in
theorem witness (a : Supply) (z : ℕ) :
    ∃ k, ∀ x, (∃ y, holds pool z (Nat.pair y x)) →
      ∃ y ≤ tower k x, holds pool z (Nat.pair y x) := by
  let p := (ScheduledCode.translate z (ScheduledCode.lift id)).compile
  let u := fun x i => (lookup x i : ℤ)
  have eq (x y : ℕ) : holds pool z (Nat.pair y x) ↔
      p.sat seq Empty.elim (push (y : ℤ) (u x)) Empty.elim := by
    rw [agrees,Query.sat_compile]
    symm
    refine ScheduledCode.translate_sat data z (Nat.pair y x) (ScheduledCode.lift id) (push (y : ℤ) (u x)) ?_
    rintro (_|i)
    · rw [lookup_pair_zero]; rfl
    · rw [lookup_pair_succ]; rfl
  obtain ⟨k,h⟩ := numerical a p
  refine ⟨k,fun x ⟨y,f⟩ => ?_⟩
  have b : Bounded (u x) Empty.elim x := by
    refine ⟨fun i => ?_,fun i => i.elim⟩
    simp only [u,Int.natAbs_natCast]
    clear * - x i
    induction i generalizing x with
    | zero => exact Nat.unpair_left_le x
    | succ i ih => exact (ih x.unpair.2).trans (Nat.unpair_right_le x)
  obtain ⟨w,l,g⟩ := h _ _ _ b ⟨y,(eq x y).mp f⟩
  exact ⟨w,l,(eq x w).mpr g⟩

end Extensions.TailGame
