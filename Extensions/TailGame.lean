import Extensions.Representatives
import Extensions.Pooling
import FixedQuery.Eliminate

namespace Extensions.TailGame
open Anchors Colours Pooling FixedQuery.Eliminate
variable {F : Frame} {s : Cut} {I J A : Type} {u v : J → Point} {α β : I → ℕ} {ρ : A → ℤ}

def seq (_ : Unit) (i : ℕ) : ℤ := sequence i

def Match (F : Frame) (s : Cut) (u v : J → Point) (α β : I → ℕ) :=
  ∀ i, (sequence (α i) ≤ scale F s ∧ α i = β i) ∨
    ∃ j, sequence (α i) = value F s (u j) ∧ sequence (β i) = value F s (v j)

theorem Match.symm (m : Match F s u v α β) : Match F s v u β α := by
  intro i
  rcases m i with ⟨l,e⟩|⟨j,f,g⟩
  · exact Or.inl ⟨e ▸ l,e.symm⟩
  · exact Or.inr ⟨j,g,f⟩

theorem point (F : Frame) (s : Cut) (p : Point) : ∃ i, sequence i = value F s p := by
  unfold Pooling.sequence value
  split
  · exact ⟨_,odd _ _ _⟩
  · exact ⟨_,even _ _ _⟩

theorem split_seq (r : Regular F s) (i : ℕ) :
    sequence i ≤ scale F s ∨ ∃ p, sequence i = value F s p := by
  unfold Pooling.sequence weave
  split
  · by_cases h : i/2 < F.T+s.1
    · left
      unfold scale unitSize
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Or.inr ⟨(false,i/2-(F.T+s.1)),by simp [value]; omega⟩
  · by_cases h : i/2 < F.T+s.2
    · exact Or.inl ((Nat.pow_le_pow_right (by decide) h.le).trans r.1.le)
    · exact Or.inr ⟨(true,i/2-(F.T+s.2)),by simp [value]; omega⟩

def times (a : ℤ) (l : Row J) : Row J := l.map fun i => (a*i.1,i.2)

theorem times_cost (a : ℤ) (l : Row J) : cost (times a l) ≤ (a.natAbs+1)*cost l := by
  induction l with
  | nil => simp [cost,times]
  | cons p l ih =>
    obtain ⟨b,i⟩ := p
    rw [times,List.map_cons,cost,cost,Int.natAbs_mul,Nat.mul_add]
    exact Nat.add_le_add (by dsimp; rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one]; omega) ih

theorem times_row (F : Frame) (s : Cut) (u : J → Point) (a : ℤ) (l : Row J) :
    val s (row F u (times a l)) = a * val s (row F u l) := by
  induction l with
  | nil => simp [row,times,val,expand]
  | cons p l ih =>
    obtain ⟨b,i⟩ := p
    unfold times at *
    rw [List.map_cons,row,row,val_add,val_add,val_mul,val_mul,ih]
    ring

theorem add_cost (l r : Row J) : cost (l++r) = cost l + cost r := by
  induction l with
  | nil => simp [cost]
  | cons p _ ih => obtain ⟨a,i⟩ := p; simp [cost,ih,add_assoc]

theorem add_row (F : Frame) (u : J → Point) (l r : Row J) :
    row F u (l++r) = row F u l + row F u r := by
  induction l with
  | nil => simp [row]
  | cons p _ ih => obtain ⟨a,i⟩ := p; simp [row,ih,add_assoc]

def size : Term Unit A I → ℕ
  | .lit a => a.natAbs
  | .var _ => 1
  | .seq _ _ => 2
  | .add t w => size t + size w
  | .scale a t => (a.natAbs+1) * size t

theorem decompose (m : Match F s u v α β) (h : ∀ a, (ρ a).natAbs ≤ scale F s)
    (t : Term Unit A I) :
    ∃ (x : ℤ) (l : Row J), x.natAbs ≤ size t * scale F s ∧ cost l ≤ size t ∧
      t.eval seq ρ α = x + val s (row F u l) ∧ t.eval seq ρ β = x + val s (row F v l) := by
  have pos : 0 < scale F s := by unfold scale unitSize; positivity
  induction t with
  | lit a =>
    exact ⟨a,[],Nat.le_mul_of_pos_right _ pos,by simp [cost],by simp [Term.eval,row,val,expand],
      by simp [Term.eval,row,val,expand]⟩
  | var a => exact ⟨ρ a,[],by simpa [size] using h a,by simp [cost],by simp [Term.eval,row,val,expand],
      by simp [Term.eval,row,val,expand]⟩
  | seq _ i =>
    rcases m i with ⟨l,e⟩|⟨j,f,g⟩
    · exact ⟨sequence (α i),[],by simp [size]; omega,by simp [cost],by simp [Term.eval,seq,row,val,expand],
        by simp [Term.eval,seq,row,val,expand,e]⟩
    · exact ⟨0,[(1,j)],by simp,by simp [cost,size],by simp [Term.eval,seq,f,row,val_vec],
        by simp [Term.eval,seq,g,row,val_vec]⟩
  | add t w it iw =>
    obtain ⟨x,l,a,b,c,d⟩ := it
    obtain ⟨y,r,e,f,g,k⟩ := iw
    exact ⟨x+y,l++r,by rw [size,Nat.add_mul]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add a e),
      by rw [size,add_cost]; omega,by rw [Term.eval,c,g,add_row,val_add]; ring,
      by rw [Term.eval,d,k,add_row,val_add]; ring⟩
  | scale a t it =>
    obtain ⟨x,l,b,c,d,e⟩ := it
    refine ⟨a*x,times a l,?_,(times_cost a l).trans (Nat.mul_le_mul_left _ c),?_,?_⟩
    · rw [size,Int.natAbs_mul,Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) b
    · rw [Term.eval,d,times_row,mul_add]
    · rw [Term.eval,e,times_row,mul_add]

theorem positive (r : Regular F s) (m : Match F s u v α β) (e : atoms F s u = atoms F s v)
    (h : ∀ a, (ρ a).natAbs ≤ scale F s) (t : Term Unit A I) (b : size t ≤ F.K) :
    0 ≤ t.eval seq ρ α ↔ 0 ≤ t.eval seq ρ β := by
  obtain ⟨x,l,lo,le,f,g⟩ := decompose m h t
  rw [f,g]
  have k := le.trans b
  have z := lab_eq.mp (congrFun (Prod.mk.inj e).2 ⟨l,k⟩)
  by_cases sm : amount (row F u l) ≤ box F ∨ amount (row F v l) ≤ box F
  · rw [z.2 sm]
  push Not at sm
  have hl := lo.trans (Nat.mul_le_mul_right _ b)
  have a := (dominated r (valid F u l k) sm.1 hl).1
  have c := (dominated r (valid F v l k) sm.2 hl).1
  have j := z.1
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq]
  exact or_congr (a.1.trans (j.1.trans c.1.symm)) (eq_comm.trans ((a.2.trans (j.2.trans c.2.symm)).trans eq_comm))

theorem congruent (m : Match F s u v α β) (e : atoms F s u = atoms F s v)
    (ρ : A → ℤ) (t : Term Unit A I) :
    (↑F.m : ℤ) ∣ t.eval seq ρ α - t.eval seq ρ β := by
  induction t with
  | lit | var => simp [Term.eval]
  | seq _ i =>
    rcases m i with ⟨_,f⟩|⟨j,f,g⟩
    · simp [Term.eval,f]
    · have eq : value F s (u j) % F.m = value F s (v j) % F.m :=
        congrArg Fin.val (congrFun (Prod.mk.inj e).1 j)
      simp only [Term.eval,seq,f,g,Int.dvd_iff_emod_eq_zero]
      rw [Int.sub_emod,← Int.natCast_emod,← Int.natCast_emod,eq,sub_self,Int.zero_emod]
  | add t w it iw =>
    rw [Term.eval,Term.eval,add_sub_add_comm]
    exact dvd_add it iw
  | scale a t it =>
    rw [Term.eval,Term.eval,← mul_sub]
    exact dvd_mul_of_dvd_right it _

def complexity {I : Type} : Form Unit Empty A I → ℕ
  | .pos t => size t
  | .dvd .. | .test .. => 0
  | .neg r | .ex r => complexity r
  | .conj r t => complexity r + complexity t

def rank {I : Type} : Form Unit Empty A I → ℕ
  | .pos _ | .dvd .. | .test .. => 0
  | .neg r => rank r
  | .ex r => rank r + 1
  | .conj r t => rank r + rank t

theorem reply {n : ℕ} (r : Regular F s) (m : Match F s u v α β)
    (e : colour F s u (n+1) = colour F s v (n+1)) (i : ℕ) :
    ∃ j p q, Match F s (push p u) (push q v) (push i α) (push j β) ∧
      colour F s (push p u) n = colour F s (push q v) n := by
  obtain ⟨p,h⟩ : ∃ p, sequence i ≤ scale F s ∨ sequence i = value F s p := by
    rcases split_seq r i with a|⟨p,a⟩
    · exact ⟨(false,0),Or.inl a⟩
    · exact ⟨p,Or.inr a⟩
  obtain ⟨q,f⟩ := extend e p
  obtain ⟨j,g⟩ : ∃ j, (sequence i ≤ scale F s ∧ i = j) ∨
      (sequence i = value F s p ∧ sequence j = value F s q) := by
    rcases h with l|l
    · exact ⟨i,Or.inl ⟨l,rfl⟩⟩
    · obtain ⟨j,hj⟩ := point F s q
      exact ⟨j,Or.inr ⟨l,hj⟩⟩
  refine ⟨j,p,q,?_,f⟩
  rintro (_|k)
  · exact g.imp_right fun h => ⟨none,h⟩
  · exact (m k).imp_right fun ⟨z,l⟩ => ⟨some z,l⟩

theorem preserve (r : Regular F s) (h : ∀ a, (ρ a).natAbs ≤ scale F s)
    (t : Form Unit Empty A I) (b : complexity t ≤ F.K) (l : t.period ∣ F.m)
    (m : Match F s u v α β) {n : ℕ} (k : rank t ≤ n) (e : colour F s u n = colour F s v n) :
    t.sat seq Empty.elim ρ α ↔ t.sat seq Empty.elim ρ β := by
  induction t generalizing J n with
  | pos t => exact positive r m (atomic e) h t b
  | dvd d _ t =>
    have f := dvd_trans (Int.natCast_dvd_natCast.mpr l) (congruent m (atomic e) ρ t)
    have a := Int.dvd_add_right (c := t.eval seq ρ β) f
    rw [sub_add_cancel] at a
    exact a
  | test i => exact i.elim
  | neg _ ih => exact not_congr (ih b l m k e)
  | conj t w it iw =>
    rw [complexity] at b
    rw [rank] at k
    rw [Form.period] at l
    exact and_congr (it (by omega) (dvd_trans (dvd_mul_right _ _) l) m (by omega) e)
      (iw (by omega) (dvd_trans (dvd_mul_left _ _) l) m (by omega) e)
  | ex t ih =>
    rw [rank] at k
    cases n with
    | zero => omega
    | succ n =>
      constructor
      · rintro ⟨i,hi⟩
        obtain ⟨j,p,q,f,g⟩ := reply r m e i
        exact ⟨j,(ih b l f (by omega) g).mp hi⟩
      · rintro ⟨i,hi⟩
        obtain ⟨j,p,q,f,g⟩ := reply r m.symm e.symm i
        exact ⟨j,(ih b l f (by omega) g).mp hi⟩

end Extensions.TailGame
