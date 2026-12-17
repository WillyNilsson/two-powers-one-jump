import Extensions.TailGame

namespace Extensions.TailGame
open Anchors Colours Pooling FixedQuery.Eliminate Towers
variable {F : Frame} {s : Cut} {I A : Type}

def Supply := ∀ K, ∃ T, Nonempty (Diagrams.Estimate K T)

theorem cycle (b m : ℕ) (h : 0 < m) :
    ∃ T P, 0 < P ∧ ∀ i ≥ T, ∀ k, P ∣ k → b^(i+k) % m = b^i % m := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨b^n % m,Nat.mod_lt _ h⟩ : Fin m))
  obtain ⟨t,p,hp,g⟩ : ∃ t p, 0 < p ∧ b^(t+p) % m = b^t % m := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨i,j-i,by omega,by rw [Nat.add_sub_of_le a.le]; exact congrArg Fin.val e.symm⟩
    · exact ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le a.le]; exact congrArg Fin.val e⟩
  have step (i : ℕ) (hi : t ≤ i) : b^(i+p) % m = b^i % m := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_right_comm,pow_add _ (t+p),Nat.mul_mod,g,← Nat.mul_mod,← pow_add]
  refine ⟨t,p,hp,fun i hi _ ⟨k,hk⟩ => ?_⟩
  rw [hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega),ih]

theorem frame (a : Supply) (k m : ℕ) (h : 0 < m) :
    ∃ F : Frame, k ≤ F.K ∧ F.m = m := by
  obtain ⟨T,⟨e⟩⟩ := a (k+2)
  obtain ⟨t,p,hp,l⟩ := cycle 2 m h
  obtain ⟨u,q,hq,r⟩ := cycle 3 m h
  have v : Diagrams.Estimate (k+2) (T+t+u) :=
    ⟨e.L,e.mono,fun i j hi hj => e.loss i j (by omega) (by omega),e.slow⟩
  refine ⟨⟨k+2,T+t+u,p*q,m,v,by omega,Nat.mul_pos hp hq,h,?_⟩,by simp,rfl⟩
  rintro b (rfl|rfl) i hi k hk
  · exact l i (by omega) k (dvd_trans (dvd_mul_right _ _) hk)
  · exact r i (by omega) k (dvd_trans (dvd_mul_left _ _) hk)

def Bounded (ρ : A → ℤ) (ν : I → ℕ) (x : ℕ) :=
  (∀ a, (ρ a).natAbs ≤ x) ∧ ∀ i, sequence (ν i) ≤ x

theorem index_bound (a : Supply) (t : Form Unit Empty A (Option I)) :
    ∃ k, ∀ ρ ν x, Bounded ρ ν x → (∃ i, t.sat seq Empty.elim ρ (push i ν)) →
      ∃ j, sequence j ≤ tower k x ∧ t.sat seq Empty.elim ρ (push j ν) := by
  obtain ⟨F,b,f⟩ := frame a (complexity t) t.period t.period_pos
  obtain ⟨l,c,h⟩ := representatives F (rank t)
  have w : Dom (tower l) := ⟨l,fun _ => le_rfl⟩
  have h₁ : Dom (fun x => unitSize F * 2^(tower l x)) :=
    (const _).mul (w.exp (by decide) (by decide))
  have h₂ : Dom (fun x => 3^(F.T+c+tower l x)) :=
    ((const (F.T+c)).add w).exp (by decide) (by decide)
  obtain ⟨k,g⟩ := h₁.pair h₂
  refine ⟨k,fun ρ ν x bound ⟨i,hi⟩ => ?_⟩
  obtain ⟨s,r,lo,_,u,v,rep⟩ := h x
  have small : x ≤ scale F s := lo.le.trans (Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
  rcases split_seq r i with sm|⟨p,hp⟩
  · exact ⟨i,sm.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u)).trans
      (g x).1),hi⟩
  obtain ⟨q,hq,e⟩ := rep p
  obtain ⟨j,hj⟩ := point F s q
  refine ⟨j,?_,?_⟩
  · rw [hj,value]
    apply le_trans _ (g x).2
    split
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have m : Match F s (push p nil) (push q nil) (push i ν) (push j ν) := by
      rintro (_|z)
      · exact Or.inr ⟨none,hp,hj⟩
      · exact Or.inl ⟨(bound.2 z).trans small,rfl⟩
    exact (preserve r (fun z => (bound.1 z).trans small) t b (dvd_of_eq f.symm) m le_rfl e).mp hi

theorem term_bound {ρ : A → ℤ} {ν : I → ℕ} {x : ℕ} (h : Bounded ρ ν x) (t : Term Unit A I) :
    (t.eval seq ρ ν).natAbs ≤ size t * (x+1) := by
  induction t with
  | lit a => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | var z => simpa [Term.eval,size] using Nat.le_succ_of_le (h.1 z)
  | seq _ i => simp [Term.eval,size,seq]; have := h.2 i; omega
  | add t w it iw =>
    rw [Term.eval,size,Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add it iw)
  | scale a t it =>
    rw [Term.eval,size,Int.natAbs_mul,Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) it

end Extensions.TailGame
