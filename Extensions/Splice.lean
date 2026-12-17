import Extensions.Colours

/-! Composition across an inner cut. No automaton, enumeration of
realizable types, or uniform choice of a recurrent state is required. -/
namespace Extensions.Colours
open Anchors Transport FixedQuery.Eliminate
variable {F : Frame} {s d b t : Cut} {I J : Type} {u v : I → Point} {w y : J → Point}

def Mix (b : Cut) (u v : I → Point) (w y : J → Point) :=
  ∀ j, (Below b (w j) ∧ w j = y j) ∨ ∃ i, w j = bump b (u i) ∧ y j = bump b (v i)

theorem Mix.symm (m : Mix b u v w y) : Mix b v u y w := by
  intro j
  rcases m j with ⟨h,e⟩|⟨i,f,g⟩
  · exact Or.inl ⟨e ▸ h,e.symm⟩
  · exact Or.inr ⟨i,g,f⟩

def layer (F : Frame) (s : Cut) := F.K * scale F s

theorem dominated (r : Regular F s) {z : Pair} (v : Valid F z) (h : box F < amount z)
    {x : ℤ} (l : x.natAbs ≤ layer F s) :
    Agree (x + val s z) (val s z) ∧ scale F s < (x + val s z).natAbs := by
  have g : budget F * 2^s.1 < (val s z).natAbs :=
    lt_of_not_ge fun sm => h.not_ge (r.2 z v sm)
  rw [budget,Nat.mul_assoc,Nat.add_mul] at g
  change layer F s + 2 * scale F s < _ at g
  unfold Agree
  omega

theorem large (r : Regular F s) (h : box F * scale F s ≤ scale F (s+b))
    (rb : Regular F (s+b)) {x z : Pair} (v : Valid F z) (e : box F < amount z)
    (l : (val s x).natAbs ≤ layer F (s+b)) :
    Agree (val s (x + expand b z)) (val (s+b) z) ∧ box F < amount (x+expand b z) := by
  have a := dominated rb v e l
  refine ⟨by rw [val_add,val_shift]; exact a.1,?_⟩
  by_contra! no
  have q := (abs_le F r _).trans ((Nat.mul_le_mul_right _ no).trans h)
  rw [val_add,val_shift] at q
  exact a.2.not_ge q

theorem mul_expand (a : ℤ) (b : Cut) (x : Pair) :
    a • expand b x = expand b (a • x) := by
  ext <;> simp [expand] <;> ring

private theorem combine (m : Mix b u v w y) (r : Regular F (s+b)) (q : Regular F (t+b))
    (l : Row J) :
    ∃ x l', row F w l = x + expand b (row F u l') ∧
      row F y l = x + expand b (row F v l') ∧ cost l' ≤ cost l ∧
      (val s x).natAbs ≤ cost l * scale F (s+b) ∧
      (val t x).natAbs ≤ cost l * scale F (t+b) := by
  induction l with
  | nil => exact ⟨0,[],by simp [row,expand]; rfl,by simp [row,expand]; rfl,
      by simp [cost],by simp [val,expand],by simp [val,expand]⟩
  | cons p l ih =>
    obtain ⟨a,j⟩ := p
    obtain ⟨x,l',e,f,g,h,k⟩ := ih
    rw [row,row,e,f,cost]
    rcases m j with ⟨lo,eq⟩|⟨i,ew,ey⟩
    · have step (s : Cut) (r : Regular F (s+b)) (sm : (val s x).natAbs ≤ cost l * scale F (s+b)) :
          (val s (a • vec F (w j) + x)).natAbs ≤ (a.natAbs+1+cost l) * scale F (s+b) := by
        rw [val_add,val_mul,val_vec,Nat.add_mul]
        apply (Int.natAbs_add_le _ _).trans
        rw [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul (by omega) (low r lo)) sm
      exact ⟨a • vec F (w j) + x,l',(add_assoc _ _ _).symm,
        by rw [← eq,add_assoc],by omega,step s r h,step t q k⟩
    · refine ⟨x,(a,i)::l',?_,?_,by rw [cost]; omega,?_,?_⟩
      · rw [row,ew,vec_bump,mul_expand,expand_add,add_left_comm]
      · rw [row,ey,vec_bump,mul_expand,expand_add,add_left_comm]
      · exact h.trans (Nat.mul_le_mul_right _ (by omega))
      · exact k.trans (Nat.mul_le_mul_right _ (by omega))

def depth (F : Frame) (s : Cut) := layer F s + box F * scale F s

structure Bridge (F : Frame) (s b d : Cut) : Prop where
  left : Regular F s
  right : Regular F (s+d)
  inner : Regular F (s+b)
  shifted : Regular F (s+d+b)
  far : box F * scale F s ≤ scale F (s+b)
  close : Near F (depth F (s+b)) d

theorem mix_atoms (a : Bridge F s b d) (m : Mix b u v w y)
    (h : atoms F (s+b) u = atoms F (s+d+b) v) :
    atoms F s w = atoms F (s+d) y := by
  have g := Prod.mk.inj h
  apply Prod.ext
  · funext j
    change rem F s (w j) = rem F (s+d) (y j)
    rcases m j with ⟨_,e⟩|⟨i,e,f⟩
    · rw [← e]; exact rem_near a.close _ _
    · rw [e,f,rem_bump,rem_bump]; exact congrFun g.1 i
  · funext l
    obtain ⟨x,l',e,f,w',j,k⟩ := combine m a.inner a.shifted l.val
    have le := w'.trans l.property
    have small := lab_eq.mp (congrFun g.2 ⟨l',le⟩)
    have h₁ : (val s x).natAbs ≤ layer F (s+b) := j.trans (Nat.mul_le_mul_right _ l.property)
    have h₂ : (val (s+d) x).natAbs ≤ layer F (s+d+b) := k.trans (Nat.mul_le_mul_right _ l.property)
    change lab F s (row F w l.val) = lab F (s+d) (row F y l.val)
    rw [lab_eq,e,f]
    by_cases sm : amount (row F u l') ≤ box F ∨ amount (row F v l') ≤ box F
    · have eq := small.2 sm
      rw [← eq] at sm ⊢
      refine ⟨copy_sign a.close (e ▸ valid F w l.val l.property) ?_,fun _ => rfl⟩
      rw [val_add,val_shift]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁
        ((abs_le F a.inner _).trans (Nat.mul_le_mul_right _ (sm.elim id id))))
    push Not at sm
    have far : box F * scale F (s+d) ≤ scale F (s+d+b) := by
      have hh := Nat.mul_le_mul_right (2^d.1) a.far
      rw [add_right_comm s d b]
      simpa only [scale,Prod.fst_add,pow_add,Nat.mul_assoc] using hh
    have p := large a.left a.far a.inner (valid F u l' le) sm.1 h₁
    have q := large a.right far a.shifted (valid F v l' le) sm.2 h₂
    exact ⟨⟨p.1.1.trans (small.1.1.trans q.1.1.symm),p.1.2.trans (small.1.2.trans q.1.2.symm)⟩,
      fun hg => (hg.elim p.2.not_ge q.2.not_ge).elim⟩

private theorem next_mix {n : ℕ} (m : Mix b u v w y)
    (h : colour F (s+b) u (n+1) = colour F (t+b) v (n+1)) (p : Point) :
    ∃ q, ∃ u' v' : Option I → Point, Mix b u' v' (push p w) (push q y) ∧
      colour F (s+b) u' n = colour F (t+b) v' n := by
  obtain ⟨i,e⟩ : ∃ i, Below b p ∨ p = bump b i := by
    rcases split_point b p with l|⟨i,l⟩
    · exact ⟨p,Or.inl l⟩
    · exact ⟨i,Or.inr l⟩
  obtain ⟨j,f⟩ := extend h i
  obtain ⟨q,g⟩ : ∃ q, (Below b p ∧ p = q) ∨ (p = bump b i ∧ q = bump b j) := by
    rcases e with l|l
    · exact ⟨p,Or.inl ⟨l,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨l,rfl⟩⟩
  refine ⟨q,_,_,?_,f⟩
  rintro (_|k)
  · exact g.imp_right fun l => ⟨none,l⟩
  · exact (m k).imp_right fun ⟨z,l⟩ => ⟨some z,l⟩

theorem splice (a : Bridge F s b d) (m : Mix b u v w y) {n : ℕ}
    (h : colour F (s+b) u n = colour F (s+d+b) v n) :
    colour F s w n = colour F (s+d) y n := by
  induction n generalizing I J with
  | zero => exact mix_atoms a m h
  | succ n ih =>
    rw [colour,colour]
    refine Prod.ext (mix_atoms a m (atomic h)) ?_
    apply Set.Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      obtain ⟨q,_,_,l,e⟩ := next_mix m h p
      exact ⟨q,(ih l e).symm⟩
    · rintro _ ⟨p,rfl⟩
      obtain ⟨q,_,_,l,e⟩ := next_mix m.symm h.symm p
      exact ⟨q,ih l.symm e.symm⟩

end Extensions.Colours
