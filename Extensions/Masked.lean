import Extensions.Rays
import Extensions.IndexBound

/-! Removing an eventually periodic subset of a single unlabelled
predicate. Splitting each branch by its own period keeps exactly the
bases with arbitrarily late uncovered occurrences. -/
namespace Extensions.Masked
open FixedQuery Substitution Pooling Formula Terms Clock Rays
open scoped Classical

variable {I : Type} {M : ℕ → Prop} {S : Signature}

def Periodic (M : ℕ → Prop) : Prop :=
  ∃ L m, 0 < m ∧ ∀ x ≥ L, ∀ y ≥ L, x % m = y % m → (M x ↔ M y)

def observed (f : I → Ray) (M : ℕ → Prop) := single (fun x => M x ∨ seen f x)
def survives (f : I → Ray) (M : ℕ → Prop) (b : ℕ) :=
  ∃ i, (f i).p = b ∧ ∀ N, ∃ n ≥ N, ¬M ((f i).term n)

abbrev Top (S : Signature) (P : ℕ → Prop) :=
  Form S id (fun _ x => P (Tarski.lookup x 0))

private theorem fixed (S : Signature) (p : Prop) : Top S (fun _ => p) := by
  by_cases h : p
  · exact ((num S id 0).eq (num S id 0)).change (by simp [h])
  · exact ((num S id 0).lt (num S id 0)).change (by simp [h])

private theorem eitherF {P Q : ℕ → Prop} (p : Top S P) (q : Top S Q) :
    Top S (fun x => P x ∨ Q x) := (p.not.and q.not).not.change (by intros; tauto)

private theorem past {P Q : ℕ → Prop} (p : Top S P) (N : ℕ)
    (e : ∀ x ≥ N, P x ↔ Q x) : Top S Q := by
  have sm : Top S (fun x => ∃ j : Fin N, x = j.val ∧ Q j.val) := by
    apply finite_or
    intro i
    exact ((arg S atTop).eq (num S id i.val)).and (fixed S (Q i.val))
  have hi : Top S (fun x => N ≤ x ∧ P x) := by
    apply Form.and _ p
    exact ((arg S atTop).lt (num S id N)).not.change (by simp)
  apply (eitherF sm hi).change
  intro _ y
  let x := Tarski.lookup y 0
  change ((∃ j : Fin N, x = j.val ∧ Q j.val) ∨ N ≤ x ∧ P x) ↔ Q x
  constructor
  · rintro (⟨j,l,h⟩|⟨l,h⟩)
    · exact l.symm ▸ h
    · exact (e x l).mp h
  · intro h
    rcases lt_or_ge x N with a|a
    · exact Or.inl ⟨⟨x,a⟩,rfl,h⟩
    · exact Or.inr ⟨a,(e x a).mpr h⟩

theorem periodic_form (h : Periodic M) (S : Signature) : Top S M := by
  obtain ⟨L,m,p,g⟩ := h
  let flag (j : Fin m) := ∃ y ≥ L, y % m = j.val ∧ M y
  have q : Top S (fun x => ∃ j : Fin m, flag j ∧ ∃ k, x = k*m+j.val) := by
    apply finite_or
    intro j
    apply Form.and (fixed S (flag j))
    apply Form.ex
    exact (((arg S top).scale m).add (num S _ j.val)).eqVar atTop.up
  apply past q L
  intro x l
  constructor
  · rintro ⟨j,⟨y,a,b,c⟩,k,rfl⟩
    apply (g _ l y a _).mpr c
    rw [b,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  · intro a
    refine ⟨⟨x%m,Nat.mod_lt _ p⟩,⟨x,l,rfl,a⟩,x/m,?_⟩
    rw [Nat.mul_comm,Nat.add_comm]
    exact (Nat.mod_add_div x m).symm

structure Plan (u : Ray) (M : ℕ → Prop) where
  start : ℕ
  period : ℕ
  pos : 0 < period
  stable : ∀ n ≥ start, ∀ k, M (u.term (n+period*k)) ↔ M (u.term n)

theorem plan (h : Periodic M) (u : Ray) : Nonempty (Plan u M) := by
  obtain ⟨L,m,p,g⟩ := h
  obtain ⟨t,q,hq,v⟩ := TailGame.cycle u.p m p
  have lo (n : ℕ) : n ≤ u.term n := by
    have := (Nat.le_mul_of_pos_left n u.stride).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left u.prime.two_le _))
    exact this.trans ((Nat.le_mul_of_pos_left _ u.pos).trans (Nat.le_add_right _ _))
  refine ⟨⟨t+L,q,hq,fun n a k => g _ ((by omega : L ≤ n+q*k).trans (lo _)) _
    ((by omega : L ≤ n).trans (lo _)) ?_⟩⟩
  have le : t ≤ u.r*n := (show t ≤ n by omega).trans (Nat.le_mul_of_pos_left _ u.stride)
  have dvd : q ∣ u.r*(q*k) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  simp only [Ray.term,Nat.mul_add]
  rw [Nat.add_mod,Nat.mul_mod,v _ le _ dvd,← Nat.mul_mod,← Nat.add_mod]

variable {u : Ray}

def Plan.split (w : Plan u M) (j : Fin w.period) : Ray :=
  ⟨u.p,u.a*u.p^(u.r*(w.start+j.val)),u.c,u.r*w.period,u.prime,
    Nat.mul_pos u.pos (Nat.pow_pos u.prime.pos),Nat.mul_pos u.stride w.pos⟩

theorem Plan.term (w : Plan u M) (j : Fin w.period) (k : ℕ) :
    (w.split j).term k = u.term (w.start+j.val+w.period*k) := by
  simp only [Plan.split,Ray.term,Nat.mul_add,pow_add,Nat.mul_assoc]

theorem Plan.cover (w : Plan u M) (n : ℕ) (l : w.start ≤ n) :
    ∃ j : Fin w.period, ∃ k, n = w.start+j.val+w.period*k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨⟨a%w.period,Nat.mod_lt _ w.pos⟩,a/w.period,by
    rw [Nat.add_assoc]; exact congrArg (w.start + ·) (Nat.mod_add_div _ _).symm⟩

def Active (f : I → Ray) (w : ∀ i, Plan (f i) M) :=
  {z : Σ i, Fin (w i).period // ¬M ((f z.1).term ((w z.1).start+z.2.val))}

noncomputable instance [Fintype I] (f : I → Ray) (w : ∀ i, Plan (f i) M) : Fintype (Active f w) := by
  unfold Active
  infer_instance

def clean (f : I → Ray) (w : ∀ i, Plan (f i) M) (z : Active f w) : Ray :=
  (w z.val.1).split z.val.2

theorem active_bases (f : I → Ray) (w : ∀ i, Plan (f i) M) (b : ℕ) :
    (∃ z, (clean f w z).p = b) ↔ survives f M b := by
  constructor
  · rintro ⟨⟨⟨i,j⟩,a⟩,e⟩
    refine ⟨i,e,fun N => ⟨(w i).start+j.val+(w i).period*N,
      (Nat.le_mul_of_pos_left N (w i).pos).trans (Nat.le_add_left _ _),?_⟩⟩
    exact mt ((w i).stable _ (Nat.le_add_right _ _) N).mp a
  · rintro ⟨i,e,h⟩
    obtain ⟨n,l,g⟩ := h (w i).start
    obtain ⟨j,k,rfl⟩ := (w i).cover n l
    exact ⟨⟨⟨i,j⟩,mt ((w i).stable _ (Nat.le_add_right _ _) k).mpr g⟩,e⟩

theorem agrees [Fintype I] (f : I → Ray) (w : ∀ i, Plan (f i) M) :
    ∃ N, ∀ x ≥ N, seen (clean f w) x ↔ seen f x ∧ ¬M x := by
  obtain ⟨b,hb⟩ := (Set.finite_range
    (fun z : Σ i, Fin (w i).start => (f z.1).term z.2.val)).bddAbove
  refine ⟨b+1,fun x l => ?_⟩
  constructor
  · rintro ⟨⟨⟨i,j⟩,a⟩,k,rfl⟩
    change seen f (((w i).split j).term k) ∧ ¬ M (((w i).split j).term k)
    rw [Plan.term]
    exact ⟨⟨i,_,rfl⟩,mt ((w i).stable _ (Nat.le_add_right _ _) k).mp a⟩
  · rintro ⟨⟨i,n,rfl⟩,h⟩
    have hi : (w i).start ≤ n := by
      by_contra! no
      exact l.not_gt (Nat.lt_succ_of_le (hb (Set.mem_range_self
        (⟨i,⟨n,no⟩⟩ : Σ j, Fin (w j).start))))
    obtain ⟨j,k,rfl⟩ := (w i).cover n hi
    exact ⟨⟨⟨i,j⟩,mt ((w i).stable _ (Nat.le_add_right _ _) k).mpr h⟩,k,((w i).term j k).symm⟩

def Equivalent (R S : Signature) := Translates R S ∧ Translates S R

theorem chain {R S T : Signature} (a : Translates R S) (b : Translates S T) :
    Translates R T := by
  obtain ⟨f,h,e⟩ := a
  obtain ⟨g,k,l⟩ := b
  exact ⟨_,k.comp h,fun z x => (l (f z) x).trans (e z x)⟩

theorem Equivalent.trans {R S T : Signature} (a : Equivalent R S) (b : Equivalent S T) :
    Equivalent R T := ⟨chain a.1 b.1,chain b.2 a.2⟩

variable [Fintype I]

theorem remove (f : I → Ray) (m : Periodic M) (w : ∀ i, Plan (f i) M) :
    Equivalent (observed f M) (sig (clean f w)) := by
  obtain ⟨N,e⟩ := agrees f w
  constructor
  · apply single_tr
    apply close
    have q : Top (sig (clean f w)) (seen (clean f w)) :=
      (arg _ atTop).member 3 (Or.inl rfl)
    apply past (Q := fun x => M x ∨ seen f x) (eitherF (periodic_form m _) q) N
    intro x h
    rw [e x h]
    tauto
  · apply single_tr
    apply close
    let S := observed f M
    have q : Top S (fun x => M x ∨ seen f x) := (arg S atTop).member 3 (Or.inl rfl)
    have t : Top S (fun x => (M x ∨ seen f x) ∧ ¬M x) := q.and (periodic_form m S).not
    apply past t N
    intro x h
    rw [e x h]
    tauto

theorem one (f : I → Ray) (p : ℕ) (h : ∀ i, (f i).p = p) (e : Nonempty I) :
    Equivalent (sig f) (single (power p)) := by
  constructor
  · apply single_tr
    apply close
    apply finite_or
    intro i
    let u := f i
    let R := single (power p)
    have q : Form R id (fun _ x => ∃ y, (power u.p y ∧ ∃ z, y = z*(u.p^u.r-1)+1) ∧
        Tarski.lookup x 0 = y*u.a+u.c) := by
      apply Form.ex
      apply Form.and _ (((arg R top).scale u.a).add (num R _ u.c) |>.eqVar atTop.up)
      apply Form.and
      · rw [show u.p = p from h i]; exact (arg R top).member 3 (Or.inl rfl)
      · apply Form.ex
        exact (((arg R top).scale (u.p^u.r-1)).add (num R _ 1)).eqVar top.up
    apply q.change
    intro _ x
    simp only [stride]
    constructor
    · rintro ⟨_,⟨n,rfl⟩,a⟩
      exact ⟨n,by rw [a,Nat.mul_comm]; rfl⟩
    · rintro ⟨n,a⟩
      exact ⟨_,⟨n,rfl⟩,by rw [a,Nat.mul_comm]; rfl⟩
  · obtain ⟨i⟩ := e
    exact single_tr (h i ▸ defines f i)

theorem none_left (f : I → Ray) (h : ∀ p, ¬survives f M p) (m : Periodic M) (S : Signature) :
    Translates (observed f M) S := by
  let w := fun i => (plan m (f i)).some
  apply chain (remove f m w).1
  apply single_tr
  apply close
  apply (fixed S False).change
  intro _ _
  exact iff_of_false id fun ⟨z,_⟩ => h _ ((active_bases f w _).mp ⟨z,rfl⟩)

theorem one_left (f : I → Ray) (p : ℕ) (m : Periodic M)
    (a : survives f M p) (h : ∀ b, survives f M b → b = p) :
    Equivalent (observed f M) (single (power p)) := by
  let w := fun i => (plan m (f i)).some
  obtain ⟨i,_⟩ := (active_bases f w _).mpr a
  exact (remove f m w).trans (one _ _ (fun j => h _ ((active_bases f w _).mp ⟨j,rfl⟩)) ⟨i⟩)

theorem both (f : I → Ray) (m : Periodic M)
    (bases : ∀ b, survives f M b → b = 2 ∨ b = 3)
    (a : survives f M 2) (b : survives f M 3) : Equivalent (observed f M) two := by
  let w := fun i => (plan m (f i)).some
  apply (remove f m w).trans
  exact ⟨write _ (fun j => bases _ ((active_bases f w _).mp ⟨j,rfl⟩)),
    expose _ ((active_bases f w _).mpr a) ((active_bases f w _).mpr b)⟩

end Extensions.Masked
