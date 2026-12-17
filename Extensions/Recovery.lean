import Extensions.Solutions

/-! Reading a solution at a hidden index. The formulas only see one
unlabelled unary predicate of nonnegative observations. -/
namespace Extensions.Recovery

open FixedQuery Clipping Recurrences Solutions Content Terms Formula Substitution Clock

variable {r N : ℕ} {u v w : ℕ → ℤ} {c : Fin r → ℤ}
variable {X : Type} {E i a b : X → ℕ} {S : Signature}

private def Next (u : ℕ → ℤ) (p q : ℕ) :=
  (∃ j, (q : ℤ) = u j) ∧ p < q ∧ ∀ z : ℕ, (∃ j, (z : ℤ) = u j) → p < z → q ≤ z

private theorem next (h : Records u N) {n : ℕ} (hn : N ≤ n) (q : ℕ) :
    Next u (clipped u n) q ↔ q = clipped u (n+1) := by
  have pos := (h n hn).1
  obtain ⟨pn,gt⟩ := h (n+1) (by omega)
  have step := gt n (by omega)
  have low (z : ℕ) (hz : ∃ j, (z : ℤ) = u j) (lt : clipped u n < z) :
      clipped u (n+1) ≤ z := by
    obtain ⟨j,hj⟩ := hz
    unfold clipped at *
    rcases lt_trichotomy j n with l|rfl|l
    · have := (h n hn).2 j l; omega
    · omega
    rcases eq_or_lt_of_le (show n+1 ≤ j by omega) with e|e
    · rw [← e] at hj; omega
    · have := (h j (by omega)).2 _ e; omega
  have e : (clipped u (n+1) : ℤ) = u (n+1) := by unfold clipped; omega
  have gt' : clipped u n < clipped u (n+1) := by unfold clipped; omega
  constructor
  · rintro ⟨hz,lt,m⟩
    exact le_antisymm (m _ ⟨_,e⟩ gt') (low _ hz lt)
  · rintro rfl
    exact ⟨⟨_,e⟩,gt',low⟩

private theorem nextF (p : Var E a) (q : Var E b) :
    Form (observed u) E (fun _ x => Next u (a x) (b x)) := by
  apply ((arg (observed u) q).member 3 (.inl rfl)).and
  apply (p.lt q).and
  apply Form.all
  exact ((arg (observed u) top).member 3 (.inl rfl)).imp ((p.up.lt top).imp (q.up.le top))

private theorem shift (h : Records u N) (hi : ∀ x, N ≤ i x)
    (p : Var E (fun x => clipped u (i x))) (k : ℕ) :
    Term (observed u) E (fun x => clipped u (i x + k)) := by
  induction k with
  | zero => exact arg _ p
  | succ k ih =>
    intro Y D f d q hq
    suffices F : Form (observed u) D (fun _ y => ∃ z, z = clipped u (i (f y)+k) ∧
        Next u z (q y)) by
      exact F.change fun _ y => by
        simp only [exists_eq_left,next h (le_trans (hi (f y)) (Nat.le_add_right _ k)),Nat.add_succ]
    apply Form.ex
    exact (ih (fun y => f y.1) (fun _ m => (d _ m).up) top).and (nextF top hq.up)

private theorem difference (h : Records u N) (hi : ∀ x, N ≤ i x)
    (p : Var E (fun x => clipped u (i x))) (s : Span u (fun _ => True) w) :
    ∃ a b : X → ℕ, Term (observed u) E a ∧ Term (observed u) E b ∧
      ∀ x, (a x : ℤ) - b x = w (i x) := by
  induction s with
  | nil => exact ⟨_,_,num _ _ 0,num _ _ 0,fun _ => by simp⟩
  | @shift k _ =>
    refine ⟨_,_,shift h hi p k,num _ _ 0,fun x => ?_⟩
    simp [clipped,Int.toNat_of_nonneg (h _ (le_trans (hi x) (Nat.le_add_right _ k))).1]
  | sub _ _ ih jh =>
    obtain ⟨a,b,t,z,e⟩ := ih
    obtain ⟨d,f,v,w,m⟩ := jh
    refine ⟨_,_,t.add w,z.add v,fun x => ?_⟩
    dsimp only
    rw [← e x,← m x]
    push_cast
    ring
  | scale k _ ih =>
    obtain ⟨a,b,t,z,e⟩ := ih
    refine ⟨_,_,(t.scale k.toNat).add (z.scale (-k).toNat),
      (z.scale k.toNat).add (t.scale (-k).toNat),fun x => ?_⟩
    dsimp only
    rw [← e x]
    push_cast
    have d : (k.toNat : ℤ) - (-k).toNat = k := by omega
    conv => rhs; lhs; rw [← d]
    ring

private theorem read (eq : Equation c u) (m : Content.Minimal r u) (h : Records u N)
    (hi : ∀ x, N ≤ i x) (p : Var E (fun x => clipped u (i x))) (sol : Equation c v)
    (z : Var E a) : Form (observed u) E (fun _ x => (a x : ℤ) = v (i x)) := by
  obtain ⟨k,nk,s⟩ := generate eq m sol
  obtain ⟨b,d,t,w,e⟩ := difference h hi p s
  let l := arg (observed u) z
  apply ((t.add (l.scale (-k).toNat)).eq (w.add (l.scale k.toNat))).change
  intro _ x
  have e' := e x
  have d' : (k.toNat : ℤ) - (-k).toNat = k := by omega
  have a' : (a x:ℤ)*k.toNat - (a x:ℤ)*(-k).toNat = k * a x := by
    rw [← mul_sub,d',mul_comm]
  rw [← mul_right_inj' nk]
  omega

private def box (u : ℕ → ℤ) (N : ℕ) (E : X → ℕ) (x : X × {i // N ≤ i}) :=
  Nat.pair (clipped u x.2.val) (E x.1)

private theorem anchor : Var (box u N E) (fun x => clipped u x.2.val) :=
  ⟨0,fun _ => Tarski.lookup_pair_zero _ _⟩

private theorem outer (z : Var E a) : Var (box u N E) (fun x => a x.1) := by
  obtain ⟨k,e⟩ := z
  exact ⟨k+1,fun x => by rw [box,Tarski.lookup_pair_succ,e]⟩

/-- Only the observation at i is quantified. The index is used in the
proof of correctness, not stored in the assignment. -/
private theorem someIndex {P : X → ℕ → Prop} (h : Records u N)
    (early : ∀ j, Form (observed u) E (fun _ x => P x j))
    (late : Form (observed u) (box u N E) (fun _ x => P x.1 x.2.val)) :
    Form (observed u) E (fun _ x => ∃ j, P x j) := by
  have before : Form (observed u) E (fun _ x => ∀ j : Fin N, ¬ P x j.val) :=
    Form.finite fun j => (early j.val).not
  obtain ⟨f,hf,e⟩ := late
  have query : Form (observed u) (push E)
      (fun z x => holds (observed u) (f z) (push E x)) := ⟨_,hf,fun _ _ => Iff.rfl⟩
  let b := clipped u N
  have tail : Form (observed u) E (fun z x => ∃ p : ℕ,
      (∃ i, (p:ℤ) = u i) ∧ ¬ p < b ∧ holds (observed u) (f z) (Nat.pair p (E x))) := by
    apply Form.ex
    exact ((arg (observed u) top).member 3 (.inl rfl)).and
      (((arg (observed u) top).lt (num _ _ b)).not.and query)
  apply (before.and tail.not).not.change
  intro z x
  have bn := (h N le_rfl).1
  unfold b clipped
  constructor
  · intro hn
    by_contra! no
    apply hn
    refine ⟨fun _ => no _,?_⟩
    rintro ⟨p,⟨j,ej⟩,le,code⟩
    have lj : N ≤ j := by
      by_contra! lt
      have := (h N le_rfl).2 _ lt
      omega
    apply no j
    apply (e z (x,⟨j,lj⟩)).mp
    have : clipped u j = p := by unfold clipped; omega
    simpa only [box,this] using code
  · rintro ⟨j,p⟩ ⟨init,fin⟩
    by_cases hj : j < N
    · exact init ⟨j,hj⟩ p
    have le : N ≤ j := le_of_not_gt hj
    have ge : u N ≤ u j := by
      rcases eq_or_lt_of_le le with eq|lt
      · rw [eq]
      · exact ((h j le).2 _ lt).le
    exact fin ⟨clipped u j,⟨j,by unfold clipped; omega⟩,by unfold clipped; omega,
      (e z (x,⟨j,le⟩)).mpr p⟩

private theorem signed (S : Signature) (z : Var E a) (k : ℤ) :
    Form S E (fun _ x => (a x:ℤ) = k) := by
  by_cases hk : 0 ≤ k
  · exact (literal S z k.toNat).change fun _ _ => by omega
  · exact (z.lt (S := S) z).change fun _ _ => by omega

theorem aligned (eq : Equation c u) (m : Content.Minimal r u) (g : Growing u)
    (s : Equation c v) (t : Equation c w) (x : Var E a) (y : Var E b) :
    Form (observed u) E (fun _ z => ∃ j, (a z:ℤ) = v j ∧ (b z:ℤ) = w j) := by
  obtain ⟨N,h⟩ := records g
  apply someIndex (P := fun z j => (a z:ℤ) = v j ∧ (b z:ℤ) = w j) h
  · intro j; exact (signed _ x (v j)).and (signed _ y (w j))
  exact (read eq m h (fun z => z.2.property) anchor s (outer x)).and
    (read eq m h (fun z => z.2.property) anchor t (outer y))

theorem defines (eq : Equation c u) (m : Content.Minimal r u) (g : Growing u)
    (s : Equation c v) : Defines (observed u) (fun x => ∃ i, (x:ℤ) = v i) := by
  apply close
  exact (aligned eq m g s s atTop atTop).change fun _ _ => by simp

theorem transfer (eq : Equation c u) (m : Content.Minimal r u) (g : Growing u)
    (s : Equation c v) : Translates (observed v) (observed u) :=
  single_tr (defines eq m g s)

end Extensions.Recovery
