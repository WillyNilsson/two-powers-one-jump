import Extensions.Degrees

/-! A family with one and the same annihilating polynomial. The two
branches are visible by parity of the *observations*. Adding an affine
index to the binary branch changes what can be recovered. -/
namespace Extensions.Indexed

open FixedQuery Substitution Pooling Formula Terms Clock Degrees

def branch (a d c n : ℕ) := 2*(2^n*a+n*d+c)

def sequence (a d c : ℕ) := weave (branch a d c) (fun n => 3^n)

def observed (a d c : ℕ) := single (fun x => ∃ i, x = sequence a d c i)

/-- The annihilator is (E²-2)(E²-3)(E²-1)². -/
theorem recurrence (a d c n : ℕ) :
    sequence a d c (n+8) + 17*sequence a d c (n+4) + 6*sequence a d c n =
    7*sequence a d c (n+6) + 17*sequence a d c (n+2) := by
  obtain ⟨i,h⟩ : ∃ i, n = 2*i ∨ n = 2*i+1 := ⟨n/2,by omega⟩
  rcases h with rfl | rfl
  · rw [show 2*i+8 = 2*(i+4) by omega,show 2*i+6 = 2*(i+3) by omega,
      show 2*i+4 = 2*(i+2) by omega,show 2*i+2 = 2*(i+1) by omega]
    simp only [sequence,even,branch,pow_add]
    ring
  · rw [show 2*i+1+8 = 2*(i+4)+1 by omega,show 2*i+1+6 = 2*(i+3)+1 by omega,
      show 2*i+1+4 = 2*(i+2)+1 by omega,show 2*i+1+2 = 2*(i+1)+1 by omega]
    simp only [sequence,odd,pow_add]
    ring

private theorem odd_pow (n : ℕ) : ¬∃ w, w+w = 3^n := by
  intro h
  obtain ⟨w,hw⟩ := h
  have cop := Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3)
  have := cop.eq_one_of_dvd (show 2 ∣ 3^n from ⟨w,by omega⟩)
  omega

variable {a d c : ℕ} {X : Type} {E u v : X → ℕ}

private theorem evenF (a d c : ℕ) (h : Var E v) :
    Form (observed a d c) E (fun _ x => ∃ n, v x = branch a d c n) := by
  have p := (arg (observed a d c) h).member 3 (.inl rfl)
  have q : Form (observed a d c) E (fun _ x => ∃ w, w+w = v x) := by
    apply Form.ex
    exact top.add top h.up
  apply (p.and q).change
  intro _ x
  dsimp only [observed,single,sequence]
  rw [union_range]
  constructor
  · rintro ⟨l|⟨n,e⟩,w⟩
    · exact l
    exact (odd_pow n (e ▸ w)).elim
  · rintro ⟨n,eq⟩
    exact ⟨Or.inl ⟨_,eq⟩,_,by rw [eq,branch,two_mul]⟩

theorem ternary (a d c : ℕ) : Defines (observed a d c) (power 3) := by
  apply close
  have p := (arg (observed a d c) atTop).member 3 (.inl rfl)
  apply (p.and (evenF a d c atTop).not).change
  intro _ x
  dsimp only [observed,single,sequence]
  rw [union_range]
  constructor
  · exact fun h => h.1.resolve_left h.2
  · rintro ⟨n,e⟩
    refine ⟨Or.inr ⟨n,e⟩,?_⟩
    rintro ⟨i,h⟩
    rw [e,branch,two_mul] at h
    exact odd_pow n ⟨_,h.symm⟩

private theorem mono (ha : 0 < a) (d c : ℕ) : StrictMono (branch a d c) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show i < i+1 by omega)) ha
  unfold branch
  rw [Nat.succ_mul i d]
  omega

/-- Two consecutive even observations identify both the index x and
the power w. Both equations are additive with fixed coefficients. -/
theorem recover (ha : 0 < a) (hd : 0 < d) (c x w : ℕ) :
    (∃ p q, Adjacent (branch a d c) p q ∧
      p = (w*a + x*d + c)*2 ∧ q = p + (w*a + d)*2) ↔ w = 2^x := by
  simp only [adjacent (mono ha d c)]
  constructor
  · rintro ⟨_,_,⟨i,rfl,rfl⟩,e,f⟩
    have step : branch a d c (i+1) = branch a d c i + (2^i*a+d)*2 := by
      unfold branch
      rw [pow_succ]
      ring
    have wp : w*a = 2^i*a := by omega
    have xp : x*d = i*d := by unfold branch at e; omega
    rw [Nat.eq_of_mul_eq_mul_right hd xp]
    exact Nat.eq_of_mul_eq_mul_right ha wp
  · rintro rfl
    refine ⟨_,_,⟨x,rfl,rfl⟩,?_,?_⟩ <;> unfold branch <;> (try rw [pow_succ]) <;> ring

theorem indexed (ha : 0 < a) (hd : 0 < d) (c : ℕ) : Exposes (observed a d c) := by
  refine ⟨?_,ternary _ _ _⟩
  intro X E x w hx hw
  simp only [← recover ha hd c]
  apply Form.ex
  apply Form.ex
  apply (adjacentF (evenF a d c) top.up top).and
  let S := observed a d c
  have u := (arg S hw.up.up).scale a
  have v := (arg S hx.up.up).scale d
  exact ((((u.add v).add (num S _ c)).scale 2).eqVar top.up).and
    (((arg S top.up).add ((u.add (num S _ d)).scale 2)).eqVar top)

theorem computable (a d c : ℕ) : Computable (sequence a d c) := by
  open Computable in
    have n := Primrec.nat_div.to_comp.comp Computable.id (const 2)
    have h := Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp
      Computable.id (const 2)) (const 0)
    have mul := Primrec.nat_mul.to_comp
    have add := Primrec.nat_add.to_comp
    apply (h.cond (mul.comp (const 2) (add.comp (add.comp
      (mul.comp ((Separation.primrec_power 2).to_comp.comp n) (const a))
      (mul.comp n (const d))) (const c))) ((Separation.primrec_power 3).to_comp.comp n)).of_eq
    intro x
    simp [Bool.cond_decide,sequence,weave,branch]

theorem complete (ha : 0 < a) (hd : 0 < d) (c : ℕ) : Complete (observed a d c) :=
  Degrees.enumerable (indexed ha hd c) (range_re (computable a d c))

/-- For zero slope the even part is a rescaled translate of the powers
of two. The inverse needs no division on variables. -/
theorem unindexed (ha : 0 < a) (c : ℕ) :
    Translates two (observed a 0 c) ∧ Translates (observed a 0 c) two := by
  let S := observed a 0 c
  have bin : Defines S (power 2) := by
    apply close
    have q : Form S id (fun _ x => ∃ z, (∃ i, z = branch a 0 c i) ∧
        z = (Tarski.lookup x 0 * a + c)*2) := by
      apply Form.ex
      exact (evenF a 0 c top).and
        ((((arg S atTop.up).scale a).add (num S _ c)).scale 2 |>.eqVar top)
    apply q.change
    intro _ x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,e⟩
      simp only [branch,Nat.mul_zero,Nat.add_zero] at e
      exact ⟨i,Nat.eq_of_mul_eq_mul_right ha (by omega)⟩
    · rintro ⟨i,e⟩
      exact ⟨_,⟨i,rfl⟩,by rw [e]; unfold branch; ring⟩
  have inv : Defines two (fun x => ∃ i, x = sequence a 0 c i) := by
    apply close
    have q : Form two id (fun _ x => ∃ z, power 2 z ∧ Tarski.lookup x 0 = (z*a+c)*2) := by
      apply Form.ex
      exact top.bin.and ((((arg two top).scale a).add (num two _ c)).scale 2 |>.eqVar atTop.up)
    apply (q.not.and atTop.ternary.not).not.change
    intro _ x
    unfold sequence
    rw [union_range]
    have eq : (∃ z, power 2 z ∧ Tarski.lookup x 0 = (z*a+c)*2) ↔
        ∃ i, Tarski.lookup x 0 = branch a 0 c i := by
      constructor
      · rintro ⟨_,⟨i,rfl⟩,e⟩
        exact ⟨i,by rw [e]; unfold branch; ring⟩
      · rintro ⟨i,e⟩
        exact ⟨_,⟨i,rfl⟩,by rw [e]; unfold branch; ring⟩
    rw [eq]
    unfold power
    tauto
  exact ⟨pair_tr bin (ternary a 0 c),single_tr inv⟩

theorem same_degree (ha : 0 < a) (c : ℕ) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (observed a 0 c)) ↔ Nat.RecursiveIn O (truth two)) ∧
    (Jump.Compiles O (holds (observed a 0 c)) ↔ Jump.Compiles O (holds two)) := by
  obtain ⟨l,r⟩ := unindexed ha c
  exact ⟨⟨l.decide,r.decide⟩,⟨l.compiler,r.compiler⟩⟩

end Extensions.Indexed
