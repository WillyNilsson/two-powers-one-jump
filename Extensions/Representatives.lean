import Extensions.Splice
import Extensions.Towers

/-! A non-effective choice of a maximal finite set of extension colours
at each rank gives an elementary bound on representatives. -/
namespace Extensions.Colours
open Anchors Transport FixedQuery.Eliminate Towers
variable {F : Frame} {W : Cut → Prop} {s : Cut} {I : Type} {n : ℕ}

theorem returns (p : Persistent F W) (w : W s) :
    ∃ k, ∀ x, ∃ d : Cut, W (s+d) ∧ x < d.1 ∧ x < d.2 ∧
      (s+d).1 ≤ tower k x ∧ (s+d).2 ≤ tower k x := by
  obtain ⟨D,h⟩ := p s w
  obtain ⟨c,g⟩ := Approximation.simultaneousBound F.e.slow F.P D F.period
  have a : Dom (fun x => 2^(2*x+1)) :=
    (((const 2).mul input).add (const 1)).exp (by decide) (by decide)
  obtain ⟨k,e⟩ := (const (s.1+s.2)).add (((const (2*F.P*F.P)).mul
    ((const (c+4)).add ((const 2).mul a))).add (const 2))
  refine ⟨k,fun x => ?_⟩
  obtain ⟨u,v,b,lo,_,m,l,r⟩ := g (2*x+1)
  have f := r.2.1
  have hi : v ≤ u+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) v).trans (by omega)
  have low : x < v := by
    have le : 2^u ≤ 2^(2*v+1) := by
      rw [pow_succ,pow_mul,Nat.mul_comm]
      exact r.1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) _))
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    omega
  have bound := e x
  dsimp only at bound
  exact ⟨(u,v),h (u,v) ⟨m,l,r⟩,by dsimp; omega,low,by dsimp; omega,by dsimp; omega⟩

def nil : Empty → Point := Empty.elim

theorem empty_atoms (F : Frame) (s t : Cut) : atoms F s nil = atoms F t nil := by
  apply Prod.ext
  · funext i; exact i.elim
  ·
    funext l
    obtain ⟨_|⟨⟨_,i⟩,_⟩,_⟩ := l
    · simp [atoms,row,lab,val,expand]
    · exact i.elim

structure Patch (F : Frame) (n : ℕ) (W : Cut → Prop) : Prop where
  live : ∃ s, W s
  stable : Persistent F W
  regular : ∀ s, W s → Regular F s
  same : ∀ s t, W s → W t → colour F s nil n = colour F t nil n

private theorem bound {I : Type} [Finite I] (f : I → ℕ) : ∃ k, ∀ i, f i ≤ k := by
  obtain ⟨k,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨k,fun i => h (Set.mem_range_self i)⟩

theorem local_const [Finite I] (a : Patch F n W) (w : W s) (u : I → Point) :
    ∃ D, ∀ d, Near F D d → colour F s u n = colour F (s+d) u n := by
  obtain ⟨k,h⟩ := bound (fun i => (u i).2)
  obtain ⟨_,g⟩ := returns a.stable w
  obtain ⟨b,v,l,r,_⟩ := g (k+box F)
  obtain ⟨D₁,f₁⟩ := a.stable _ w
  obtain ⟨D₂,f₂⟩ := a.stable _ v
  refine ⟨D₁+D₂+depth F (s+b),fun d near => ?_⟩
  have v' : W (s+d+b) := by rw [add_right_comm]; exact f₂ d (near.down (by omega))
  have far : box F * scale F s ≤ scale F (s+b) := by
    simp only [scale,Prod.fst_add,pow_add,← Nat.mul_assoc]
    rw [Nat.mul_comm (box F),Nat.mul_right_comm]
    have := Nat.lt_two_pow_self (n := b.1)
    gcongr; omega
  have br : Bridge F s b d := ⟨a.regular _ w,a.regular _ (f₁ d (near.down (by omega))),
    a.regular _ v,a.regular _ v',far,near.down (by omega)⟩
  apply splice br _ (a.same _ _ v v')
  intro i
  have hi := h i
  exact Or.inl ⟨by unfold Below; split <;> omega,rfl⟩

def extensions (F : Frame) (n : ℕ) (s : Cut) :=
  Set.range fun p => colour F s (push p nil) n

def Short (F : Frame) (n : ℕ) (k : ℕ) (s : Cut) :=
  ∀ p : Point, ∃ q : Point, q.2 ≤ k ∧ colour F s (push p nil) n = colour F s (push q nil) n

theorem refine_patch (a : Patch F n W) :
    ∃ V k, Patch F (n+1) V ∧ ∀ s, V s → Short F n k s := by
  let R := Set.range (fun s : {s // W s} => extensions F n s.val)
  obtain ⟨s,w⟩ := a.live
  obtain ⟨_,⟨⟨t,v⟩,rfl⟩,mx⟩ := (Set.toFinite R).exists_maximal
    ⟨_,Set.mem_range_self (⟨s,w⟩ : {s // W s})⟩
  let S := extensions F n t
  have choose (i : S) : ∃ p, colour F t (push p nil) n = i.val := i.property
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice choose
  obtain ⟨k,hk⟩ := bound (fun i => (p i).2)
  let V := fun s => W s ∧ ∀ i : S, colour F s (push (p i) nil) n = i.val
  have eq (s) (z : V s) : extensions F n s = S := by
    have le : S ⊆ extensions F n s := fun i h => ⟨p ⟨i,h⟩,z.2 ⟨i,h⟩⟩
    exact Set.Subset.antisymm (mx (Set.mem_range_self (⟨s,z.1⟩ : {s // W s})) le) le
  refine ⟨V,k,⟨⟨t,v,hp⟩,?_,fun s h => a.regular s h.1,?_⟩,?_⟩
  · intro s hs
    obtain ⟨D,hD⟩ := a.stable s hs.1
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun i => local_const a hs.1 (push (p i) nil))
    obtain ⟨b,hb⟩ := bound f
    refine ⟨D+b,fun d near => ⟨hD d (near.down (by omega)),fun i => ?_⟩⟩
    exact (hf i d (near.down ((hb i).trans (Nat.le_add_left _ _)))).symm.trans (hs.2 i)
  · intro s t x y
    rw [colour,colour]
    exact Prod.ext (empty_atoms _ _ _) ((eq s x).trans (eq t y).symm)
  · intro s h q
    have mem : colour F s (push q nil) n ∈ S := by
      rw [← eq s h]; exact Set.mem_range_self q
    exact ⟨p ⟨_,mem⟩,hk ⟨_,mem⟩,(h.2 ⟨_,mem⟩).symm⟩

theorem patch (F : Frame) (n : ℕ) : ∃ W, Patch F n W := by
  induction n with
  | zero => exact ⟨Regular F,⟨0,origin F⟩,regular_open F,fun _ h => h,
      fun s t _ _ => empty_atoms F s t⟩
  | succ n ih =>
    obtain ⟨_,_,p,_⟩ := refine_patch ih.choose_spec
    exact ⟨_,p⟩

theorem representatives (F : Frame) (n : ℕ) :
    ∃ k l, ∀ x, ∃ s : Cut, Regular F s ∧ x < s.1 ∧ x < s.2 ∧
      s.1 ≤ tower k x ∧ s.2 ≤ tower k x ∧ Short F n l s := by
  obtain ⟨_,l,p,sm⟩ := refine_patch (patch F n).choose_spec
  obtain ⟨s,w⟩ := p.live
  obtain ⟨k,h⟩ := returns p.stable w
  refine ⟨k,l,fun x => ?_⟩
  obtain ⟨d,v,u,g,e⟩ := h x
  exact ⟨_,p.regular _ v,by simp; omega,by simp; omega,e.1,e.2,sm _ v⟩

end Extensions.Colours
