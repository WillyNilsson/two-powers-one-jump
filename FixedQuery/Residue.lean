import FixedQuery.Separation

/-!
# Congruences by unary point tests

The alphabet is finite for a fixed modulus. A branch specifies a residue
for each free parameter and each sequence occurrence. Parameter tests
use only the exceptional origin and index tests use radius zero. The
argument works for unrelated computable sequences and repeated indices.
-/

namespace FixedQuery.Separation
open Local Computable

variable {X V W : Type} [Primcodable X] {D : Blocks (X × ℕ)} {o : V} {k d : ℕ}

private def Realizes (D : Blocks (X × ℕ)) (o : V) (P : X → (V → Point) → Prop) : Prop :=
  ∃ F : Formula D V, F.Effective ∧ ∀ x s ρ, (ρ o).block = 0 →
    (F.sat (x,s) ρ ↔ P x ρ)

variable {P Q : X → (V → Point) → Prop}

private theorem Realizes.iff (a : Realizes D o P) (h : ∀ x ρ, P x ρ ↔ Q x ρ) :
    Realizes D o Q := by
  obtain ⟨F,hF,he⟩ := a
  exact ⟨F,hF,fun x s ρ ho => (he x s ρ ho).trans (h x ρ)⟩

private theorem Realizes.both (a : Realizes D o P) (b : Realizes D o Q) :
    Realizes D o (fun x ρ => P x ρ ∧ Q x ρ) := by
  obtain ⟨F,hF,h⟩ := a
  obtain ⟨G,hG,g⟩ := b
  exact ⟨.conj F G,⟨hF,hG⟩,fun x s ρ ho => and_congr (h x s ρ ho) (g x s ρ ho)⟩

private theorem Realizes.either (a : Realizes D o P) (b : Realizes D o Q) :
    Realizes D o (fun x ρ => P x ρ ∨ Q x ρ) := by
  obtain ⟨F,hF,h⟩ := a
  obtain ⟨G,hG,g⟩ := b
  exact ⟨F.disj G,⟨hF,hG⟩,fun x s ρ ho =>
    (F.sat_disj G _ _).trans (or_congr (h x s ρ ho) (g x s ρ ho))⟩

private theorem Realizes.neg (a : Realizes D o P) :
    Realizes D o (fun x ρ => ¬ P x ρ) := by
  obtain ⟨F,hF,h⟩ := a
  exact ⟨.neg F,hF,fun x s ρ ho => not_congr (h x s ρ ho)⟩

private theorem constant (p : Prop) : Realizes D o (fun _ _ => p) := by
  by_cases h : p
  · exact ⟨.word .top,trivial,fun _ _ _ _ => iff_of_true trivial h⟩
  · exact ⟨.neg (.word .top),trivial,fun _ _ _ _ => iff_of_false (fun hn => hn trivial) h⟩

private theorem any_of_finite [Fintype W] (R : W → X → (V → Point) → Prop)
    (h : ∀ j, Realizes D o (R j)) :
    Realizes D o (fun x ρ => ∃ j, R j x ρ) := by
  classical
  have aux (s : Finset W) : Realizes D o (fun x ρ => ∃ j ∈ s, R j x ρ) := by
    induction s using Finset.induction_on with
    | empty => exact (constant False).iff (fun _ _ => by simp)
    | insert j s _ ih => exact ((h j).either ih).iff (fun _ _ => by simp)
  exact (aux Finset.univ).iff (fun _ _ => by simp)

private theorem all_of_finite [Fintype W] (R : W → X → (V → Point) → Prop)
    (h : ∀ j, Realizes D o (R j)) :
    Realizes D o (fun x ρ => ∀ j, R j x ρ) :=
  (any_of_finite (fun j x ρ => ¬ R j x ρ) (fun j => (h j).neg)).neg.iff
    (fun _ _ => by simp)

/-- The only input-dependent color here vanishes outside block zero. -/
private theorem free_residue {f : X → ℕ} (hf : Computable f) (r : Fin d) :
    Realizes D o (fun x _ => f x % d = r.val) := by
  let c : Color D := {
    height := 1
    bit := fun i k => decide (k = 0) && decide (f i.1 % d = r.val)
    stable := by
      intro i j k l hk hl _
      simp [show k ≠ 0 by omega, show l ≠ 0 by omega]
  }
  have hc : Computable₂ c.bit :=
    Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp snd (const 0))
      (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp (hf.comp (fst.comp fst)) (const d)) (const r.val))
  exact ⟨.word (.bit c o), hc,fun _ _ _ ho => by
    simp [Formula.sat,Word.sat,letters,pos,c,ho]⟩

private theorem point_residue (u : V) {f : ℕ → ℕ} (hf : Computable f) (r : Fin d) :
    Realizes D o (fun _ ρ => f (ρ u).index % d = r.val) := by
  let a : Atom D V := {
    vars := [u]
    used := ⟨u,by simp⟩
    rad := 0
    height := 0
    test := fun _ ρ => decide (f (ρ u).index % d = r.val)
    depends := by
      intro _ ρ σ h
      rw [h u (by simp)]
    narrow := by
      intro _ ρ _ i hi j hj
      obtain rfl := List.mem_singleton.mp hi
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨le_rfl, le_rfl⟩
    stable := by
      intro i j ρ σ h
      rw [(h u (by simp)).2.2.2]
  }
  have ha : a.Effective := by
    intro Y _ i ρ _ hρ
    exact Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp (hf.comp (hρ u).2) (const d)) (const r.val)
  exact ⟨.atom a,ha,fun _ _ _ _ => decide_eq_true_iff⟩

private theorem remainder_dvd (n : ℕ) {r : Fin d} (h : n % d = r.val) :
    (d : ℤ) ∣ (n : ℤ) - r.val := by
  refine ⟨(n / d : ℕ), ?_⟩
  have he := congrArg (fun m : ℕ => (m : ℤ)) (Nat.mod_add_div n d)
  simp only [h,Nat.cast_add,Nat.cast_mul] at he
  omega

private theorem residue_eq (l r : ℕ) (a : Fin k → ℤ) (y : Fin k → ℕ)
    {u w : Fin d} {c : Fin k → Fin d} (hu : l % d = u.val) (hw : r % d = w.val)
    (hc : ∀ j, y j % d = (c j).val) :
    (d : ℤ) ∣ (u.val : ℤ) - w.val + ∑ j, a j * (c j).val ↔
      (d : ℤ) ∣ (l : ℤ) - r + ∑ j, a j * y j := by
  have hs : (d : ℤ) ∣ (∑ j, a j * (y j : ℤ)) - ∑ j, a j * (c j).val := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (remainder_dvd _ (hc j)) _
  symm
  apply dvd_iff_dvd_of_dvd_sub
  rw [add_sub_add_comm, sub_sub_sub_comm]
  exact dvd_add (dvd_sub (remainder_dvd _ hu) (remainder_dvd _ hw)) hs

/-- Only computability of the individual sequences is needed for modular
tests. No monotonicity, growth bound or eventual periodicity is used. -/
theorem congruence_family (D : Blocks (X × ℕ)) (a : Fin k → ℤ) (v : Fin k → V)
    (o : V) {l r : X → ℕ} (hl : Computable l) (hr : Computable r)
    {f : Fin k → ℕ → ℕ} (hf : ∀ j, Computable (f j)) (d : ℕ) (hd : 0 < d) :
    ∃ F : Formula D V, F.Effective ∧ ∀ x s ρ, (ρ o).block = 0 →
      (F.sat (x,s) ρ ↔
        (d : ℤ) ∣ (l x : ℤ) - r x + ∑ j, a j * f j (ρ (v j)).index) := by
  let R (u w : Fin d) (c : Fin k → Fin d) (x : X) (ρ : V → Point) :=
    l x % d = u.val ∧ r x % d = w.val ∧
    (∀ j, f j (ρ (v j)).index % d = (c j).val) ∧
    (d : ℤ) ∣ (u.val : ℤ) - w.val + ∑ j, a j * (c j).val
  have each (u w : Fin d) (c : Fin k → Fin d) : Realizes D o (R u w c) :=
    (free_residue hl u).both ((free_residue hr w).both
      ((all_of_finite (fun j _ ρ => f j (ρ (v j)).index % d = (c j).val)
        (fun j => point_residue (v j) (hf j) (c j))).both (constant _)))
  have many : Realizes D o (fun x ρ => ∃ u w c, R u w c x ρ) :=
    any_of_finite (fun u x ρ => ∃ w c, R u w c x ρ) fun u =>
    any_of_finite (fun w x ρ => ∃ c, R u w c x ρ) fun w => any_of_finite (R u w) (each u w)
  apply many.iff
  intro x ρ
  let y (j : Fin k) := f j (ρ (v j)).index
  constructor
  · rintro ⟨u,w,c,hu,hw,hc,h⟩
    exact (residue_eq _ _ a y hu hw hc).mp h
  · intro h
    let rem (n : ℕ) : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
    refine ⟨rem (l x), rem (r x), fun j => rem (y j), rfl, rfl, fun _ => rfl, ?_⟩
    exact (residue_eq (l x) (r x) a y (u := rem (l x)) (w := rem (r x))
      (c := fun j => rem (y j)) rfl rfl (fun _ => rfl)).mpr h

/-- The arithmetic congruence atom on the dyadic point structure. -/
theorem congruence (base : X) (B : ℕ) (a : Fin k → ℤ) (v : Fin k → V) (o : V)
    {l r : X → ℕ} (hl : Computable l) (hr : Computable r) (d : ℕ) (hd : 0 < d) :
    ∃ F : Formula (dyadic base) V, F.Effective ∧ ∀ x s ρ, (ρ o).block = 0 →
      (F.sat (x,s) ρ ↔ (d : ℤ) ∣ (l x : ℤ) - r x +
        Table.linear B a (fun j => (ρ (v j)).index)) := by
  have hf : Computable (fun n : ℕ => n * B ^ n) :=
    Primrec.nat_mul.to_comp.comp Computable.id (primrec_power B).to_comp
  simpa only [Table.linear,Table.term,Nat.cast_mul,Nat.cast_pow] using
    congruence_family (dyadic base) a v o hl hr (f := fun _ n => n * B ^ n)
      (fun _ => hf) d hd

end FixedQuery.Separation
