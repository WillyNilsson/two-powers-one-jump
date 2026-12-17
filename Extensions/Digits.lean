import Extensions.OneJump

/-! An effective pumping bound for one base. A prefix colour records
carries and the possible colours after binding another variable. -/
namespace Extensions.Digits
open FixedQuery Tarski Pooling Substitution Towers
open scoped Classical

abbrev Bits := Bool × Bool × Bool × Bool × Bool × Bool

noncomputable def bits (b m d x : ℕ) : Bits :=
  let a := lookup x d.unpair.1 % m
  let c := lookup x d.unpair.2.unpair.1 % m
  let e := lookup x d.unpair.2.unpair.2 % m
  (decide (a+c=e),decide (a+c=m+e),decide (a≤c),decide (a=d.unpair.2),
    decide (power b a),decide (a=0))

def Hue : ℕ → Type
  | 0 => Unit
  | n+1 => Bits × Hue n × Hue n × Set (Hue n)

instance hue_finite (n : ℕ) : Finite (Hue n) := by
  induction n with
  | zero => rw [Hue]; infer_instance
  | succ n ih => rw [Hue]; infer_instance

noncomputable def colour (b m : ℕ) : (n : ℕ) → ℕ → ℕ → Hue n
  | 0,_,_ => ()
  | n+1,z,x =>
    let d := (z-1).unpair.2
    let i := if (z-1).unpair.1 = 4 then d else d.unpair.1
    (bits b m d x,colour b m n i x,colour b m n d.unpair.2 x,
      Set.range fun y => colour b m n d (Nat.pair y x))

def count : ℕ → ℕ
  | 0 => 1
  | n+1 => 64*(count n*(count n*2^(count n)))

theorem card (n : ℕ) : ∀ [Fintype (Hue n)], Fintype.card (Hue n) = count n := by
  induction n with
  | zero => intro; exact Fintype.card_congr (show Hue 0 ≃ Unit from Equiv.refl _) |>.trans Fintype.card_unit
  | succ n ih =>
    intro
    let inst := Fintype.ofFinite (Hue n)
    apply (Fintype.card_congr (show Hue (n+1) ≃ Bits × Hue n × Hue n × Set (Hue n)
      from Equiv.refl _)).trans
    simp [count,Bits,ih]

theorem count_c : Computable count := by
  open Computable in
    have mul := Primrec.nat_mul.to_comp
    let step (_ : ℕ) (p : ℕ × ℕ) := 64*(p.2*(p.2*2^p.2))
    have hc : Computable₂ step := mul.comp (const 64) (mul.comp (snd.comp snd)
      (mul.comp (snd.comp snd) ((Separation.primrec_power 2).to_comp.comp (snd.comp snd))))
    apply (Computable.nat_rec Computable.id (const 1) hc).of_eq
    intro x
    simp only [id_eq]
    induction x <;> simp [count,step, *]

theorem prefix_eq (b m n z x y : ℕ)
    (h : ∀ i, lookup x i % m = lookup y i % m) :
    colour b m n z x = colour b m n z y := by
  induction n generalizing z x y with
  | zero => rfl
  | succ n ih =>
    rw [colour,colour]
    have f (i j) : colour b m n j (Nat.pair i x) = colour b m n j (Nat.pair i y) := by
      apply ih
      rintro (_|t) <;> simp [h]
    simp only [bits,h,ih _ _ _ h,f]; rfl

private theorem add_iff (a c e m : ℕ) (p : 0 < m) :
    a+c=e ↔ (a%m+c%m=e%m ∧ a/m+c/m=e/m) ∨
      (a%m+c%m=m+e%m ∧ a/m+c/m+1=e/m) := by
  have ea := Nat.mod_add_div a m
  have ec := Nat.mod_add_div c m
  have ee := Nat.mod_add_div e m
  have la := Nat.mod_lt a p
  have lc := Nat.mod_lt c p
  have le := Nat.mod_lt e p
  constructor
  · intro h
    have f : a/m+c/m ≤ e/m := by
      by_contra! no
      have g := Nat.mul_le_mul_left m no
      rw [Nat.mul_add,Nat.mul_succ] at g; omega
    have g : e/m ≤ a/m+c/m+1 := by
      by_contra! no
      have r := Nat.mul_le_mul_left m no
      simp only [Nat.mul_succ,Nat.mul_add] at r; omega
    rcases Nat.eq_or_lt_of_le f with l|l
    · left; have r := congrArg (m * ·) l; rw [Nat.mul_add] at r; omega
    · right
      have r := congrArg (m * ·) (show a/m+c/m+1=e/m by omega)
      rw [Nat.mul_succ,Nat.mul_add] at r; omega
  · rintro (⟨_,h⟩|⟨_,h⟩) <;> have r := congrArg (m * ·) h <;>
      simp only [Nat.mul_succ,Nat.mul_add] at r <;> omega

private theorem le_iff (a c m : ℕ) (p : 0 < m) :
    a ≤ c ↔ a/m < c/m ∨ a/m=c/m ∧ a%m≤c%m := by
  have ea := Nat.mod_add_div a m
  have ec := Nat.mod_add_div c m
  have la := Nat.mod_lt a p
  have lc := Nat.mod_lt c p
  rcases lt_trichotomy (a/m) (c/m) with h|h|h
  · have := Nat.mul_le_mul_left m h; rw [Nat.mul_succ] at this; omega
  · rw [h] at ea; omega
  · have := Nat.mul_le_mul_left m h; rw [Nat.mul_succ] at this; omega

private theorem power_iff (b i a : ℕ) (p : 1 < b) :
    power b a ↔ (power b (a%b^i) ∧ a/b^i = 0) ∨
      (a%b^i=0 ∧ power b (a/b^i)) := by
  constructor
  · rintro ⟨k,rfl⟩
    rcases lt_or_ge k i with h|h
    · have e := Nat.pow_lt_pow_right p h
      rw [Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]
      exact Or.inl ⟨⟨k,rfl⟩,rfl⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
      exact Or.inr ⟨rfl,j,rfl⟩
  · have e := Nat.mod_add_div a (b^i)
    rintro (⟨⟨k,h⟩,g⟩|⟨g,⟨k,h⟩⟩)
    · exact ⟨k,by rw [g,mul_zero,add_zero,h] at e; exact e.symm⟩
    · exact ⟨i+k,by rw [g,zero_add,h,← pow_add] at e; exact e.symm⟩

private theorem lit_iff {d m : ℕ} (a : ℕ) (h : d < m) :
    a=d ↔ a%m=d ∧ a/m=0 := by
  constructor
  · rintro rfl; exact ⟨Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h⟩
  · rintro ⟨e,g⟩
    have := Nat.mod_add_div a m
    rw [g,mul_zero,add_zero] at this
    exact this.symm.trans e

def High (b i j x y : ℕ) := ∀ t, lookup x t / b^i = lookup y t / b^j

theorem atom_iff {b i j x y d : ℕ} (p : 1 < b) (hi : d ≤ i) (hj : d ≤ j)
    (l : bits b (b^i) d x = bits b (b^j) d y) (h : High b i j x y) (t : ℕ) :
    atomic (single (power b)) t d x ↔ atomic (single (power b)) t d y := by
  simp only [bits,Prod.mk.injEq,decide_eq_decide] at l
  obtain ⟨a,c,e,f,g,k⟩ := l
  have m := (Nat.unpair_right_le d).trans_lt (hi.trans_lt (Nat.lt_pow_self p))
  have n := (Nat.unpair_right_le d).trans_lt (hj.trans_lt (Nat.lt_pow_self p))
  unfold High at h
  unfold atomic single
  split_ifs
  · rw [add_iff _ _ _ (b^i) (by positivity),add_iff (lookup y _) _ _ (b^j) (by positivity)]
    simp only [a,c,h]
  · rw [le_iff _ _ (b^i) (by positivity),le_iff (lookup y _) _ (b^j) (by positivity)]
    simp only [e,h]
  · rw [lit_iff _ m,lit_iff (lookup y _) n]; simp only [f,h]
  · rw [power_iff b i _ p,power_iff b j (lookup y _) p]; simp only [g,k,h]

theorem descend {b i j n d x y : ℕ} (p : 1 < b)
    (l : Set.range (fun w => colour b (b^i) n d (Nat.pair w x)) =
      Set.range (fun w => colour b (b^j) n d (Nat.pair w y)))
    (h : High b i j x y) (a : ℕ) :
    ∃ c, colour b (b^i) n d (Nat.pair a x) = colour b (b^j) n d (Nat.pair c y) ∧
      High b i j (Nat.pair a x) (Nat.pair c y) := by
  have mem : colour b (b^i) n d (Nat.pair a x) ∈ Set.range (fun w => colour b (b^j) n d (Nat.pair w y)) := by rw [← l]; exact Set.mem_range_self a
  obtain ⟨w,e⟩ : ∃ w, colour b (b^j) n d (Nat.pair w y) =
      colour b (b^i) n d (Nat.pair a x) := mem
  refine ⟨w%b^j+b^j*(a/b^i),e.symm.trans (prefix_eq _ _ _ _ _ _ ?_),?_⟩
  · rintro (_|k) <;> simp [Nat.add_mul_mod_self_left]
  · rintro (_|k)
    · have l := Nat.mod_lt w (Nat.pow_pos (by omega : 0 < b) (n := j))
      simp [Nat.add_mul_div_left _ _ (by positivity : 0 < b^j),Nat.div_eq_of_lt l]
    · simpa only [lookup_pair_succ] using h k

theorem preserve {b i j n d x y : ℕ} (p : 1 < b) (a : d ≤ i) (c : d ≤ j) (g : d < n)
    (l : colour b (b^i) n d x = colour b (b^j) n d y) (h : High b i j x y) :
    holds (single (power b)) d x ↔ holds (single (power b)) d y := by
  induction n generalizing i j d x y with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero => simp [holds]
    | succ k =>
      have := Nat.unpair_right_le k
      have := Nat.unpair_right_le k.unpair.2
      have := Nat.unpair_left_le k.unpair.2
      simp only [colour,Nat.add_sub_cancel] at l
      have l := Prod.mk.inj l
      have l := And.intro l.1 (And.intro (Prod.mk.inj l.2).1 (Prod.mk.inj (Prod.mk.inj l.2).2))
      rw [holds,holds]
      split_ifs
      · rename_i e
        simp only [e] at l
        exact not_congr (ih (by omega) (by omega) (by omega) l.2.1 h)
      · rename_i e _
        simp only [e] at l
        exact and_congr (ih (by omega) (by omega) (by omega) l.2.1 h)
          (ih (by omega) (by omega) (by omega) l.2.2.1 h)
      · constructor
        · rintro ⟨u,t⟩
          obtain ⟨v,q,r⟩ := descend p l.2.2.2 h u
          exact ⟨v,(ih (by omega) (by omega) (by omega) q r).mp t⟩
        · rintro ⟨u,t⟩
          obtain ⟨v,q,r⟩ := descend p l.2.2.2.symm (fun k => (h k).symm) u
          exact ⟨v,(ih (by omega) (by omega) (by omega) q r).mp t⟩
      · exact atom_iff p (by omega) (by omega) l.1 h _

theorem lookup_le (x i : ℕ) : lookup x i ≤ x := by
  induction i generalizing x with
  | zero => exact Nat.unpair_left_le _
  | succ i ih => exact (ih _).trans (Nat.unpair_right_le _)

theorem pump (b : ℕ) (p : 1 < b) (z d x : ℕ) (le : d ≤ z)
    (h : ∃ y, holds (single (power b)) d (Nat.pair y x)) :
    ∃ y ≤ b^(x+z+count (z+1)), holds (single (power b)) d (Nat.pair y x) := by
  let y := Nat.find h
  have t := Nat.find_spec h
  refine ⟨y,?_,t⟩
  by_contra! no
  let inst := Fintype.ofFinite (Hue (z+1))
  let C := count (z+1)
  let f (i : Fin (C+1)) := colour b (b^(x+z+i.val)) (z+1) d (Nat.pair y x)
  obtain ⟨i,j,e,l⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [card,Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨i,j,a,r⟩ : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne e with lt|lt
    · exact ⟨i,j,lt,l⟩
    · exact ⟨j,i,lt,l.symm⟩
  let u := x+z+i.val
  let v := x+z+j.val
  have iv : u < v := Nat.add_lt_add_left a _
  have g : b^v < y := (Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _)).trans_lt no
  let w' := y%b^u+b^u*(y/b^v)
  have low : ∀ k, lookup (Nat.pair y x) k % b^u = lookup (Nat.pair w' x) k % b^u := by
    rintro (_|k) <;> simp [w',Nat.add_mul_mod_self_left]
  have hi : High b v u (Nat.pair y x) (Nat.pair w' x) := by
    rintro (_|k)
    · have l := Nat.mod_lt y (Nat.pow_pos (by omega : 0 < b) (n := u))
      simp [w',Nat.add_mul_div_left _ _ (by positivity : 0 < b^u),Nat.div_eq_of_lt l]
    · have h₁ := (lookup_le x k).trans_lt ((show x ≤ u by unfold u; omega).trans_lt
        (Nat.lt_pow_self p))
      have h₂ := h₁.trans (Nat.pow_lt_pow_right p iv)
      simp [Nat.div_eq_of_lt h₁,Nat.div_eq_of_lt h₂]
  have small : w' < y := by
    have e : y/b^v < y/b^u := by
      have q : 0 < y/b^v := Nat.div_pos g.le (by positivity)
      have dbl : 2*b^u ≤ b^v := by
        apply le_trans _ (Nat.pow_le_pow_right (by omega) iv)
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ p
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc (y/b^v+1)*b^u ≤ (y/b^v*2)*b^u := Nat.mul_le_mul_right _ (by omega)
        _ ≤ y/b^v*b^v := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ dbl
        _ ≤ _ := Nat.div_mul_le_self y _
    exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left e (by positivity : 0 < b^u))
      (y%b^u)).trans_eq (Nat.mod_add_div _ _)
  have eq := r.symm.trans (prefix_eq b (b^u) (z+1) d _ _ low)
  exact Nat.find_min h small ((preserve (i := v) (j := u) p (by unfold v; omega) (by unfold u; omega)
    (by omega) eq hi).mp t)

end Extensions.Digits
