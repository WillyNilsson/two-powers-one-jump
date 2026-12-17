import Extensions.Digits
import Extensions.Masked

/-! A computable height suffices in one base. Use the same tabulation
as BoundedEval, overriding the membership atom only. -/
namespace Extensions.Unary
open FixedQuery Tarski Pooling Substitution Towers Computable BoundedEval
open scoped Classical
variable {X : Type} [Primcodable X] (P : ℕ → Prop)

noncomputable def branch (k : ℕ) (f : ℕ → Bool) (a : ℕ) : Bool :=
  let z := a.unpair.1
  let x := a.unpair.2
  let t := (z-1).unpair.1
  let d := (z-1).unpair.2
  if z = 0 then false
  else if t = 4 then layer k f a
  else if t = 5 then layer k f a
  else if t = 6 then layer k f a
  else decide (atomic (single P) t d x)

variable (hp : Computable (fun x => decide (P x)))

include hp in
theorem atomic_c {t d x : X → ℕ} (ht : Computable t) (hd : Computable d) (hx : Computable x) :
    Computable (fun a => decide (atomic (single P) (t a) (d a) (x a))) := by
  have hv := lookup_comp.comp hx (fst.comp (unpair.comp hd))
  have hr := snd.comp (unpair.comp hd)
  have hw := lookup_comp.comp hx (fst.comp (unpair.comp hr))
  have hc := lookup_comp.comp hx (snd.comp (unpair.comp hr))
  have e := Primrec.eq.decide.to_comp (α := ℕ)
  apply ((e.comp ht (const 0)).cond (e.comp (Primrec.nat_add.to_comp.comp hv hw) hc)
    ((e.comp ht (const 1)).cond (Primrec.nat_le.decide.to_comp.comp hv hw)
      ((e.comp ht (const 2)).cond (e.comp hv hr) (hp.comp hv)))).of_eq
  intro i
  simp only [Bool.cond_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [atomic]
  split_ifs <;> simp; rfl


include hp in
theorem branch_c {k a : X → ℕ} {f : X → ℕ → Bool}
    (hk : Computable k) (ha : Computable a) (hf : Computable₂ f) :
    Computable (fun i => branch P (k i) (f i) (a i)) := by
  have z := fst.comp (unpair.comp ha)
  have x := snd.comp (unpair.comp ha)
  have r := unpair.comp (Primrec.nat_sub.to_comp.comp z (const 1))
  have t := fst.comp r
  have d := snd.comp r
  have e := Primrec.eq.decide.to_comp (α := ℕ)
  have l := layer_c hk ha hf
  apply ((e.comp z (const 0)).cond (const false)
    ((e.comp t (const 4)).cond l ((e.comp t (const 5)).cond l
      ((e.comp t (const 6)).cond l (atomic_c P hp t d x))))).of_eq
  intro i
  simp [branch]

theorem branch_eq {k a b : ℕ} {f g : ℕ → Bool} (ha : a ≤ b)
    (h : ∀ i ≤ next k b, f i = g i) : branch P k f a = branch P k g a := by
  unfold branch
  simp only [layer_eq ha h]

noncomputable def run (k : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,a => branch P k (run k n) a

noncomputable def rows (k b : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => Batch.tab (b+1) (branch P k (get (rows k b n)))



theorem accurate {a b k n : ℕ} (h : limit k a n ≤ b) :
    get (rows P k b n) a = run P k n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have inc (i : ℕ) : i ≤ next k i := Nat.left_le_pair _ _
    have bound (j i : ℕ) : i ≤ limit k i j := by
      induction j with
      | zero => exact le_rfl
      | succ j hj => exact hj.trans (by unfold limit; rw [Function.iterate_succ_apply']; exact inc _)
    have ha := (bound _ _).trans h
    rw [BoundedEval.get,rows,Batch.tab_get _ (Nat.lt_succ_of_le ha),Option.getD_some,run]
    apply branch_eq P (le_refl a)
    intro i hi
    apply ih
    rw [limit,Function.iterate_succ_apply] at h
    have m : Monotone (next k) := fun _ _ g => pair_le g (pair_le (mono k g) g)
    exact ((m.iterate n) hi).trans h

include hp in
theorem rows_c {k b n : X → ℕ} (hk : Computable k) (hb : Computable b) (hn : Computable n) :
    Computable (fun x => rows P (k x) (b x) (n x)) := by
  let h (x : X) (p : ℕ × List Bool) := Batch.tab (b x+1) (branch P (k x) (get p.2))
  have hc : Computable₂ h := by
    apply Computable₂.mk
    apply Batch.tab_comp (Primrec.succ.to_comp.comp (hb.comp fst))
    apply Computable₂.mk
    exact branch_c P hp (hk.comp (fst.comp fst)) snd
      (get_c.comp (snd.comp (snd.comp (fst.comp fst))) snd)
  apply (Computable.nat_rec hn (const []) hc).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih => rw [rows]; simp only [ih,h]

include hp in
theorem run_c {k n a : X → ℕ} (hk : Computable k) (hn : Computable n) (ha : Computable a) :
    Computable (fun x => run P (k x) (n x) (a x)) := by
  apply (get_c.comp (rows_c P hp hk (limit_c hk ha hn) hn) ha).of_eq
  exact fun _ => accurate P le_rfl

def Enough (z k : ℕ) := ∀ d ≤ z, ∀ x, (∃ y, holds (single P) d (Nat.pair y x)) →
  ∃ y ≤ tower k x, holds (single P) d (Nat.pair y x)

theorem correct {z k : ℕ} (a : Enough P z k)
    (n : ℕ) (hn : n ≤ z+1) (j : ℕ) (hj : j < n) (x : ℕ) :
    run P k n (Nat.pair j x) = true ↔ holds (single P) j x := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    have h := ih (by omega)
    cases j with
    | zero => simp [run,branch,holds]
    | succ i =>
      have d := Nat.unpair_right_le i
      have l := Nat.unpair_left_le i.unpair.2
      have r := Nat.unpair_right_le i.unpair.2
      have hd : i.unpair.2 < n := by omega
      rw [run,holds]
      simp only [branch,layer,Nat.unpair_pair,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      split_ifs
      · rw [← h _ hd]; simp
      · simp [h i.unpair.2.unpair.1 (by omega),h i.unpair.2.unpair.2 (by omega)]
      · simp only [someBit,decide_eq_true_eq]
        constructor
        · intro e
          obtain ⟨y,_,f⟩ := e
          exact ⟨y,(h _ hd _).mp f⟩
        · intro e
          obtain ⟨y,sm,f⟩ := a _ (by omega) _ e
          exact ⟨y,sm,(h _ hd _).mpr f⟩
      · exact by simp

open Digits in
def height (b z : ℕ) := b+z+Digits.count (z+1)+2

theorem height_c (b : ℕ) : Computable (height b) := by
  have a := Primrec.nat_add.to_comp
  exact a.comp (a.comp (a.comp (const b) Computable.id)
    (Digits.count_c.comp Primrec.succ.to_comp)) (const 2)

theorem enough (b : ℕ) (p : 1 < b) (z : ℕ) : Enough (power b) z (height b z) := by
  intro d l x h
  obtain ⟨y,e,f⟩ := Digits.pump b p z d x l h
  refine ⟨y,e.trans ?_,f⟩
  let k := b+z+Digits.count (z+1)
  let t := tower k x
  have grow (i : ℕ) : x+i ≤ tower i x := by
    induction i with
    | zero => simp [tower]
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (inc _))
  have g : x+(b+z+Digits.count (z+1)) ≤ t := grow k
  have big : b ≤ 3^t := (show b ≤ t by omega).trans (Nat.lt_pow_self (by decide : 1 < 3)).le
  change _ ≤ tower (k+2) x
  rw [tower,tower]
  calc b^(x+z+Digits.count (z+1)) ≤ (3^t)^t :=
          (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : x+z+Digits.count (z+1) ≤ t)).trans
            (Nat.pow_le_pow_left big _)
    _ = 3^(t*t) := (pow_mul _ _ _).symm
    _ ≤ 3^(Towers.step t) := Nat.pow_le_pow_right (by decide)
          ((Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans (Nat.le_add_right _ _))
    _ ≤ _ := Nat.le_add_left _ _

theorem power_c (b : ℕ) (p : 1 < b) : Computable (fun x => decide (power b x)) := by
  have h : Computable₂ (fun x i => decide (x = b^i)) :=
    Primrec.eq.decide.to_comp.comp fst ((Separation.primrec_power b).to_comp.comp snd)
  apply (someBit_c Computable.id h).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [someBit,decide_eq_true_eq,id_eq]
  constructor
  · exact fun ⟨i,_,e⟩ => ⟨i,e⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(Nat.lt_pow_self p).le,rfl⟩

theorem compiler (b : ℕ) (p : 1 < b) (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O (holds (single (power b))) := by
  let f (z x : ℕ) := cond (run (power b) (height b z) (z+1) (Nat.pair z x)) 1 0
  have hf : Computable (fun z : ℕ × ℕ => f z.1 z.2) :=
    (run_c _ (power_c b p) ((height_c b).comp fst) (Primrec.succ.to_comp.comp fst)
      (Primrec₂.natPair.to_comp.comp fst snd)).cond (const 1) (const 0)
  obtain ⟨make,hc,he⟩ := Runs.specialize_program (f := fun z x => Part.some (f z x)) hf.partrec.to₂
  refine ⟨make,RecursiveIn.iff_nat.mp (Computable.encode.comp hc).computableIn,fun z => ⟨?_,?_⟩⟩
  · intro x; rw [he]; trivial
  · intro x
    rw [he,Part.mem_some_iff,← correct _ (enough b p z) (z+1) le_rfl z (by omega) x]
    unfold f
    cases run (power b) (height b z) (z+1) (Nat.pair z x) <;> decide

open Masked in
theorem at_most_one {I : Type} [Fintype I] (f : I → Rays.Ray) {M : ℕ → Prop} (m : Periodic M)
    (u : ∀ a b, survives f M a → survives f M b → a = b) (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O (holds (observed f M)) ∧ Nat.RecursiveIn O (truth (observed f M)) := by
  suffices h : Jump.Compiles O (holds (observed f M)) from ⟨h,OneJump.compiler_truth _ h⟩
  by_cases a : ∃ p, survives f M p
  · obtain ⟨p,h⟩ := a
    have big : 1 < p := by
      obtain ⟨i,e,_⟩ := h
      rw [← e]
      exact (f i).prime.one_lt
    exact (one_left f p m h (fun b v => u _ _ v h)).1.compiler (compiler p big O)
  · exact (none_left f (not_exists.mp a) m _).compiler (compiler 2 (by decide) O)

end Extensions.Unary
