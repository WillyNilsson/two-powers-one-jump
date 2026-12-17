import Extensions.Witness
import Extensions.Batch

/-! A uniformly total evaluator with a guessed tower height. A finite
table of subcomputations suffices even for an incorrect guess. -/
namespace Extensions.BoundedEval
open FixedQuery Tarski Pooling Substitution Towers Computable
open scoped Classical

variable {X : Type} [Primcodable X]

theorem tower_c : Computable₂ tower := by
  have hs : Computable Towers.step :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Primrec.succ.to_comp Primrec.succ.to_comp)
      (Separation.primrec_power 3).to_comp
  apply Computable₂.mk
  apply (Computable.nat_rec fst snd (h := fun _ p => Towers.step p.2)
    (hs.comp (snd.comp snd))).of_eq
  rintro ⟨k,x⟩
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Towers.step ih

noncomputable def someBit (n : ℕ) (f : ℕ → Bool) : Bool := decide (∃ i ≤ n, f i = true)

theorem someBit_c {n : X → ℕ} {f : X → ℕ → Bool} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => someBit (n x) (f x)) := by
  let h (x : X) (p : ℕ × Bool) := p.2 || f x (p.1+1)
  have hc : Computable₂ h := Primrec.or.to_comp.comp (snd.comp snd)
    (hf.comp fst (Primrec.succ.to_comp.comp (fst.comp snd)))
  apply (Computable.nat_rec hn (hf.comp Computable.id (const 0)) hc).of_eq
  intro x
  induction n x with
  | zero => simp [someBit]
  | succ k ih =>
    simp only [ih,h]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,someBit,decide_eq_true_eq]
    constructor
    · rintro (⟨j,l,e⟩|e)
      · exact ⟨j,Nat.le_succ_of_le l,e⟩
      · exact ⟨_,le_rfl,e⟩
    · rintro ⟨j,l,e⟩
      rcases Nat.eq_or_lt_of_le l with rfl|a
      · exact Or.inr e
      · exact Or.inl ⟨j,by omega,e⟩

theorem member_c : Computable (fun x => decide (pool 3 x)) := by
  have c : Computable₂ (fun x i => decide (x = Pooling.sequence i)) :=
    Primrec.eq.decide.to_comp.comp fst (TailGame.sequence_pr.to_comp.comp snd)
  apply (someBit_c (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp
    (const 2) Computable.id) (const 1)) c).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [someBit,decide_eq_true_eq,id_eq]
  unfold pool single
  constructor
  · exact fun ⟨i,_,h⟩ => ⟨i,h⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_,by simp⟩
    have := Nat.lt_two_pow_self (n := i/2)
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (i/2)
    unfold Pooling.sequence weave
    split <;> dsimp <;> omega

theorem atomic_c {t d x : X → ℕ} (ht : Computable t) (hd : Computable d) (hx : Computable x) :
    Computable (fun a => decide (atomic pool (t a) (d a) (x a))) := by
  have hv := lookup_comp.comp hx (fst.comp (unpair.comp hd))
  have hr := snd.comp (unpair.comp hd)
  have hw := lookup_comp.comp hx (fst.comp (unpair.comp hr))
  have hc := lookup_comp.comp hx (snd.comp (unpair.comp hr))
  have e := Primrec.eq.decide.to_comp (α := ℕ)
  apply ((e.comp ht (const 0)).cond (e.comp (Primrec.nat_add.to_comp.comp hv hw) hc)
    ((e.comp ht (const 1)).cond (Primrec.nat_le.decide.to_comp.comp hv hw)
      ((e.comp ht (const 2)).cond (e.comp hv hr) (member_c.comp hv)))).of_eq
  intro i
  simp only [Bool.cond_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [atomic]
  split_ifs <;> simp; rfl

noncomputable def layer (k : ℕ) (f : ℕ → Bool) (a : ℕ) : Bool :=
  let z := a.unpair.1
  let x := a.unpair.2
  let t := (z-1).unpair.1
  let d := (z-1).unpair.2
  if z = 0 then false
  else if t = 4 then !(f (Nat.pair d x))
  else if t = 5 then f (Nat.pair d.unpair.1 x) && f (Nat.pair d.unpair.2 x)
  else if t = 6 then someBit (tower k x) (fun y => f (Nat.pair d (Nat.pair y x)))
  else decide (atomic pool t d x)

theorem layer_c {k a : X → ℕ} {f : X → ℕ → Bool}
    (hk : Computable k) (ha : Computable a) (hf : Computable₂ f) :
    Computable (fun i => layer (k i) (f i) (a i)) := by
  have z := fst.comp (unpair.comp ha)
  have x := snd.comp (unpair.comp ha)
  have r := unpair.comp (Primrec.nat_sub.to_comp.comp z (const 1))
  have t := fst.comp r
  have d := snd.comp r
  have P := Primrec₂.natPair.to_comp
  have e := Primrec.eq.decide.to_comp (α := ℕ)
  have g : Computable₂ (fun i y => f i (Nat.pair (a i |>.unpair.1 - 1).unpair.2
      (Nat.pair y (a i).unpair.2))) :=
    hf.comp fst (P.comp (d.comp fst) (P.comp snd (x.comp fst)))
  apply ((e.comp z (const 0)).cond (const false)
    ((e.comp t (const 4)).cond (Primrec.not.to_comp.comp (hf.comp Computable.id (P.comp d x)))
      ((e.comp t (const 5)).cond (Primrec.and.to_comp.comp
        (hf.comp Computable.id (P.comp (fst.comp (unpair.comp d)) x))
        (hf.comp Computable.id (P.comp (snd.comp (unpair.comp d)) x)))
        ((e.comp t (const 6)).cond (someBit_c (tower_c.comp hk x) g) (atomic_c t d x))))).of_eq
  intro i
  simp only [layer,Bool.cond_decide,id_eq]

noncomputable def run (k : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,a => layer k (run k n) a

def next (k a : ℕ) := Nat.pair a (Nat.pair (tower k a) a)

theorem pair_le {a b c d : ℕ} (h : a ≤ c) (l : b ≤ d) : Nat.pair a b ≤ Nat.pair c d :=
  ((StrictMono.monotone (show StrictMono (fun i => Nat.pair i b) from
    fun _ _ g => Nat.pair_lt_pair_left b g)) h).trans
    ((StrictMono.monotone (show StrictMono (Nat.pair c) from
      fun _ _ g => Nat.pair_lt_pair_right c g)) l)

theorem layer_eq {k a b : ℕ} {f g : ℕ → Bool} (ha : a ≤ b)
    (h : ∀ i ≤ next k b, f i = g i) : layer k f a = layer k g a := by
  have x := (Nat.unpair_right_le a).trans ha
  have d := (Nat.unpair_right_le (a.unpair.1-1)).trans
    ((Nat.sub_le _ _).trans ((Nat.unpair_left_le a).trans ha))
  have p := (Nat.right_le_pair (tower k b) b)
  simp only [layer]
  split_ifs
  · rfl
  · rw [h _ (pair_le d (x.trans p))]
  · rw [h _ (pair_le ((Nat.unpair_left_le _).trans d) (x.trans p)),
      h _ (pair_le ((Nat.unpair_right_le _).trans d) (x.trans p))]
  · simp only [someBit,decide_eq_decide]
    exact exists_congr fun y => and_congr_right fun hy => by
      rw [h _ (pair_le d (pair_le (hy.trans (mono k x)) x))]
  · rfl

def get (l : List Bool) (a : ℕ) := l[a]?.getD false

noncomputable def rows (k b : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => Batch.tab (b+1) (layer k (get (rows k b n)))

def limit (k a n : ℕ) := (next k)^[n] a

theorem accurate {a b k n : ℕ} (h : limit k a n ≤ b) :
    get (rows k b n) a = run k n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have inc (i : ℕ) : i ≤ next k i := Nat.left_le_pair _ _
    have bound (j i : ℕ) : i ≤ limit k i j := by
      induction j with
      | zero => exact le_rfl
      | succ j hj => exact hj.trans (by unfold limit; rw [Function.iterate_succ_apply']; exact inc _)
    have ha := (bound _ _).trans h
    rw [get,rows,Batch.tab_get _ (Nat.lt_succ_of_le ha),Option.getD_some,run]
    apply layer_eq (le_refl a)
    intro i hi
    apply ih
    rw [limit,Function.iterate_succ_apply] at h
    have m : Monotone (next k) := fun _ _ g => pair_le g (pair_le (mono k g) g)
    exact ((m.iterate n) hi).trans h

theorem limit_c {k a n : X → ℕ} (hk : Computable k) (ha : Computable a) (hn : Computable n) :
    Computable (fun x => limit (k x) (a x) (n x)) := by
  let h (x : X) (p : ℕ × ℕ) := next (k x) p.2
  have P := Primrec₂.natPair.to_comp
  have hc : Computable₂ h := P.comp (snd.comp snd) (P.comp
    (tower_c.comp (hk.comp fst) (snd.comp snd)) (snd.comp snd))
  apply (Computable.nat_rec hn ha hc).of_eq
  intro x
  unfold limit
  induction n x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact congrArg (next _) ih

theorem get_c : Computable₂ get :=
  (list_getElem?.comp fst snd).option_getD (const false)

theorem rows_c {k b n : X → ℕ} (hk : Computable k) (hb : Computable b) (hn : Computable n) :
    Computable (fun x => rows (k x) (b x) (n x)) := by
  let h (x : X) (p : ℕ × List Bool) := Batch.tab (b x+1) (layer (k x) (get p.2))
  have hc : Computable₂ h := by
    apply Computable₂.mk
    apply Batch.tab_comp (Primrec.succ.to_comp.comp (hb.comp fst))
    apply Computable₂.mk
    exact layer_c (hk.comp (fst.comp fst)) snd
      (get_c.comp (snd.comp (snd.comp (fst.comp fst))) snd)
  apply (Computable.nat_rec hn (const []) hc).of_eq
  intro x
  induction n x with
  | zero => rfl
  | succ i ih => rw [rows]; simp only [ih,h]

theorem run_c {k n a : X → ℕ} (hk : Computable k) (hn : Computable n) (ha : Computable a) :
    Computable (fun x => run (k x) (n x) (a x)) := by
  apply (get_c.comp (rows_c hk (limit_c hk ha hn) hn) ha).of_eq
  exact fun _ => accurate le_rfl

end Extensions.BoundedEval
