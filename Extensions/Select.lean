import Extensions.BoundedEval

/-! Reject a height exactly when a finite computation exhibits a missed
witness on an earlier row. This is a halting question. No effective map
from quantifier rank to maximal sets of colours is assumed. -/
namespace Extensions.BoundedEval
open FixedQuery Jump Pooling Substitution Towers Computable
open scoped Classical

def Enough (z k : ℕ) := ∀ d ≤ z, ∀ x, (∃ y, holds pool d (Nat.pair y x)) →
  ∃ y ≤ tower k x, holds pool d (Nat.pair y x)

theorem sufficient (a : TailGame.Supply) (z : ℕ) : ∃ k, Enough z k := by
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (TailGame.witness a)
  obtain ⟨k,g⟩ := (Set.finite_range (fun i : Fin (z+1) => f i)).bddAbove
  refine ⟨k,fun d l x e => ?_⟩
  obtain ⟨y,r,w⟩ := h d x e
  have le : f d ≤ k := g (Set.mem_range_self (⟨d,Nat.lt_succ_of_le l⟩ : Fin (z+1)))
  exact ⟨y,r.trans (heights x le),w⟩

noncomputable def trials (k n d x : ℕ) :=
  someBit (tower k x) fun y => run k n (Nat.pair d (Nat.pair y x))

def Good (z k : ℕ) := ∀ n ≤ z, ∀ d < n, ∀ x y,
  run k n (Nat.pair d (Nat.pair y x)) = true → trials k n d x = true

theorem correct {z k : ℕ} (a : Enough z k ∨ Good z k)
    (n : ℕ) (hn : n ≤ z+1) (j : ℕ) (hj : j < n) (x : ℕ) :
    run k n (Nat.pair j x) = true ↔ holds pool j x := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    have h := ih (by omega)
    cases j with
    | zero => simp [run,layer,holds]
    | succ i =>
      have d := Nat.unpair_right_le i
      have l := Nat.unpair_left_le i.unpair.2
      have r := Nat.unpair_right_le i.unpair.2
      have hd : i.unpair.2 < n := by omega
      rw [run,holds]
      simp only [layer,Nat.unpair_pair,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      split_ifs
      · rw [← h _ hd]; simp
      · simp [h i.unpair.2.unpair.1 (by omega),h i.unpair.2.unpair.2 (by omega)]
      · change trials k n i.unpair.2 x = true ↔ _
        constructor
        · intro e
          rw [trials,someBit,decide_eq_true_eq] at e
          obtain ⟨y,_,f⟩ := e
          exact ⟨y,(h _ hd _).mp f⟩
        · intro e
          rcases a with b|b
          · obtain ⟨y,sm,f⟩ := b _ (by omega) _ e
            rw [trials,someBit,decide_eq_true_eq]
            exact ⟨y,sm,(h _ hd _).mpr f⟩
          · obtain ⟨y,f⟩ := e
            exact b n (by omega) _ hd x y ((h _ hd _).mpr f)
      · simp

theorem exists_good (a : TailGame.Supply) (z : ℕ) : ∃ k, Good z k := by
  obtain ⟨k,h⟩ := sufficient a z
  refine ⟨k,fun n l d b x y e => ?_⟩
  have c := correct (Or.inl h) n (by omega) d b
  obtain ⟨w,p,g⟩ := h d (by omega) x ⟨y,(c _).mp e⟩
  rw [trials,someBit,decide_eq_true_eq]
  exact ⟨w,p,(c _).mpr g⟩

noncomputable def miss (p : ℕ × ℕ) (i : ℕ) : Bool :=
  let n := i.unpair.1
  let d := i.unpair.2.unpair.1
  let x := i.unpair.2.unpair.2.unpair.1
  let y := i.unpair.2.unpair.2.unpair.2
  decide (n ≤ p.1) && decide (d+1 ≤ n) &&
    run p.2 n (Nat.pair d (Nat.pair y x)) && !(trials p.2 n d x)

theorem miss_c : Computable₂ miss := by
  have k : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) := snd.comp fst
  have u : Computable (fun p : (ℕ × ℕ) × ℕ => p.2.unpair) := unpair.comp snd
  have n := fst.comp u
  have v := unpair.comp (snd.comp u)
  have d := fst.comp v
  have w := unpair.comp (snd.comp v)
  have x := fst.comp w
  have y := snd.comp w
  have P := Primrec₂.natPair.to_comp
  have le := Primrec.nat_le.decide.to_comp
  have andC := Primrec.and.to_comp
  apply Computable₂.mk
  apply andC.comp (andC.comp (andC.comp (le.comp n (fst.comp fst))
    (le.comp (Primrec.succ.to_comp.comp d) n)) (run_c k n (P.comp d (P.comp y x))))
  apply Primrec.not.to_comp.comp
  apply someBit_c (tower_c.comp k x)
  apply Computable₂.mk
  exact run_c (k.comp fst) (n.comp fst) (P.comp (d.comp fst) (P.comp snd (x.comp fst)))

theorem no_miss (z k : ℕ) : ¬ (∃ i, miss (z,k) i = true) ↔ Good z k := by
  constructor
  · intro h n hn d hd x y f
    by_contra no
    apply h
    exact ⟨Nat.pair n (Nat.pair d (Nat.pair x y)),by simp [miss,hn,Nat.succ_le_of_lt hd,f,no]⟩
  · rintro a ⟨i,f⟩
    simp only [miss,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at f
    exact Bool.false_ne_true (f.2.symm.trans (a _ f.1.1.1 _ f.1.1.2 _ _ f.1.2))

variable {O : Set (ℕ →. ℕ)}

private theorem liftC {f : ℕ → ℕ} (h : Computable f) :
    Nat.RecursiveIn O (fun i => Part.some (f i)) := RecursiveIn.iff_nat.mp h.computableIn

theorem select (a : TailGame.Supply) (ho : Nat.RecursiveIn O haltOracle) :
    ∃ k : ℕ → ℕ, Nat.RecursiveIn O (fun z => Part.some (k z)) ∧ ∀ z, Good z (k z) := by
  obtain ⟨ask,ha,e⟩ := Batch.questions miss_c
  let k := fun z => Nat.find (exists_good a z)
  have spec (z : ℕ) : Good z (k z) := Nat.find_spec (exists_good a z)
  have eq (z i : ℕ) : ¬halts (ask (z,i)) ↔ Good z i := (not_congr (e _)).trans (no_miss _ _)
  have check : Nat.RecursiveIn O (fun i => Part.some (if Good i.unpair.1 i.unpair.2 then 0 else 1)) := by
    apply ((liftC (Primrec.nat_sub.to_comp.comp (const 1) Computable.id)).comp
      (ho.comp (liftC (ha.comp unpair)))).of_eq
    intro i
    by_cases h : halts (ask i.unpair)
    · have no := mt (eq i.unpair.1 i.unpair.2).mpr (not_not.mpr h)
      simp [haltOracle,h,no]
    · have g := (eq i.unpair.1 i.unpair.2).mp h
      simp [haltOracle,h,g]
  refine ⟨k,?_,spec⟩
  apply check.rfind.of_eq_tot
  intro z
  apply Nat.mem_rfind.mpr
  constructor
  · simp [spec]
  · intro i hi
    have no : ¬ Good z i := Nat.find_min (exists_good a z) hi
    simp [no]

theorem compiler (a : TailGame.Supply) (ho : Nat.RecursiveIn O haltOracle) :
    Compiles O (holds pool) := by
  obtain ⟨k,hk,h⟩ := select a ho
  let f (z x : ℕ) := cond (run z.unpair.2 (z.unpair.1+1) (Nat.pair z.unpair.1 x)) 1 0
  have hf : Computable₂ f := by
    apply Computable₂.mk
    have z : Computable (fun p : ℕ × ℕ => p.1.unpair) := unpair.comp fst
    exact (run_c (snd.comp z) (Primrec.succ.to_comp.comp (fst.comp z))
      (Primrec₂.natPair.to_comp.comp (fst.comp z) snd)).cond (const 1) (const 0)
  obtain ⟨make,hc,he⟩ := Runs.specialize_program (f := fun z x => Part.some (f z x))
    (show Computable (fun p : ℕ × ℕ => f p.1 p.2) from hf).partrec.to₂
  refine ⟨fun z => make (Nat.pair z (k z)),?_,fun z => ⟨?_,?_⟩⟩
  · apply ((liftC (Computable.encode.comp hc)).comp ((liftC Computable.id).pair hk)).of_eq
    intro z; simp [Seq.seq]
  · intro x; rw [he]; trivial
  · intro x
    rw [he,Part.mem_some_iff,← correct (Or.inr (h z)) (z+1) le_rfl z (by omega) x]
    simp only [f,Nat.unpair_pair]
    cases run (k z) (z+1) (Nat.pair z x) <;> decide

end Extensions.BoundedEval
