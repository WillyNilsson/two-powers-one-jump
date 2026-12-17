import Mathlib.Computability.RecursiveIn

/-!
# Stabilization on the domain of a relative computation

The approximate value at a fixed stage is always given by an ordinary
total computable function. It must eventually agree at each defined
argument. No convergence is required on a divergent argument.
-/

namespace FixedQuery.Jump

open Computable

def WeakLimit (f : ℕ →. ℕ) : Prop :=
  ∃ a : ℕ → ℕ → ℕ, Computable₂ a ∧
    ∀ x y, y ∈ f x → ∃ N, ∀ s ≥ N, a x s = y

variable {f h : ℕ →. ℕ}

theorem WeakLimit.total {g : ℕ → ℕ} (hg : Computable g) :
    WeakLimit fun x => Part.some (g x) :=
  ⟨fun x _ => g x, hg.comp fst, fun _ _ hy => ⟨0, fun _ _ =>
    Part.mem_unique (Part.mem_some _) hy⟩⟩

theorem WeakLimit.pair (hf : WeakLimit f) (hh : WeakLimit h) :
    WeakLimit (fun x => Nat.pair <$> f x <*> h x) := by
  obtain ⟨a, ha, fa⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hh
  refine ⟨fun x s => Nat.pair (a x s) (b x s), Primrec₂.natPair.to_comp.comp ha hb, ?_⟩
  intro x y hy
  have both : ∃ u ∈ f x, ∃ v ∈ h x, Nat.pair u v = y := by simpa [Seq.seq] using hy
  obtain ⟨u, hu, v, hv, rfl⟩ := both
  obtain ⟨m, hm⟩ := fa x u hu
  obtain ⟨n, hn⟩ := hb' x v hv
  refine ⟨max m n, fun s hs => ?_⟩
  dsimp only
  rw [hm s ((le_max_left _ _).trans hs), hn s ((le_max_right _ _).trans hs)]

theorem WeakLimit.comp (hf : WeakLimit f) (hh : WeakLimit h) :
    WeakLimit (fun x => h x >>= f) := by
  obtain ⟨a, ha, fa⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hh
  refine ⟨fun x s => a (b x s) s, ha.comp hb snd, ?_⟩
  intro x y hy
  obtain ⟨u, hu, hv⟩ := Part.mem_bind_iff.mp hy
  obtain ⟨m, hm⟩ := hb' x u hu
  obtain ⟨n, hn⟩ := fa u y hv
  refine ⟨max m n, fun s hs => ?_⟩
  dsimp only
  rw [hm s ((le_max_left _ _).trans hs), hn s ((le_max_right _ _).trans hs)]

/-- Use one stage for the entire recursion, including each step on the
current approximate result. -/
private def iter (a b : ℕ → ℕ → ℕ) (x s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (a x s)
    (fun i z => b (Nat.pair x (Nat.pair i z)) s) n

private def partialIter (f h : ℕ →. ℕ) (x n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (f x)
    (fun i prev => prev.bind fun z => h (Nat.pair x (Nat.pair i z))) n

private theorem iter_computable {a b : ℕ → ℕ → ℕ} (ha : Computable₂ a) (hb : Computable₂ b) :
    Computable₂ fun p s => iter a b (Nat.unpair p).1 s (Nat.unpair p).2 := by
  let step (q : ℕ × ℕ) (u : ℕ × ℕ) :=
    b (Nat.pair (Nat.unpair q.1).1 (Nat.pair u.1 u.2)) q.2
  have x : Computable fun t : ℕ × ℕ => (Nat.unpair t.1).1 := fst.comp (unpair.comp fst)
  have hc : Computable₂ step :=
    hb.comp (Primrec₂.natPair.to_comp.comp (x.comp fst)
      (Primrec₂.natPair.to_comp.comp (fst.comp snd) (snd.comp snd))) (snd.comp fst)
  apply Computable₂.mk
  exact (Computable.nat_rec (snd.comp (unpair.comp fst)) (ha.comp x snd) hc).of_eq fun _ => rfl

/-- Only the calls along the true finite recursion are needed. Once the
previous result has settled, the next call has a fixed input. -/
private theorem iter_stable {a b : ℕ → ℕ → ℕ}
    (fa : ∀ x y, y ∈ f x → ∃ N, ∀ s ≥ N, a x s = y)
    (hb : ∀ x y, y ∈ h x → ∃ N, ∀ s ≥ N, b x s = y)
    (x n y : ℕ) (hy : y ∈ partialIter f h x n) :
    ∃ N, ∀ s ≥ N, iter a b x s n = y := by
  induction n generalizing y with
  | zero => exact fa _ _ hy
  | succ n ih =>
    change y ∈ (partialIter f h x n).bind (fun z => h (Nat.pair x (Nat.pair n z))) at hy
    obtain ⟨z, hz, he⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨i, hi⟩ := ih z hz
    obtain ⟨j, hj⟩ := hb _ y he
    refine ⟨max i j, fun s hs => ?_⟩
    change b (Nat.pair x (Nat.pair n (iter a b x s n))) s = y
    rw [hi s ((le_max_left _ _).trans hs), hj s ((le_max_right _ _).trans hs)]

theorem WeakLimit.prec (hf : WeakLimit f) (hh : WeakLimit h) :
    WeakLimit (fun p =>
      let (x, n) := Nat.unpair p
      Nat.rec (motive := fun _ => Part ℕ) (f x)
        (fun i prev => prev.bind fun z => h (Nat.pair x (Nat.pair i z))) n) := by
  obtain ⟨a, ha, fa⟩ := hf
  obtain ⟨b, hb, hb'⟩ := hh
  refine ⟨_, iter_computable ha hb, ?_⟩
  intro p y hy
  obtain ⟨x, n, eq⟩ : ∃ x n, Nat.unpair p = (x, n) := ⟨_, _, rfl⟩
  dsimp only at hy ⊢
  rw [eq] at hy ⊢
  exact iter_stable fa hb' x n y hy


/-- Advance a search cursor one step unless it is already at a zero.
All queries in this search use the same approximation stage. -/
private def walk (a : ℕ → ℕ → ℕ) (x s n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ m =>
    if a (Nat.pair x m) s = 0 then m else m + 1) n

private theorem walk_succ (a : ℕ → ℕ → ℕ) (x s n : ℕ) :
    walk a x s (n + 1) =
      let m := walk a x s n
      if a (Nat.pair x m) s = 0 then m else m + 1 := rfl

private theorem walk_computable {a : ℕ → ℕ → ℕ} (ha : Computable₂ a) :
    Computable₂ fun x s => walk a x s s := by
  let step (q : ℕ × ℕ) (u : ℕ × ℕ) :=
    if a (Nat.pair q.1 u.2) q.2 = 0 then u.2 else u.2 + 1
  have hc : Computable₂ step := by
    apply Computable₂.mk
    have test : Computable fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (a (Nat.pair t.1.1 t.2.2) t.1.2 = 0) :=
      Primrec.eq.decide.to_comp.comp
        (ha.comp (Primrec₂.natPair.to_comp.comp (fst.comp fst) (snd.comp snd)) (snd.comp fst))
        (const 0)
    exact (test.cond (snd.comp snd) (succ.comp (snd.comp snd))).of_eq fun _ =>
      by simp [step, Bool.cond_decide]
  apply Computable₂.mk
  exact (Computable.nat_rec snd (const 0) hc).of_eq fun _ => rfl

private theorem walk_correct {a : ℕ → ℕ → ℕ} {x s y : ℕ}
    (prior : ∀ i < y, a (Nat.pair x i) s ≠ 0) (hit : a (Nat.pair x y) s = 0)
    (bound : y ≤ s) : walk a x s s = y := by
  have before (n : ℕ) (hn : n ≤ y) : walk a x s n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [walk_succ, ih (Nat.le_of_succ_le hn)]
      exact if_neg (prior n hn)
  have after (n : ℕ) (hn : y ≤ n) : walk a x s n = y := by
    induction n, hn using Nat.le_induction with
    | base => exact before y le_rfl
    | succ n _ ih =>
      rw [walk_succ, ih]
      exact if_pos hit
  exact after s bound

private theorem finite_stable (P : ℕ → ℕ → Prop) (n : ℕ)
    (h : ∀ i < n, ∃ N, ∀ s ≥ N, P i s) : ∃ N, ∀ s ≥ N, ∀ i < n, P i s := by
  induction n with
  | zero => exact ⟨0, fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨v, hv⟩ := h n (Nat.lt_succ_self n)
    refine ⟨max u v, fun s hs i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hu s ((le_max_left _ _).trans hs) i hlt
    · exact hv s ((le_max_right _ _).trans hs)

/-- A defined minimization result supplies defined nonzero outputs at
every earlier index. This finite prefix stabilizes jointly. -/
theorem WeakLimit.rfind (hf : WeakLimit f) :
    WeakLimit fun x => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair x n) := by
  obtain ⟨a, ha, fa⟩ := hf
  refine ⟨_, walk_computable ha, ?_⟩
  intro x y hy
  obtain ⟨m, hm, he⟩ := (Part.mem_map_iff _).mp (Nat.rfind_spec hy)
  have hz : m = 0 := of_decide_eq_true he
  subst m
  obtain ⟨v, hv⟩ := fa _ _ hm
  have before (i : ℕ) (hi : i < y) : ∃ N, ∀ s ≥ N, a (Nat.pair x i) s ≠ 0 := by
    obtain ⟨k, hk, hne⟩ := (Part.mem_map_iff _).mp (Nat.rfind_min hy hi)
    have nz : k ≠ 0 := of_decide_eq_false hne
    obtain ⟨u, hu⟩ := fa _ _ hk
    exact ⟨u, fun s hs => (hu s hs).trans_ne nz⟩
  obtain ⟨u, hu⟩ := finite_stable (fun i s => a (Nat.pair x i) s ≠ 0) y before
  refine ⟨max y (max u v), fun s hs => ?_⟩
  exact walk_correct (hu s (by omega)) (hv s (by omega)) (by omega)

/-- A computation relative to oracles admitting ordinary computable
approximations on their domains admits such an approximation itself. -/
theorem relative_limit {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f)
    (hO : ∀ g ∈ O, WeakLimit g) : WeakLimit f := by
  induction hf with
  | zero => exact WeakLimit.total (const 0)
  | succ => exact WeakLimit.total Computable.succ
  | left => exact WeakLimit.total (fst.comp unpair)
  | right => exact WeakLimit.total (snd.comp unpair)
  | oracle g hg => exact hO g hg
  | pair _ _ ih₁ ih₂ => exact ih₁.pair ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | prec _ _ ih₁ ih₂ => exact ih₁.prec ih₂
  | rfind _ ih => exact ih.rfind

end FixedQuery.Jump
