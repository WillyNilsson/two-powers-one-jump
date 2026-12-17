import FixedQuery.JumpLimit
import FixedQuery.JumpHalting
import FixedQuery.JumpNormal

/-!
# Domains relative to halting are Σ₂

A weak limit on the domain alone cannot certify divergence. First bound
every minimization by a common fuel parameter. With total oracles this
gives a total relative function at each fuel, returning zero when there is
no certified result yet and the true result plus one otherwise. Now take
the ordinary computable limit separately at each fixed fuel.
-/

namespace FixedQuery.Jump
open Computable

variable {O : Set (ℕ →. ℕ)} {f g : ℕ →. ℕ}

private def Rel (O : Set (ℕ →. ℕ)) (a : ℕ → ℕ) :=
  Nat.RecursiveIn O (fun x => Part.some (a x))

namespace Rel

variable {a b c : ℕ → ℕ}

private theorem lift (ha : Computable a) : Rel O a := (Partrec.nat_iff.mp ha.partrec).recursiveIn

private theorem fixed (k : ℕ) : Rel O (fun _ => k) := lift (const k)

private theorem arg : Rel O (fun x => x) := lift Computable.id

private theorem comp (ha : Rel O a) (hb : Rel O b) : Rel O (fun x => a (b x)) :=
  (Nat.RecursiveIn.comp ha hb).of_eq fun _ => by simp

private theorem pair (ha : Rel O a) (hb : Rel O b) :
    Rel O (fun x => Nat.pair (a x) (b x)) :=
  (Nat.RecursiveIn.pair ha hb).of_eq fun _ => by simp [Seq.seq]

private theorem left (ha : Rel O a) : Rel O (fun x => (a x).unpair.1) :=
  (lift (fst.comp unpair)).comp ha

private theorem right (ha : Rel O a) : Rel O (fun x => (a x).unpair.2) :=
  (lift (snd.comp unpair)).comp ha

private theorem up (ha : Rel O a) : Rel O (fun x => a x + 1) :=
  (lift Computable.succ).comp ha

private theorem down (ha : Rel O a) : Rel O (fun x => a x - 1) :=
  (lift (Primrec.nat_sub.to_comp.comp Computable.id (const 1))).comp ha

private theorem branch (ha : Rel O a) (hb : Rel O b) (hc : Rel O c) :
    Rel O (fun x => if a x = 0 then b x else c x) := by
  let test := fun x : ℕ => if x.unpair.1 = 0 then x.unpair.2.unpair.1 else x.unpair.2.unpair.2
  have ht : Computable test := by
    have d := Primrec.eq.decide.to_comp.comp (fst.comp unpair) (const 0)
    exact (d.cond (fst.comp (unpair.comp (snd.comp unpair)))
      (snd.comp (unpair.comp (snd.comp unpair)))).of_eq fun x => by
        simp [test, Bool.cond_decide]
  have h := (lift ht).comp (ha.pair (hb.pair hc))
  simpa only [test, Nat.unpair_pair] using h

private theorem call {A : ℕ → ℕ → ℕ}
    (h : Rel O (fun p => A p.unpair.1 p.unpair.2)) (ha : Rel O a) (hb : Rel O b) :
    Rel O (fun x => A (a x) (b x)) := by
  simpa only [Nat.unpair_pair] using h.comp (ha.pair hb)

private theorem loop {step : ℕ → ℕ → ℕ → ℕ} (ha : Rel O a) (hb : Rel O b)
    (hs : Rel O (fun p => step p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2)) :
    Rel O (fun x => Nat.rec (motive := fun _ => ℕ) (b x) (step x) (a x)) := by
  have h := Nat.RecursiveIn.prec hb hs
  apply (h.comp (arg.pair ha)).of_eq
  intro x
  simp [Nat.unpair_pair]
  generalize a x = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [ih]

end Rel

/-- All searches have the same finite budget, including nested searches.
Every positive answer is sound even before the budget becomes adequate. -/
def Fuel (O : Set (ℕ →. ℕ)) (f : ℕ →. ℕ) : Prop :=
  ∃ A : ℕ → ℕ → ℕ, Nat.RecursiveIn O (fun p => Part.some (A p.unpair.1 p.unpair.2)) ∧
    (∀ x n y, A x n = y + 1 → y ∈ f x) ∧
    ∀ x y, y ∈ f x → ∃ N, ∀ n ≥ N, A x n = y + 1

private theorem Fuel.total {a : ℕ → ℕ} (ha : Rel O a) :
    Fuel O (fun x => Part.some (a x)) := by
  refine ⟨fun x _ => a x + 1, (ha.comp Rel.arg.left).up, ?_, ?_⟩
  · intro x n y hy
    exact Part.mem_some_iff.mpr (Nat.succ.inj hy).symm
  · intro x y hy
    exact ⟨0,fun _ _ => congrArg Nat.succ (Part.mem_some_iff.mp hy).symm⟩

private theorem Fuel.pair (hf : Fuel O f) (hg : Fuel O g) :
    Fuel O (fun x => Nat.pair <$> f x <*> g x) := by
  obtain ⟨A,hA,h,fA⟩ := hf
  obtain ⟨B,hB,k,fB⟩ := hg
  change Rel O _ at hA hB
  let C := fun x n => if A x n = 0 then 0 else if B x n = 0 then 0 else
    Nat.pair (A x n - 1) (B x n - 1) + 1
  refine ⟨C, hA.branch (.fixed 0) (hB.branch (.fixed 0) (hA.down.pair hB.down).up), ?_, ?_⟩
  · intro x n y hy
    unfold C at hy
    split at hy
    · omega
    split at hy
    · omega
    have a := h x n (A x n - 1) (by omega)
    have b := k x n (B x n - 1) (by omega)
    dsimp only
    rw [Part.eq_some_iff.mpr a, Part.eq_some_iff.mpr b]
    simp [Seq.seq, (Nat.succ.inj hy)]
  · intro x y hy
    have both : ∃ u ∈ f x, ∃ v ∈ g x, Nat.pair u v = y := by simpa [Seq.seq] using hy
    obtain ⟨u,hu,v,hv,rfl⟩ := both
    obtain ⟨a,ha⟩ := fA x u hu
    obtain ⟨b,hb⟩ := fB x v hv
    exact ⟨max a b, fun n hn => by simp [C, ha n (by omega), hb n (by omega)]⟩

private theorem Fuel.comp (hf : Fuel O f) (hg : Fuel O g) :
    Fuel O (fun x => g x >>= f) := by
  obtain ⟨A,hA,h,fA⟩ := hf
  obtain ⟨B,hB,k,fB⟩ := hg
  change Rel O _ at hA hB
  let C := fun x n => if B x n = 0 then 0 else A (B x n - 1) n
  refine ⟨C, hB.branch (.fixed 0) (Rel.call (A := A) hA hB.down Rel.arg.right), ?_, ?_⟩
  · intro x n y hy
    unfold C at hy
    split at hy
    · omega
    exact Part.mem_bind_iff.mpr ⟨_, k x n (B x n - 1) (by omega), h _ n y hy⟩
  · intro x y hy
    obtain ⟨u,hu,hv⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨a,ha⟩ := fB x u hu
    obtain ⟨b,hb⟩ := fA u y hv
    exact ⟨max a b, fun n hn => by simp [C, ha n (by omega), hb n (by omega)]⟩

private def foldPart (f g : ℕ →. ℕ) (x k : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (f x)
    (fun j v => v.bind fun y => g (Nat.pair x (Nat.pair j y))) k

private def foldBound (A B : ℕ → ℕ → ℕ) (x n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (A x n)
    (fun j v => if v = 0 then 0 else B (Nat.pair x (Nat.pair j (v - 1))) n) k

private theorem fold_closed {A B : ℕ → ℕ → ℕ}
    (hA : Rel O (fun p => A p.unpair.1 p.unpair.2))
    (hB : Rel O (fun p => B p.unpair.1 p.unpair.2)) :
    Rel O (fun p => foldBound A B p.unpair.1.unpair.1 p.unpair.2 p.unpair.1.unpair.2) := by
  let step := fun (p j v : ℕ) => if v = 0 then 0 else
    B (Nat.pair p.unpair.1.unpair.1 (Nat.pair j (v - 1))) p.unpair.2
  have v : Rel O (fun p => p.unpair.2.unpair.2) := Rel.arg.right.right
  exact Rel.loop (step := step) Rel.arg.left.right
    (Rel.call (A := A) hA Rel.arg.left.left Rel.arg.right)
    (v.branch (.fixed 0) (Rel.call (A := B) hB
      (Rel.arg.left.left.left.pair (Rel.arg.right.left.pair v.down)) Rel.arg.left.right))

private theorem fold_sound {A B : ℕ → ℕ → ℕ}
    (h : ∀ x n y, A x n = y + 1 → y ∈ f x)
    (k : ∀ x n y, B x n = y + 1 → y ∈ g x)
    (x n j y : ℕ) (hy : foldBound A B x n j = y + 1) : y ∈ foldPart f g x j := by
  induction j generalizing y with
  | zero => exact h x n y hy
  | succ j ih =>
    change (if foldBound A B x n j = 0 then 0 else
      B (Nat.pair x (Nat.pair j (foldBound A B x n j - 1))) n) = y + 1 at hy
    split at hy
    · omega
    exact Part.mem_bind_iff.mpr ⟨_, ih (foldBound A B x n j - 1) (by omega), k _ n y hy⟩

private theorem fold_complete {A B : ℕ → ℕ → ℕ}
    (h : ∀ x y, y ∈ f x → ∃ N, ∀ n ≥ N, A x n = y + 1)
    (k : ∀ x y, y ∈ g x → ∃ N, ∀ n ≥ N, B x n = y + 1)
    (x j y : ℕ) (hy : y ∈ foldPart f g x j) :
    ∃ N, ∀ n ≥ N, foldBound A B x n j = y + 1 := by
  induction j generalizing y with
  | zero => exact h x y hy
  | succ j ih =>
    change y ∈ (foldPart f g x j).bind (fun v => g (Nat.pair x (Nat.pair j v))) at hy
    obtain ⟨v,hv,he⟩ := Part.mem_bind_iff.mp hy
    obtain ⟨a,ha⟩ := ih v hv
    obtain ⟨b,hb⟩ := k _ y he
    refine ⟨max a b, fun n hn => ?_⟩
    change (if foldBound A B x n j = 0 then 0 else
      B (Nat.pair x (Nat.pair j (foldBound A B x n j - 1))) n) = y + 1
    simp [ha n (by omega), hb n (by omega)]

private theorem Fuel.prec (hf : Fuel O f) (hg : Fuel O g) :
    Fuel O (fun p =>
      let (x,k) := Nat.unpair p
      Nat.rec (motive := fun _ => Part ℕ) (f x)
        (fun j v => v.bind fun y => g (Nat.pair x (Nat.pair j y))) k) := by
  obtain ⟨A,hA,h,fA⟩ := hf
  obtain ⟨B,hB,k,fB⟩ := hg
  refine ⟨fun p n => foldBound A B p.unpair.1 n p.unpair.2,
    fold_closed (A := A) (B := B) hA hB, ?_, ?_⟩
  · intro p n y hy
    exact fold_sound h k p.unpair.1 n p.unpair.2 y hy
  · intro p y hy
    exact fold_complete fA fB p.unpair.1 p.unpair.2 y hy

/-- A zero cursor is still searching. One is blocked by an undefined
or unresolved earlier test. A value of y + 2 records success at y.
Both nonzero kinds are absorbing for the rest of this fixed-fuel run. -/
private def advance (j v w : ℕ) :=
  if v = 0 then if w = 0 then 1 else if w - 1 = 0 then j + 2 else 0 else v

private def scan (A : ℕ → ℕ → ℕ) (x n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j v => advance j v (A (Nat.pair x j) n)) k

private theorem scan_succ (A : ℕ → ℕ → ℕ) (x n j : ℕ) :
    scan A x n (j+1) = advance j (scan A x n j) (A (Nat.pair x j) n) := rfl

private theorem scan_closed {A : ℕ → ℕ → ℕ}
    (hA : Rel O (fun p => A p.unpair.1 p.unpair.2)) :
    Rel O (fun p => scan A p.unpair.1 p.unpair.2 p.unpair.2 - 1) := by
  let step := fun (p j v : ℕ) => advance j v (A (Nat.pair p.unpair.1 j) p.unpair.2)
  have v : Rel O (fun p => p.unpair.2.unpair.2) := Rel.arg.right.right
  have j : Rel O (fun p => p.unpair.2.unpair.1) := Rel.arg.right.left
  have w := Rel.call (A := A) hA (Rel.arg.left.left.pair j) Rel.arg.left.right
  exact (Rel.loop (step := step) Rel.arg.right (.fixed 0)
    (v.branch (w.branch (.fixed 1) (w.down.branch j.up.up (.fixed 0))) v)).down

private def search (f : ℕ →. ℕ) (x : ℕ) (i : ℕ) : Part Bool :=
  (fun m => decide (m = 0)) <$> f (Nat.pair x i)

private theorem scan_sound {A : ℕ → ℕ → ℕ} (h : ∀ x n y, A x n = y + 1 → y ∈ f x)
    (x n j : ℕ) :
    (scan A x n j = 0 → ∀ i < j, false ∈ search f x i) ∧
      ∀ y, scan A x n j = y + 2 → y ∈ Nat.rfind (search f x) := by
  induction j with
  | zero =>
    change (0 = 0 → ∀ i < 0, _) ∧ ∀ y, 0 = y + 2 → _
    exact ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim, fun _ hy => by omega⟩
  | succ j ih =>
    rw [scan_succ]
    unfold advance
    by_cases hz : scan A x n j = 0
    · rw [if_pos hz]
      by_cases hw : A (Nat.pair x j) n = 0
      · rw [if_pos hw]
        exact ⟨fun h₁ => by omega, fun _ hy => by omega⟩
      rw [if_neg hw]
      by_cases hw' : A (Nat.pair x j) n - 1 = 0
      · rw [if_pos hw']
        refine ⟨fun h₁ => by omega, fun y hy => ?_⟩
        have : y = j := by omega
        subst y
        exact Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr
          ⟨0,h _ n 0 (by omega),rfl⟩, fun {i} hi => ih.1 hz i hi⟩
      rw [if_neg hw']
      refine ⟨fun _ i hi => ?_, fun _ hy => by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih.1 hz i hlt
      exact (Part.mem_map_iff _).mpr ⟨_,h _ n (A (Nat.pair x i) n - 1) (by omega),
        decide_eq_false hw'⟩
    · rw [if_neg hz]
      exact ⟨fun he => (hz he).elim, ih.2⟩

private theorem scan_prefix {A : ℕ → ℕ → ℕ}
    (h : ∀ x y, y ∈ f x → ∃ N, ∀ n ≥ N, A x n = y + 1)
    (x j : ℕ) (before : ∀ i < j, false ∈ search f x i) :
    ∃ N, ∀ n ≥ N, scan A x n j = 0 := by
  induction j with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => before i (Nat.lt_succ_of_lt hi))
    obtain ⟨v,hv,he⟩ := (Part.mem_map_iff _).mp (before j (Nat.lt_succ_self j))
    have nz : v ≠ 0 := of_decide_eq_false he
    obtain ⟨b,hb⟩ := h _ v hv
    refine ⟨max a b, fun n hn => ?_⟩
    rw [scan_succ, ha n (by omega), hb n (by omega)]
    simp [advance, nz]

private theorem scan_complete {A : ℕ → ℕ → ℕ}
    (h : ∀ x y, y ∈ f x → ∃ N, ∀ n ≥ N, A x n = y + 1)
    (x y : ℕ) (hy : y ∈ Nat.rfind (search f x)) :
    ∃ N, ∀ n ≥ N, scan A x n n - 1 = y + 1 := by
  obtain ⟨v,hv,he⟩ := (Part.mem_map_iff _).mp (Nat.rfind_spec hy)
  have hz : v = 0 := of_decide_eq_true he
  subst v
  obtain ⟨a,ha⟩ := h _ 0 hv
  obtain ⟨b,hb⟩ := scan_prefix h x y (fun i hi => Nat.rfind_min hy hi)
  refine ⟨max (y+1) (max a b), fun n hn => ?_⟩
  have hit : scan A x n (y + 1) = y + 2 := by
    rw [scan_succ, hb n (by omega), ha n (by omega)]
    simp [advance]
  have stable (j : ℕ) (hj : y + 1 ≤ j) : scan A x n j = y + 2 := by
    induction j, hj using Nat.le_induction with
    | base => exact hit
    | succ k _ ih => rw [scan_succ, ih, advance, if_neg (by omega)]
  rw [stable n (by omega)]
  omega

private theorem Fuel.rfind (hf : Fuel O f) :
    Fuel O (fun x => Nat.rfind (search f x)) := by
  obtain ⟨A,hA,h,fA⟩ := hf
  refine ⟨fun x n => scan A x n n - 1, scan_closed (A := A) hA, ?_, scan_complete fA⟩
  intro x n y hy
  change scan A x n n - 1 = y + 1 at hy
  exact (scan_sound h x n n).2 y (by omega)

theorem fuel_of_total (hf : Nat.RecursiveIn O f) (ht : ∀ g ∈ O, ∀ x, (g x).Dom) :
    Fuel O f := by
  induction hf with
  | zero => exact Fuel.total (.fixed 0)
  | succ => exact Fuel.total Rel.arg.up
  | left => exact Fuel.total Rel.arg.left
  | right => exact Fuel.total Rel.arg.right
  | oracle g hg =>
    let a := fun x => (g x).get (ht g hg x)
    have he : g = fun x => Part.some (a x) :=
      funext fun x => Part.eq_some_iff.mpr (Part.get_mem (ht g hg x))
    rw [he]
    exact Fuel.total ((Nat.RecursiveIn.oracle g hg).of_eq (congrFun he))
  | pair _ _ ha hb => exact ha.pair hb
  | comp _ _ ha hb => exact ha.comp hb
  | prec _ _ ha hb => exact ha.prec hb
  | rfind _ ha => exact ha.rfind

/-- For total limit-computable oracles, divergence at x says that for
every pair (fuel, threshold), some later stage of the ordinary computable
approximation to that fixed-fuel run still returns zero. -/
theorem relative_divergence (hf : Nat.RecursiveIn O f)
    (ht : ∀ g ∈ O, ∀ x, (g x).Dom) (hl : ∀ g ∈ O, WeakLimit g) :
    ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧
      ∀ x, (∀ i, ∃ t, R (x,i) t = true) ↔ ¬ (f x).Dom := by
  obtain ⟨A,hA,h,fA⟩ := fuel_of_total hf ht
  obtain ⟨a,ha,lim⟩ := relative_limit hA hl
  have stable (x n : ℕ) : ∃ N, ∀ s ≥ N, a (Nat.pair x n) s = A x n := by
    apply lim
    simp
  let R (p : ℕ × ℕ) (t : ℕ) :=
    decide (a (Nat.pair p.1 p.2.unpair.1) (p.2.unpair.2 + t) = 0)
  have hc : Computable₂ R := by
    have hu : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2.unpair) :=
      unpair.comp (snd.comp fst)
    exact Primrec.eq.decide.to_comp.comp
      (ha.comp (Primrec₂.natPair.to_comp.comp (fst.comp fst) (fst.comp hu))
        (Primrec.nat_add.to_comp.comp (snd.comp hu) snd)) (const 0)
  refine ⟨R,hc,fun x => ?_⟩
  constructor
  · intro test dom
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp dom
    obtain ⟨n,hn⟩ := fA x y hy
    obtain ⟨s,hs⟩ := stable x n
    obtain ⟨t,ht'⟩ := test (Nat.pair n s)
    simp [R, hs (s+t) (by omega), hn n le_rfl] at ht'
  · intro div i
    obtain ⟨s,hs⟩ := stable x i.unpair.1
    have hz : A x i.unpair.1 = 0 := by
      by_contra hn
      exact div (Part.dom_iff_mem.mpr ⟨_,h x i.unpair.1 (A x i.unpair.1 - 1) (by omega)⟩)
    exact ⟨s, by simp [R, hs (i.unpair.2 + s) (by omega), hz]⟩

theorem relative_domain_piTwo (hf : Nat.RecursiveIn {haltOracle} f) :
    ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧
      ∀ x, (∀ i, ∃ t, R (x,i) t = true) ↔ ¬ (f x).Dom := by
  apply relative_divergence hf
  · intro g hg x
    rw [Set.mem_singleton_iff.mp hg, haltOracle]
    exact trivial
  · intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact haltOracle_limit

end FixedQuery.Jump
