import Extensions.Scheduled
import FixedQuery.SentenceAtom
import FixedQuery.Tarski
import FixedQuery.TarskiFinite

namespace FixedQuery.ScheduledCode
open Tarski Eliminate

def member (B : ScheduledData) (t : ℕ) := ∃ i : ℕ, t = B.f i

theorem member_comp (B : ScheduledData) (hB : B.Cut) : ComputablePred (member B) := by
  let query : Query Unit Empty Unit Empty := .range () (.var ())
  apply (ScheduledFront.fixed_query (u := fun x : ℕ => fun _ : Unit => x) 0 hB
    (g := Empty.elim) (fun a => nomatch a) (fun _ => Computable.id) query).of_eq
  intro x
  simp only [query, Query.sat, Term.eval, ScheduledFront.seq, member, Int.natCast_inj,
    Int.natCast_nonneg, true_and]

private theorem pull {X : Type} [Primcodable X] {p : ℕ → Prop} {f : X → ℕ}
    (hp : ComputablePred p) (hf : Computable f) : ComputablePred (fun x => p (f x)) := by
  obtain ⟨g,hg,e⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨g ∘ f,hg.comp hf, by rw [e]; rfl⟩

private theorem branch {X : Type} [Primcodable X]
    {p q r : X → Prop} [DecidablePred p]
    (hp : PrimrecPred p) (hq : PrimrecPred q) (hr : ComputablePred r) :
    ComputablePred (fun x => if p x then q x else r x) := by
  classical
  refine ⟨inferInstance,(hp.decide.to_comp.cond hq.decide.to_comp hr.decide).of_eq ?_⟩
  intro x
  by_cases h : p x <;> simp [h]

end FixedQuery.ScheduledCode

-- From FixedQuery/SentenceAtom.lean
namespace FixedQuery.ScheduledCode
open Tarski
def atom (B : ScheduledData) (tag d x : ℕ) : Prop :=
  let a := d.unpair.1
  let b := d.unpair.2.unpair.1
  let c := d.unpair.2.unpair.2
  if tag = 0 then lookup x a + lookup x b = lookup x c
  else if tag = 1 then lookup x a ≤ lookup x b
  else if tag = 2 then lookup x a = d.unpair.2
  else member B (lookup x a)

theorem atom_uniform (B : ScheduledData) (hB : B.Cut) :
    ComputablePred (fun p : ℕ × ℕ × ℕ => atom B p.1 p.2.1 p.2.2) := by
  have ht : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hd : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have htail := Primrec.snd.comp hd
  have hbc := Primrec.unpair.comp htail
  have ha := lookup_primrec.comp hx (Primrec.fst.comp hd)
  have hb := lookup_primrec.comp hx (Primrec.fst.comp hbc)
  have hc := lookup_primrec.comp hx (Primrec.snd.comp hbc)
  exact branch (Primrec.eq.comp ht (Primrec.const 0))
    (Primrec.eq.comp (Primrec.nat_add.comp ha hb) hc)
    (branch (Primrec.eq.comp ht (Primrec.const 1)) (Primrec.nat_le.comp ha hb)
      (branch (Primrec.eq.comp ht (Primrec.const 2)) (Primrec.eq.comp ha htail)
        (pull (member_comp B hB) ha.to_comp)))

end FixedQuery.ScheduledCode

-- From FixedQuery/Sentence.lean
namespace FixedQuery.ScheduledCode
open Tarski
open Eliminate

/-- The extra successor reserves zero and ensures every descent is strict. -/
def sat (B : ScheduledData) (z x : ℕ) : Prop :=
  match z with
  | 0 => False
  | k+1 =>
    let t := k.unpair.1
    let d := k.unpair.2
    if t = 4 then ¬ sat B d x
    else if t = 5 then sat B d.unpair.1 x ∧ sat B d.unpair.2 x
    else if t = 6 then ∃ y, sat B d (Nat.pair y x)
    else atom B t d x
termination_by z
decreasing_by
  all_goals
    have := Nat.unpair_right_le k
    have := Nat.unpair_left_le k.unpair.2
    have := Nat.unpair_right_le k.unpair.2
    omega

theorem sat_zero (B : ScheduledData) (x : ℕ) : ¬ sat B 0 x := by rw [sat]; exact id

theorem sat_succ (B : ScheduledData) (k x : ℕ) :
    sat B (k+1) x ↔
      if k.unpair.1 = 4 then ¬ sat B k.unpair.2 x
      else if k.unpair.1 = 5 then sat B k.unpair.2.unpair.1 x ∧ sat B k.unpair.2.unpair.2 x
      else if k.unpair.1 = 6 then ∃ y, sat B k.unpair.2 (Nat.pair y x)
      else atom B k.unpair.1 k.unpair.2 x := by
  rw [sat]

variable {A : Type}

private abbrev Formula (A : Type) := Query Unit Empty A Empty
private abbrev Value (A : Type) := Term Unit A Empty

private def order (a b : Value A) : Formula A := .pos (.add b (.scale (-1) a))

private def equal (a b : Value A) : Formula A := .conj (order a b) (order b a)

private def atomic (t d : ℕ) (r : ℕ → A) : Formula A :=
  let a := r d.unpair.1
  let b := r d.unpair.2.unpair.1
  let c := r d.unpair.2.unpair.2
  if t = 0 then equal (.add (.var a) (.var b)) (.var c)
  else if t = 1 then order (.var a) (.var b)
  else if t = 2 then equal (.var a) (.lit d.unpair.2)
  else .range () (.var a)

private theorem order_sat (B : ScheduledData) (u : A → ℤ) (a b : Value A) :
    (order a b).sat (ScheduledFront.seq B) Empty.elim u Empty.elim ↔
      a.eval (ScheduledFront.seq B) u Empty.elim ≤ b.eval (ScheduledFront.seq B) u Empty.elim := by
  simp only [order, Query.sat, Term.eval, neg_one_mul]
  omega

private theorem equal_sat (B : ScheduledData) (u : A → ℤ) (a b : Value A) :
    (equal a b).sat (ScheduledFront.seq B) Empty.elim u Empty.elim ↔
      a.eval (ScheduledFront.seq B) u Empty.elim = b.eval (ScheduledFront.seq B) u Empty.elim := by
  rw [equal, Query.sat, order_sat, order_sat]
  exact le_antisymm_iff.symm

private theorem atomic_sat (B : ScheduledData) (t d x : ℕ) (r : ℕ → A) (u : A → ℤ)
    (hu : ∀ i, u (r i) = (lookup x i : ℤ)) :
    (atomic t d r).sat (ScheduledFront.seq B) Empty.elim u Empty.elim ↔ atom B t d x := by
  unfold atomic atom
  split
  · simp [equal_sat,Term.eval,hu]
    omega
  · split
    · simp [order_sat,Term.eval,hu]
    · split
      · simp [equal_sat,Term.eval,hu]
      · simp only [Query.sat,Term.eval,hu,ScheduledFront.seq,member,Int.natCast_inj,
          Int.natCast_nonneg,true_and]

/-- The binder interprets index zero as the fresh variable. All older
indices refer to the variables prescribed by the previous renaming. -/
def lift (r : ℕ → A) : ℕ → Option A
  | 0 => none
  | i+1 => some (r i)

private theorem lift_spec (x y : ℕ) (r : ℕ → A) (u : A → ℤ)
    (hu : ∀ i, u (r i) = (lookup x i : ℤ)) :
    ∀ i, push (y : ℤ) u (lift r i) = (lookup (Nat.pair y x) i : ℤ) := by
  rintro (_|i)
  · rw [lookup_pair_zero]; rfl
  · rw [lookup_pair_succ]; exact hu i

/-- Decode syntax independently of the recurrence base. -/
def translate (z : ℕ) {A : Type} (r : ℕ → A) : Query Unit Empty A Empty :=
  match z with
  | 0 => .pos (.lit (-1))
  | k+1 =>
    let t := k.unpair.1
    let d := k.unpair.2
    if t = 4 then .neg (translate d r)
    else if t = 5 then .conj (translate d.unpair.1 r) (translate d.unpair.2 r)
    else if t = 6 then .value (translate d (lift r))
    else atomic t d r
termination_by z
decreasing_by
  all_goals
    have := Nat.unpair_right_le k
    have := Nat.unpair_left_le k.unpair.2
    have := Nat.unpair_right_le k.unpair.2
    omega

theorem translate_sat (B : ScheduledData) (z x : ℕ) (r : ℕ → A) (u : A → ℤ)
    (hu : ∀ i, u (r i) = (lookup x i : ℤ)) :
    (translate z r).sat (ScheduledFront.seq B) Empty.elim u Empty.elim ↔ sat B z x := by
  induction z using Nat.strong_induction_on generalizing A x with
  | ind z ih =>
    cases z with
    | zero => simp [translate, Query.sat, Term.eval, sat]
    | succ k =>
      have d := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have a := (Nat.unpair_left_le _).trans_lt d
      have b := (Nat.unpair_right_le _).trans_lt d
      rw [translate, sat_succ]
      split
      · rw [Query.sat, ih _ d x r u hu]
      · split
        · rw [Query.sat, ih _ a x r u hu, ih _ b x r u hu]
        · split
          · rw [Query.sat]
            exact exists_congr fun y => ih _ d _ _ _ (lift_spec x y r u hu)
          · exact atomic_sat B _ _ x r u hu

theorem sat_fixed (B : ScheduledData) (hB : B.Cut) (z : ℕ) : ComputablePred (sat B z) := by
  have coord (i : ℕ) : Computable (fun x => lookup x i) :=
    lookup_comp.comp Computable.id (Computable.const i)
  apply (ScheduledFront.fixed_query (u := lookup) 0 hB (g := Empty.elim) (fun a => nomatch a)
    coord (translate z id)).of_eq
  exact fun x => translate_sat B z x id (fun i => (lookup x i : ℤ)) (fun _ => rfl)

end FixedQuery.ScheduledCode

-- From FixedQuery/TarskiStep.lean
namespace FixedQuery.ScheduledCode
open Tarski
open Computable
open Nat.Partrec (Code)
open scoped Classical

private abbrev Request := (ℕ × Code) × ℕ

private noncomputable def test (B : ScheduledData) (p : Request) (w : ℕ) : Bool :=
  let z := p.1.1
  let c := p.1.2
  let i := p.2.unpair.1
  let x := p.2.unpair.2
  let t := i.pred.unpair.1
  let d := i.pred.unpair.2
  let a := w.unpair.1
  let b := w.unpair.2
  decide (0 < i) && decide (i ≤ z) &&
  (bif decide (t = 4) then
    !(decide ((Code.evaln a c (Nat.pair d x)).getD 0 = 0))
  else bif decide (t = 5) then
    decide (Code.evaln a c (Nat.pair d.unpair.1 x) = some 0) &&
    decide (Code.evaln b c (Nat.pair d.unpair.2 x) = some 0)
  else bif decide (t = 6) then
    decide (Code.evaln a c (Nat.pair d (Nat.pair b x)) = some 0)
  else decide (atom B t d x))

set_option maxHeartbeats 300000 in
private theorem effective (B : ScheduledData) (hB : B.Cut) : Computable₂ (test B) := by
  apply Computable₂.mk
  have req : Computable fun v : Request × ℕ => v.1.2.unpair :=
    Computable.unpair.comp (snd.comp fst)
  have z : Computable fun v : Request × ℕ => v.1.1.1 := fst.comp (fst.comp fst)
  have c : Computable fun v : Request × ℕ => v.1.1.2 := snd.comp (fst.comp fst)
  have i := fst.comp req
  have x := snd.comp req
  have k := Computable.unpair.comp (Computable.pred.comp i)
  have t := fst.comp k
  have d := snd.comp k
  have a : Computable fun v : Request × ℕ => v.2.unpair.1 :=
    fst.comp (Computable.unpair.comp snd)
  have b : Computable fun v : Request × ℕ => v.2.unpair.2 :=
    snd.comp (Computable.unpair.comp snd)
  have dlo := fst.comp (Computable.unpair.comp d)
  have dhi := snd.comp (Computable.unpair.comp d)
  have probe := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp d x))
  have p := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp dlo x))
  have q := Code.primrec_evaln.to_comp.comp
    ((b.pair c).pair (Primrec₂.natPair.to_comp.comp dhi x))
  have r := Code.primrec_evaln.to_comp.comp
    ((a.pair c).pair (Primrec₂.natPair.to_comp.comp d (Primrec₂.natPair.to_comp.comp b x)))
  have solution := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp (const 0) i)
      (Primrec.nat_le.decide.to_comp.comp i z))
    ((Primrec.eq.decide.to_comp.comp t (const 4)).cond
      (Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp (probe.option_getD (const 0)) (const 0)))
      ((Primrec.eq.decide.to_comp.comp t (const 5)).cond
        (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp p (const (some 0)))
          (Primrec.eq.decide.to_comp.comp q (const (some 0))))
        ((Primrec.eq.decide.to_comp.comp t (const 6)).cond
          (Primrec.eq.decide.to_comp.comp r (const (some 0)))
          ((atom_uniform B hB).decide.comp (t.pair (d.pair x))))))

  apply solution.of_eq
  intro v
  rfl

noncomputable def step (B : ScheduledData) (z : ℕ) (c : Code) (v : ℕ) : Part ℕ :=
  Runs.witness (test B) ((z,c),v)

theorem step_computable (B : ScheduledData) (hB : B.Cut) :
    Partrec (fun p : ℕ × Code × ℕ => step B p.1 p.2.1 p.2.2) :=
  (Runs.witness_partrec (effective B hB)).comp
    ((fst.pair (fst.comp snd)).pair (snd.comp snd))

theorem step_cut {B : ScheduledData} {z i x : ℕ} {c : Code} (h : (step B z c (Nat.pair i x)).Dom) :
    0 < i ∧ i ≤ z := by
  obtain ⟨w,hw⟩ := (Runs.witness_dom _ _).mp h
  simp only [test, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_iff] at hw
  exact hw.1

private theorem negative (c : Code) (v : ℕ) (ht : (c.eval v).Dom) :
    (∃ n, (Code.evaln n c v).getD 0 ≠ 0) ↔ ¬ 0 ∈ c.eval v := by
  constructor
  · rintro ⟨n,h⟩ h0
    cases hn : Code.evaln n c v with
    | none => simp [hn] at h
    | some m =>
      have he := Part.mem_unique (Code.evaln_sound (x := m) hn) h0
      simp [hn,he] at h
  · intro hn
    obtain ⟨v',hv'⟩ := Part.dom_iff_mem.mp ht
    obtain ⟨n,h⟩ := Code.evaln_complete.mp hv'
    change Code.evaln n c v = some v' at h
    exact ⟨n,by simpa [h] using (show v' ≠ 0 from fun eq => hn (eq ▸ hv'))⟩

theorem step_succ (B : ScheduledData) (z k x : ℕ) (c : Code) (ht : ∀ v, (c.eval v).Dom) (hz : k+1 ≤ z) :
    (step B z c (Nat.pair (k+1) x)).Dom ↔
      if k.unpair.1 = 4 then ¬ 0 ∈ c.eval (Nat.pair k.unpair.2 x)
      else if k.unpair.1 = 5 then
        0 ∈ c.eval (Nat.pair k.unpair.2.unpair.1 x) ∧
        0 ∈ c.eval (Nat.pair k.unpair.2.unpair.2 x)
      else if k.unpair.1 = 6 then ∃ y, 0 ∈ c.eval (Nat.pair k.unpair.2 (Nat.pair y x))
      else atom B k.unpair.1 k.unpair.2 x := by
  rw [step, Runs.witness_dom]
  by_cases a : k.unpair.1 = 4
  · simp [test,hz,a, ← negative c _ (ht _)]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨_,hw⟩
    · rintro ⟨n,hn⟩
      exact ⟨Nat.pair n 0, by simpa using hn⟩
  by_cases b : k.unpair.1 = 5
  · simp [test,hz,b,Code.evaln_complete]
    constructor
    · rintro ⟨w,h,h'⟩
      exact ⟨⟨_,h⟩,⟨_,h'⟩⟩
    · rintro ⟨⟨u,h⟩,⟨v,h'⟩⟩
      exact ⟨Nat.pair u v, by simpa using And.intro h h'⟩
  by_cases e : k.unpair.1 = 6
  · simp [test,hz,e,Code.evaln_complete]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨_,_,h⟩
    · rintro ⟨y,u,h⟩
      exact ⟨Nat.pair u y, by simpa using h⟩
  simp [test,hz,a,b,e]

end FixedQuery.ScheduledCode

-- From FixedQuery/TarskiUpper.lean
namespace FixedQuery.ScheduledCode
open Tarski

open Nat.Partrec (Code)

variable {B : ScheduledData} {z : ℕ} {c : Code}

private def Correct (B : ScheduledData) (z : ℕ) (c : Code) (i : ℕ) : Prop :=
  ∀ x, 0 ∈ c.eval (Nat.pair i x) ↔ i ≤ z ∧ sat B i x

private theorem next (ht : ∀ v, (c.eval v).Dom) (k x : ℕ)
    (ih : ∀ i < k+1, Correct B z c i) :
    (step B z c (Nat.pair (k+1) x)).Dom ↔ k+1 ≤ z ∧ sat B (k+1) x := by
  by_cases hz : k+1 ≤ z
  · have u := Nat.unpair_right_le k
    have l := Nat.unpair_left_le k.unpair.2
    have r := Nat.unpair_right_le k.unpair.2
    have small (i : ℕ) (hi : i ≤ k) (v : ℕ) :
        0 ∈ c.eval (Nat.pair i v) ↔ sat B i v :=
      (ih i (by omega) v).trans (and_iff_right (by omega))
    rw [step_succ B z k x c ht hz, and_iff_right hz, sat_succ]
    simp only [small _ u, small _ (l.trans u), small _ (r.trans u)]
  · exact iff_of_false (fun h => hz (step_cut h).2) (fun h => hz h.1)

/-- The local equations characterize exactly one *predicate* on tables.
The ordinary program realizing it need not be unique. -/
theorem equations (B : ScheduledData) (z : ℕ) (c : Code) :
    good (step B) z c ↔
      (∀ x, (c.eval x).Dom) ∧ ∀ x, 0 ∈ c.eval x ↔ x.unpair.1 ≤ z ∧ sat B x.unpair.1 x.unpair.2 := by
  have base (x : ℕ) : (step B z c (Nat.pair 0 x)).Dom ↔ 0 ≤ z ∧ sat B 0 x :=
    iff_of_false (fun h => (Nat.lt_irrefl 0) (step_cut h).1) (fun h => sat_zero B x h.2)
  constructor
  · rintro ⟨ht,he⟩
    have hi (i : ℕ) : Correct B z c i := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro x
        rw [he]
        cases i with
        | zero => exact base x
        | succ k => exact next ht k x ih
    refine ⟨ht,fun x => ?_⟩
    simpa only [Nat.pair_unpair] using hi x.unpair.1 x.unpair.2
  · rintro ⟨ht,he⟩
    have hi (i : ℕ) : Correct B z c i := by
      intro x
      simpa only [Nat.unpair_pair] using he (Nat.pair i x)
    have hc (i x : ℕ) :
        0 ∈ c.eval (Nat.pair i x) ↔ (step B z c (Nat.pair i x)).Dom := by
      rw [hi i x]
      cases i with
      | zero => exact (base x).symm
      | succ k => exact (next ht k x (fun j _ => hi j)).symm
    refine ⟨ht,fun x => ?_⟩
    simpa only [Nat.pair_unpair] using hc x.unpair.1 x.unpair.2

theorem upper (B : ScheduledData) (hB : B.Cut) {O : Set (ℕ →. ℕ)}
    (hO : Nat.RecursiveIn O Jump.infOracle) : Jump.Compiles O (sat B) := by
  apply specialize
  apply compile (step_computable B hB) _ _ hO
  · intro z
    obtain ⟨c,hc⟩ := table (sat B) (sat_fixed B hB) z
    exact ⟨c,(equations B z c).mpr hc⟩
  · intro z c h
    obtain ⟨ht,he⟩ := (equations B z c).mp h
    exact ⟨ht,fun x => (he x).trans not_not.symm⟩

end FixedQuery.ScheduledCode

-- From FixedQuery/SentenceDegree.lean
namespace FixedQuery.ScheduledCode
open Tarski
open scoped Classical
noncomputable def truth (B : ScheduledData) (z : ℕ) : Part ℕ :=
  Part.some (if sat B z 0 then 0 else 1)

theorem truth_upper (B : ScheduledData) (hB : B.Cut) (O : Set (ℕ →. ℕ))
    (h : Nat.RecursiveIn O Jump.infOracle) : Nat.RecursiveIn O (truth B) := by
    obtain ⟨d,hd,ok⟩ := upper B hB h
    have cv : Computable (fun y : ℕ => 1 - y) :=
      Primrec.nat_sub.to_comp.comp (Computable.const 1) Computable.id
    have run : Partrec (fun n : ℕ => ((Jump.decodeCode n).eval 0).map (fun y => 1-y)) :=
      (Nat.Partrec.Code.eval_part.comp Jump.decodeCode_computable
        (Computable.const 0)).map (cv.comp Computable.snd).to₂
    apply ((Partrec.nat_iff.mp run).recursiveIn.comp hd).of_eq
    intro z
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((ok z).total 0)
    have e := (ok z).spec 0
    rw [Part.eq_some_iff.mpr hr,Part.mem_some_iff] at e
    change (Part.some (Encodable.encode (d z)) >>= fun k => ((Jump.decodeCode k).eval 0).map (fun y => 1-y)) = _
    simp [Part.eq_some_iff.mpr hr,truth]
    split <;> rename_i hh
    · have h' : 0 ≠ r := fun h' => e.mp h' hh
      omega
    · have h' := e.mpr hh
      omega

end FixedQuery.ScheduledCode
