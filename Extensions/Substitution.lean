import FixedQuery.SentenceExpress
import FixedQuery.Jump

/-! Natural-number coding as in FixedQuery.Tarski. Membership tags may
denote distinct predicates. Interpretation preserves every environment,
including open formulas under negation and quantification. -/
namespace Extensions.Substitution

open FixedQuery Tarski

abbrev Signature := ℕ → ℕ → Prop

def atomic (R : Signature) (t d x : ℕ) :=
  if t = 0 then lookup x d.unpair.1 + lookup x d.unpair.2.unpair.1 = lookup x d.unpair.2.unpair.2
  else if t = 1 then lookup x d.unpair.1 ≤ lookup x d.unpair.2.unpair.1
  else if t = 2 then lookup x d.unpair.1 = d.unpair.2
  else R t (lookup x d.unpair.1)

def holds (R : Signature) (z x : ℕ) : Prop :=
  match z with
  | 0 => False
  | k+1 =>
    let t := k.unpair.1
    let d := k.unpair.2
    if t = 4 then ¬ holds R d x
    else if t = 5 then holds R d.unpair.1 x ∧ holds R d.unpair.2 x
    else if t = 6 then ∃ y, holds R d (Nat.pair y x)
    else atomic R t d x
termination_by z
decreasing_by
  all_goals
    have := Nat.unpair_right_le k
    have := Nat.unpair_left_le k.unpair.2
    have := Nat.unpair_right_le k.unpair.2
    omega

open scoped Classical in
noncomputable def truth (R : Signature) (z : ℕ) : Part ℕ :=
  Part.some (if holds R z 0 then 0 else 1)

def code (t d : ℕ) := Nat.pair t d + 1
def mem (t i : ℕ) := code t (Nat.pair i 0)
def neg (p : ℕ) := code 4 p
def either (p q : ℕ) := neg (Emit.conj (neg p) (neg q))

variable {R S : Signature}

theorem add (R : Signature) (x i j k : ℕ) :
    holds R (Emit.add i j k) x ↔ lookup x i + lookup x j = lookup x k := by
  rw [Emit.add,holds]
  simp [atomic]

theorem conj (R : Signature) (x p q : ℕ) :
    holds R (Emit.conj p q) x ↔ holds R p x ∧ holds R q x := by
  rw [Emit.conj,holds]
  simp

theorem ex (R : Signature) (x p : ℕ) :
    holds R (Emit.ex p) x ↔ ∃ y, holds R p (Nat.pair y x) := by
  rw [Emit.ex,holds]
  simp

theorem not_hold (R : Signature) (x p : ℕ) : holds R (neg p) x ↔ ¬holds R p x := by
  rw [neg,code,holds]
  simp

theorem or_hold (R : Signature) (x p q : ℕ) :
    holds R (either p q) x ↔ holds R p x ∨ holds R q x := by
  rw [either,not_hold,conj,not_hold,not_hold]
  tauto

theorem mem3 (R : Signature) (x i : ℕ) : holds R (mem 3 i) x ↔ R 3 (lookup x i) := by
  rw [mem,code,holds]
  simp [atomic]

theorem mem7 (R : Signature) (x i : ℕ) : holds R (mem 7 i) x ↔ R 7 (lookup x i) := by
  rw [mem,code,holds]
  simp [atomic]

open Primrec

theorem code_pr : Primrec₂ code := succ.comp Primrec₂.natPair
theorem mem_pr (t : ℕ) : Primrec (mem t) :=
  code_pr.comp (const t) (Primrec₂.natPair.comp Primrec.id (const 0))
theorem add_pr {f g h : ℕ → ℕ} (a : Primrec f) (b : Primrec g) (c : Primrec h) :
    Primrec fun i => Emit.add (f i) (g i) (h i) :=
  code_pr.comp (const 0) (Primrec₂.natPair.comp a (Primrec₂.natPair.comp b c))
theorem neg_pr : Primrec neg := code_pr.comp (const 4) Primrec.id
theorem either_pr : Primrec₂ either :=
  neg_pr.comp (Emit.conj_comp.comp (neg_pr.comp fst) (neg_pr.comp snd))

def Translates (R S : Signature) :=
  ∃ g : ℕ → ℕ, Primrec g ∧ ∀ z x, holds S (g z) x ↔ holds R z x

/-- All replacement atoms are evaluated in the current stack. -/
def Replaces (R S : Signature) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ t i x, 3 ≤ t → t ≠ 4 → t ≠ 5 → t ≠ 6 →
    (holds S (f t i) x ↔ R t (lookup x i))

private def fromList (l : List ℕ) (n : ℕ) := l[n]?.getD 0

private def step (f : ℕ → ℕ → ℕ) (n : ℕ) (l : List ℕ) :=
  let t := n.pred.unpair.1
  let d := n.pred.unpair.2
  if n = 0 then 0
  else if t = 4 then neg (fromList l d)
  else if t = 5 then Emit.conj (fromList l d.unpair.1) (fromList l d.unpair.2)
  else if t = 6 then Emit.ex (fromList l d)
  else if t < 3 then n
  else f t d.unpair.1

private theorem step_pr {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec (fun l : List ℕ => step f l.length l) := by
  have n : Primrec (fun l : List ℕ => l.length) := list_length
  have t := fst.comp (unpair.comp (Primrec.pred.comp n))
  have d := snd.comp (unpair.comp (Primrec.pred.comp n))
  have i := fst.comp (unpair.comp d)
  have j := snd.comp (unpair.comp d)
  have read {g : List ℕ → ℕ} (h : Primrec g) : Primrec (fun l => fromList l (g l)) :=
    option_getD.comp (list_getElem?.comp Primrec.id h) (const 0)
  refine ((Primrec.eq.decide.comp n (const 0)).cond (const 0)
    ((Primrec.eq.decide.comp t (const 4)).cond (neg_pr.comp (read d))
    ((Primrec.eq.decide.comp t (const 5)).cond (Emit.conj_comp.comp (read i) (read j))
    ((Primrec.eq.decide.comp t (const 6)).cond (Emit.ex_comp.comp (read d))
    ((nat_lt.decide.comp t (const 3)).cond n (hf.comp t i)))))).of_eq ?_
  intro l
  simp [step,Bool.cond_decide]

private def rewriteCode (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  step f n ((List.range n).map fun i => if _h : i < n then rewriteCode f i else 0)
termination_by n

private theorem unfold_code (f : ℕ → ℕ → ℕ) (n : ℕ) :
    rewriteCode f n = step f n ((List.range n).map (rewriteCode f)) := by
  rw [rewriteCode]
  congr 1
  exact List.map_congr_left (fun i hi => by rw [dif_pos (List.mem_range.mp hi)])

theorem translate {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (he : Replaces R S f) :
    Translates R S := by
  have pc : Primrec₂ (fun (_ : ℕ) n => rewriteCode f n) := by
    apply Primrec.nat_strong_rec _ (g := fun _ l => some (step f l.length l))
      (option_some.comp ((step_pr hf).comp snd))
    intro _ n
    simp only [List.length_map,List.length_range]
    exact congrArg some (unfold_code f n).symm
  refine ⟨rewriteCode f,pc.comp (const 0) Primrec.id,?_⟩
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro x
    rw [unfold_code]
    cases z with
    | zero => change holds S 0 x ↔ holds R 0 x; rw [holds,holds]
    | succ k =>
      let t := k.unpair.1
      let d := k.unpair.2
      have hd : d < k+1 := Nat.lt_succ_of_le (Nat.unpair_right_le k)
      have hi := (Nat.unpair_left_le d).trans_lt hd
      have hj := (Nat.unpair_right_le d).trans_lt hd
      have get (m) (hm : m < k+1) :
          fromList ((List.range (k+1)).map (rewriteCode f)) m = rewriteCode f m := by
        simp [fromList,hm]
      unfold d at hd hi hj
      simp only [step,Nat.succ_ne_zero,if_false,Nat.pred_succ,get _ hd,get _ hi,get _ hj]
      conv_rhs => rw [holds]
      by_cases h4 : t = 4
      · simp only [t] at h4
        simp only [h4,if_true,not_hold,ih _ hd]
      by_cases h5 : t = 5
      · simp only [t] at h5
        simp only [h5,if_true,show (5 : ℕ) ≠ 4 by decide,if_false,conj,ih _ hi,ih _ hj]
      by_cases h6 : t = 6
      · simp only [t] at h6
        simp only [h6,if_true,show (6 : ℕ) ≠ 4 by decide,show (6 : ℕ) ≠ 5 by decide,if_false,ex,ih _ hd]
      unfold t at h4 h5 h6
      simp only [h4,h5,h6,if_false]
      split
      · rename_i h
        rw [holds]
        simp [h4,h5,h6,atomic]
        split_ifs <;> first | rfl | omega
      · rename_i h
        simp only [atomic,show k.unpair.1 ≠ 0 by omega,show k.unpair.1 ≠ 1 by omega,
          show k.unpair.1 ≠ 2 by omega,if_false]
        exact he _ _ _ (by omega) h4 h5 h6

theorem Translates.compiler (tr : Translates R S) {O : Set (ℕ →. ℕ)}
    (h : Jump.Compiles O (holds S)) : Jump.Compiles O (holds R) := by
  obtain ⟨g,hg,e⟩ := tr
  obtain ⟨c,hc,ok⟩ := h
  have pre : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
    RecursiveIn.iff_nat.mp hg.to_comp.computableIn
  refine ⟨fun z => c (g z),(hc.comp pre).of_eq (fun _ => by simp),fun z => ?_⟩
  exact (funext fun x => propext (e z x)) ▸ ok (g z)

theorem Translates.decide (tr : Translates R S) {O : Set (ℕ →. ℕ)}
    (h : Nat.RecursiveIn O (truth S)) : Nat.RecursiveIn O (truth R) := by
  obtain ⟨g,hg,e⟩ := tr
  have pre : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
    RecursiveIn.iff_nat.mp hg.to_comp.computableIn
  apply (h.comp pre).of_eq
  intro x
  by_cases yes : holds R x 0
  · simp [truth,yes,(e x 0).mpr yes]
  · simp [truth,yes,mt (e x 0).mp yes]

end Extensions.Substitution
