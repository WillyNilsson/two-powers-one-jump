import Extensions.Select
import Extensions.Rays
import Extensions.Nested
import Extensions.Indexed
import Extensions.Tables
import Extensions.FiniteCut
import Extensions.Factors
import Extensions.Growth
import FixedQuery.JumpNormal

/-! The halting lower bound is unconditional. For the matching Turing upper
bound it suffices to prove a single rational gap inequality. Effective
projection occurs only on the separate nonadaptive route. -/
namespace Extensions.OneJump

open FixedQuery Jump Substitution Pooling Diagrams
open scoped Classical

/-- An arithmetic bound for every allowed total coefficient weight.
The tail may depend on the weight. -/
def Estimates (T : ℕ → ℕ) := ∀ K, Nonempty (Estimate K (T K))

/-- The outstanding effective projection. For each code choose a transition
word. start summarizes the finite prefix, including all numerical inputs.
Windows start at a good cut beyond the arithmetic tail for the same K. -/
structure Projection (T : ℕ → ℕ) where
  count : ℕ → ℕ
  step : ℕ × ℕ → ℕ → ℕ
  start : ℕ × ℕ → Runs.Start ℕ
  verdict : ℕ × List Bool → Bool
  countC : Computable count
  stepC : Computable₂ step
  startC : Computable start
  verdictC : Computable verdict
  closed : ∀ z, Returns.Closed (Rank.machineAt step z) (count z)
  legal : ∀ z x, (start (z,x)).2 < count z
  read : ∀ z, ∃ K P R a, 2 ≤ K ∧ 0 < P ∧ 2*(T K+1) ≤ a ∧ Bins.safe K R a ∧
    Bins.Reads K P R a (count z) (Rank.machineAt step z)
  semantics : ∀ z x, holds two z x ↔ verdict (z, Batch.tab (count z)
    (fun q => decide (Runs.recurrent (Runs.run (Rank.machineAt step z) (start (z,x))) q))) = true

/-- The original lower-bound target. We realize it by direct word coding. -/
def Grid := ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, holds two (g z) x ↔ halts z

open OAI.SingleFold TM2Macro in
theorem enumerable {A : ℕ → Prop} (h : REPred A) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, holds two (g z) x ↔ A z := by
  have hp : REPred (fun a : Fin 1 → ℕ => A (a 0)) :=
    Partrec.comp h (Computable.fin_app.comp Computable.id (Computable.const 0))
  obtain ⟨Q,_,_,M,eq⟩ := exists_counter hp
  let d (z : ℕ) := counterInput (fun _ : Fin 1 => z)
  have hc (j) : Computable (fun z => d z j) := by
    unfold d counterInput
    cases inputSlot j with
    | none => exact Computable.const 0
    | some i => exact Computable.id
  obtain ⟨g,hg,ok⟩ := Readout.halting M d hc
  exact ⟨g,hg,fun z x => (ok z x).trans (eq (fun _ => z)).symm⟩

theorem halting_reduction : Grid := by
  have hc : Computable machine :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp Computable.unpair)
  exact enumerable (Nat.Partrec.Code.eval_part.comp hc
    (Computable.snd.comp Computable.unpair)).dom_re

variable {T : ℕ → ℕ} (arithmetic : Estimates T) (proj : Projection T)

noncomputable def family (a : Estimates T) (p : Projection T) : Machine.Family where
  count := p.count
  step := p.step
  start := p.start
  verdict := p.verdict
  countC := p.countC
  stepC := p.stepC
  startC := p.startC
  verdictC := p.verdictC
  closed := p.closed
  legal := p.legal
  returns z := by
    obtain ⟨K,_,_,_,hk,hp,ha,hs,read⟩ := p.read z
    exact repeats (a K).some hp (Bins.local_read (a K).some hk ha hs read)

theorem semantics : Machine.language (family arithmetic proj) = holds two :=
  funext fun z => funext fun x => propext (proj.semantics z x).symm

include arithmetic proj in
theorem upper (O : Set (ℕ →. ℕ)) (ho : Nat.RecursiveIn O haltOracle) :
    Compiles O (holds two) ∧ Nat.RecursiveIn O (truth two) := by
  have hc := Machine.compiler (family arithmetic proj) O ho
  have ht := Machine.truth (family arithmetic proj) O ho
  rw [semantics] at hc ht
  exact ⟨hc,ht⟩

theorem compiler_truth (R : Signature) {O : Set (ℕ →. ℕ)} (h : Compiles O (holds R)) :
    Nat.RecursiveIn O (truth R) := by
  obtain ⟨d,hd,ok⟩ := h
  have cv : Computable (fun y : ℕ => 1 - y) :=
    Primrec.nat_sub.to_comp.comp (Computable.const 1) Computable.id
  have run : Partrec (fun n : ℕ => ((decodeCode n).eval 0).map (fun y => 1-y)) :=
    (Nat.Partrec.Code.eval_part.comp decodeCode_computable
      (Computable.const 0)).map (cv.comp Computable.snd).to₂
  apply ((Partrec.nat_iff.mp run).recursiveIn.comp hd).of_eq
  intro z
  obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((ok z).total 0)
  have e := (ok z).spec 0
  rw [Part.eq_some_iff.mpr hr,Part.mem_some_iff] at e
  change (Part.some (Encodable.encode (d z)) >>= fun k => ((decodeCode k).eval 0).map (fun y => 1-y)) = _
  simp [Part.eq_some_iff.mpr hr,truth]
  split <;> rename_i hh
  · have ne : 0 ≠ r := fun eq => e.mp eq hh
    omega
  · have := e.mpr hh
    omega

theorem lower {O : Set (ℕ →. ℕ)} (h : Nat.RecursiveIn O (truth two)) :
    Nat.RecursiveIn O haltOracle := by
  obtain ⟨g,hg,e⟩ := halting_reduction
  have pre : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
    RecursiveIn.iff_nat.mp hg.computableIn
  apply (h.comp pre).of_eq
  intro z
  by_cases hz : halts z
  · simp [truth,haltOracle,hz,(e z 0).mpr hz]
  · simp [truth,haltOracle,hz,mt (e z 0).mp hz]

/-- The witness argument needs no effective projection and no uniform
choice of estimates. It works with existence at every coefficient budget. -/
theorem degree_of_supply (a : TailGame.Supply) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Nat.RecursiveIn O (truth pool) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds pool) ↔ Nat.RecursiveIn O haltOracle) := by
  have hc : Compiles O (holds two) ↔ Nat.RecursiveIn O haltOracle :=
    ⟨fun h => lower (compiler_truth two h),
      fun h => (same_degree O).2.mp (BoundedEval.compiler a h)⟩
  have ht : Nat.RecursiveIn O (truth two) ↔ Nat.RecursiveIn O haltOracle :=
    ⟨lower,fun h => compiler_truth two (hc.mpr h)⟩
  exact ⟨ht,hc,(same_degree O).1.trans ht,(same_degree O).2.trans hc⟩

theorem estimates_of_gap {C : ℕ} (h : Peel.RationalGap C) : Estimates (BitBudget.tail C) :=
  fun k => ⟨Nested.estimate h k⟩

theorem degree_of_gap {C : ℕ} (h : Peel.RationalGap C) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Nat.RecursiveIn O (truth pool) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds pool) ↔ Nat.RecursiveIn O haltOracle) :=
  degree_of_supply (fun k => ⟨_,estimates_of_gap h k⟩) O

/-- The interlaced family changes from one jump at zero slope to
true arithmetic at every positive slope (Indexed.complete). -/
theorem zero_slope {C a : ℕ} (h : Peel.RationalGap C) (ha : 0 < a) (c : ℕ)
    (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (Indexed.observed a 0 c)) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds (Indexed.observed a 0 c)) ↔ Nat.RecursiveIn O haltOracle) :=
  ⟨(Indexed.same_degree ha c O).1.trans (degree_of_gap h O).1,
   (Indexed.same_degree ha c O).2.trans (degree_of_gap h O).2.1⟩

include arithmetic proj in
theorem conditional_degree (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds two) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Nat.RecursiveIn O (truth pool) ↔ Nat.RecursiveIn O haltOracle) ∧
    (Compiles O (holds pool) ↔ Nat.RecursiveIn O haltOracle) := by
  have ht : Nat.RecursiveIn O (truth two) ↔ Nat.RecursiveIn O haltOracle :=
    ⟨lower,fun h => (upper arithmetic proj O h).2⟩
  have hc : Compiles O (holds two) ↔ Nat.RecursiveIn O haltOracle :=
    ⟨fun h => lower (compiler_truth two h),fun h => (upper arithmetic proj O h).1⟩
  exact ⟨ht,hc,(same_degree O).1.trans ht,(same_degree O).2.trans hc⟩

include arithmetic proj in
theorem truth_table_upper : Tables.UsesBatch (fun z => holds two z 0) := by
  have h := Tables.upper (family arithmetic proj)
  rwa [semantics] at h

theorem truth_table_hard {A : ℕ → Prop} (h : Tables.UsesBatch A) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ z x, holds two (f z) x ↔ A z := by
  obtain ⟨_,hg,e⟩ := halting_reduction
  exact Tables.complete hg e h

theorem pooled_hard {A : ℕ → Prop} (h : Tables.UsesBatch A) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ z x, holds pool (f z) x ↔ A z := by
  obtain ⟨f,hf,ok⟩ := truth_table_hard h
  obtain ⟨g,hg,eq⟩ := to_pool
  exact ⟨_,hg.to_comp.comp hf,fun z x => (eq (f z) x).trans (ok z x)⟩

theorem lower_all (O : Set (ℕ →. ℕ))
    (h : Nat.RecursiveIn O (truth two) ∨ Compiles O (holds two) ∨
         Nat.RecursiveIn O (truth pool) ∨ Compiles O (holds pool)) :
    Nat.RecursiveIn O haltOracle := by
  rcases h with a|a|a|a
  · exact lower a
  · exact lower (compiler_truth two a)
  · exact lower ((same_degree O).1.mp a)
  · exact lower (compiler_truth two ((same_degree O).2.mp a))

/-- A minimal equation with roots two and three is enough for the
halting lower bound on any eventually strictly increasing solution. -/
theorem growing_lower {r : ℕ} {u : ℕ → ℤ} {c : Fin r → ℤ}
    (eq : Recurrences.Equation c u) (m : Content.Minimal r u) (g : Solutions.Growing u)
    (a : Factors.Root c 2) (b : Factors.Root c 3) {O : Set (ℕ →. ℕ)}
    (h : Nat.RecursiveIn O (truth (Clipping.observed u)) ∨
      Compiles O (holds (Clipping.observed u))) : Nat.RecursiveIn O haltOracle := by
  apply lower
  apply (Factors.independent eq m g a b).decide
  exact h.elim id (compiler_truth _)

end Extensions.OneJump
