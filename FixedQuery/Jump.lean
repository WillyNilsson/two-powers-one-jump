import FixedQuery.JumpCompiler
import FixedQuery.JumpNormal
import FixedQuery.JumpCut
import FixedQuery.JumpLimit
import FixedQuery.JumpLine
import FixedQuery.JumpHalting

/-!
# Exact relative computability of compiling an initial segment

The general upper bound works for every uniformly enumerable family of
downward closed sets. The lower bound needs only the indicated positive
instances of the arithmetic presentation. The oracle can be any set of
partial functions on the naturals, as in Mathlib's Nat.RecursiveIn.
-/

namespace FixedQuery.Jump
open Nat.Partrec (Code)
open Computable
open Encodable (encode)
open Interface.Representation
open scoped Classical

variable {O : Set (ℕ →. ℕ)}

/-- Compiled programs are total and use no oracle. Only the map giving
the code as a function of its numerical parameter uses the oracle. -/
def Compiles (O : Set (ℕ →. ℕ)) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ compiler : ℕ → Code, Nat.RecursiveIn O (fun z => Part.some (encode (compiler z))) ∧
    ∀ z, Compiler.Decides (compiler z) (P z)

/-- A least successful stopping test can be found with the infinitude oracle.
Both the all-true case and the empty case have a least stopping index. -/
theorem first_stop {P : ℕ → ℕ → Prop} {T : ℕ × ℕ → ℕ → Bool}
    (hc : Computable₂ T) (ht : ∀ x i, P x i ↔ ∃ w, T (x,i) w = true) :
    ∃ k : ℕ → ℕ, Nat.RecursiveIn {infOracle} (fun x => Part.some (k x)) ∧
      ∀ x, Stop P x (k x) ∧ ∀ i < k x, ¬ Stop P x i := by
  obtain ⟨R, hr, he⟩ := stop_piTwo hc ht
  let k := fun x => Nat.find (stop_exists P x)
  have spec (x : ℕ) : Stop P x (k x) ∧ ∀ i < k x, ¬ Stop P x i :=
    ⟨Nat.find_spec (stop_exists P x), fun _ h => Nat.find_min (stop_exists P x) h⟩
  refine ⟨k, ?_, spec⟩
  apply (piTwo_recursiveIn hr).rfind.of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  constructor
  · simp [he, (spec x).1]
  · intro j hj
    simp [he, (spec x).2 j hj]

/-- Sufficiency has no arithmetic realization premise. -/
theorem initial_segments {P : ℕ → ℕ → Prop} {T : ℕ × ℕ → ℕ → Bool}
    (down : ∀ x i j, i ≤ j → P x j → P x i)
    (hc : Computable₂ T) (ht : ∀ x i, P x i ↔ ∃ w, T (x,i) w = true)
    (ho : Nat.RecursiveIn O infOracle) : Compiles O P := by
  obtain ⟨k, hk, hs⟩ := first_stop hc ht
  obtain ⟨make, hm, he⟩ := cut_factory down
  refine ⟨fun x => make (k x), ?_, fun x => he _ _ (hs x).1 (hs x).2⟩
  have h : Nat.RecursiveIn O (fun x => Part.some (k x)) :=
    hk.subst (fun g hg => (Set.mem_singleton_iff.mp hg).symm ▸ ho)
  have post : Nat.RecursiveIn O (fun i => Part.some (encode (make i))) :=
    RecursiveIn.iff_nat.mp (Computable.encode.comp hm).computableIn
  exact (post.comp h).of_eq (fun i => by simp)

/-- The infinitude oracle is beyond every set of oracles each of which
admits a computable approximation agreeing eventually on defined inputs. -/
theorem inf_no_oracle (hO : ∀ g ∈ O, WeakLimit g) : ¬ Nat.RecursiveIn O infOracle := by
  intro h
  obtain ⟨a, ha, he⟩ := relative_limit h hO
  apply Limit.inf_no_limit
  refine ⟨fun c s => decide (a (encode c) s = 0), ?_, fun c => ?_⟩
  · apply Computable₂.mk
    exact Primrec.eq.decide.to_comp.comp
      (ha.comp (Computable.encode.comp fst) snd) (const 0)
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (infOracle_total (encode c))
    obtain ⟨N, hN⟩ := he _ _ hy
    refine ⟨N, fun s hs => ?_⟩
    rw [decide_eq_true_iff, hN s hs, ← infOracle_encode_iff]
    exact ⟨fun h => h ▸ hy, fun h => Part.mem_unique hy h⟩

theorem beyond_halting : ¬ Nat.RecursiveIn {haltOracle} infOracle := by
  apply inf_no_oracle
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  exact haltOracle_limit

theorem normalize_inf {d : ℕ → ℕ} (h : Nat.RecursiveIn O (fun x => Part.some (d x)))
    (e : ∀ x, d x = 0 ↔ Runs.InfDomain (decodeCode x)) : Nat.RecursiveIn O infOracle := by
  let norm (y : ℕ) := (!decide (y = 0)).toNat
  have hn : Computable norm :=
    (Primrec.dom_finite Bool.toNat).to_comp.comp
      (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.id (const 0)))
  have hp : Nat.RecursiveIn O (fun y => Part.some (norm y)) :=
    RecursiveIn.iff_nat.mp hn.computableIn
  apply (hp.comp h).of_eq
  intro x
  by_cases hx : d x = 0
  · simp [norm, infOracle, (e x).mp hx, hx]
  · simp [norm, infOracle, mt (e x).mpr hx, hx]

variable {B n m : ℕ} (M : Numerical.Realization B n m)

/-- Exact criterion for compiling the positive, single-cutoff family, even
on coefficients which give no valid rows. -/
theorem line_degree :
    Compiles O (fun z => Compiler.Line (M.F z)) ↔ Nat.RecursiveIn O infOracle := by
  constructor
  · rintro ⟨compiler, hc, ok⟩
    obtain ⟨_, hd, he⟩ := line_of_inf M compiler ok hc decodeCode
      decodeCode_computable (fun x => Iff.rfl)
    exact normalize_inf hd he
  · intro ho
    obtain ⟨_, ht, he⟩ := line_ce M
    exact initial_segments (line_down M) ht he ho

/-- The more expressive query with unique numerical witnesses has at
least the same compiler cost. Its upper bound is a separate issue. -/
theorem witness_lower (h : Compiles O M.yes) : Nat.RecursiveIn O infOracle := by
  obtain ⟨compiler, hc, ok⟩ := h
  obtain ⟨_, hd, he⟩ := compiler_of_inf M compiler ok hc decodeCode
    decodeCode_computable (fun x => Iff.rfl)
  exact normalize_inf hd he

theorem halting_insufficient :
    ¬ Compiles {haltOracle} (fun z => Compiler.Line (M.F z)) ∧
    ¬ Compiles {haltOracle} M.yes :=
  ⟨fun h => beyond_halting ((line_degree M).mp h),
   fun h => beyond_halting (witness_lower M h)⟩

end FixedQuery.Jump
