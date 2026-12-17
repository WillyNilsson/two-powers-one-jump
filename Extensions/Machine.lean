import Extensions.Rank
import FixedQuery.Jump

/-! A compiler for varying deterministic Muller machines. A finite input
prefix is summarized by its state and its position in the common word. -/
namespace Extensions.Machine

open FixedQuery Jump Runs Computable Returns Batch Rank
open Nat.Partrec (Code)
open scoped Classical

structure Family where
  count : ℕ → ℕ
  step : ℕ × ℕ → ℕ → ℕ
  start : ℕ × ℕ → Start ℕ
  verdict : ℕ × List Bool → Bool
  countC : Computable count
  stepC : Computable₂ step
  startC : Computable start
  verdictC : Computable verdict
  closed : ∀ z, Closed (machineAt step z) (count z)
  returns : ∀ z, Repeats (machineAt step z) (count z)
  legal : ∀ z x, (start (z,x)).2 < count z

variable (A : Family)

noncomputable def accept (z : ℕ) (s : ℕ → Prop) : Bool :=
  A.verdict (z,tab (A.count z) (fun q => decide (s q)))

def language (z x : ℕ) : Prop :=
  answer (machineAt A.step z) (accept A z) (A.start (z,x)) = true

private def table (z : ℕ) (l : List Bool) : Table ℕ :=
  tab (A.count z) (fun p => ((0,p),A.verdict (z,row (A.count z) l p)))

private theorem table_comp : Computable₂ (table A) := by
  apply Computable₂.mk
  apply tab_comp (A.countC.comp fst)
  apply Computable₂.mk
  exact ((const 0).pair snd).pair (A.verdictC.comp ((fst.comp fst).pair
    (row_comp (A.countC.comp (fst.comp fst)) (snd.comp fst) snd)))

private theorem terminates (z x : ℕ) (l : List Bool) :
    (tableEval (machineAt A.step z) (table A z l) (A.start (z,x))).Dom := by
  obtain ⟨u,hu,merge⟩ := synchronize (A.closed z) (A.returns z) (A.start (z,x)).1
  obtain ⟨a,ha,e⟩ := merge _ (A.legal z x)
  have meet : Meet (machineAt A.step z) (A.start (z,x)) (0,a) u := ⟨hu,Nat.zero_le _,e⟩
  apply Nat.rfindOpt_dom.mpr
  refine ⟨Nat.pair u a,(A.verdict (z,row (A.count z) l a)).toNat,?_⟩
  rw [tryEntry,Nat.unpair_pair,table,tab_get _ ha]
  simp [meet]

private theorem correct (z x : ℕ) (l : List Bool) (good : ∀ p < A.count z,
    row (A.count z) l p =
      tab (A.count z) (fun q => decide (recurrent (path (machineAt A.step z) p) q))) :
    tableEval (machineAt A.step z) (table A z l) (A.start (z,x)) =
      Part.some (answer (machineAt A.step z) (accept A z) (A.start (z,x))).toNat := by
  have mem := Part.get_mem (terminates A z x l)
  obtain ⟨c,hc⟩ := Nat.rfindOpt_spec mem
  rw [tryEntry,Option.mem_def,Option.bind_eq_some_iff] at hc
  obtain ⟨d,hd,hb⟩ := hc
  have hm : d ∈ table A z l := List.mem_of_getElem? hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  split at hb
  · rename_i h
    have merge : Merge (machineAt A.step z) (A.start (z,x)) (0,p) := ⟨_,h⟩
    rw [answer,merge.recurrent_eq]
    rw [← Option.some.inj hb] at mem
    rw [good p (List.mem_range.mp hp)] at mem
    exact Part.eq_some_iff.mpr mem
  · contradiction

/-- All syntactically possible replies generate total ordinary programs.
Only the replies to the indicated batch are needed for correctness. -/
theorem menu :
    ∃ (ask : ℕ × ℕ → ℕ) (make : ℕ × List Bool → Code),
      Computable ask ∧ Computable make ∧
      (∀ z l x, ((make (z,l)).eval x).Dom) ∧
      ∀ z, Compiler.Decides (make (z,Batch.replies ask z (size (A.count z)))) (language A z) := by
  obtain ⟨ask,ha,h⟩ := batch A.stepC A.countC A.closed A.returns
  let f (p : ℕ × List Bool) (x : ℕ) :=
    tableEval (machineAt A.step p.1) (table A p.1 p.2) (A.start (p.1,x))
  have hf : Partrec₂ f := by
    let trial (v : (ℕ × List Bool) × ℕ) :=
      tryEntry (machineAt A.step v.1.1) (table A v.1.1 v.1.2) (A.start (v.1.1,v.2))
    have ht : Computable₂ trial :=
      tryEntry_family A.stepC (fst.comp (fst.comp fst))
        ((table_comp A).comp (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst)))
        (A.startC.comp ((fst.comp (fst.comp fst)).pair (snd.comp fst))) snd
    exact Partrec.rfindOpt ht
  obtain ⟨make,hc,he⟩ := specialize_program hf
  have total (z l x) : ((make (z,l)).eval x).Dom := by
    rw [he]
    exact terminates A z x l
  refine ⟨ask,make,ha,hc,total,fun z => ⟨total z _,fun x => ?_⟩⟩
  rw [he]
  unfold f language
  rw [correct A z x _ (h z),Part.mem_some_iff]
  cases answer (machineAt A.step z) (accept A z) (A.start (z,x)) <;> decide

theorem compiler (O : Set (ℕ →. ℕ)) (ho : Nat.RecursiveIn O haltOracle) :
    Compiles O (language A) := by
  obtain ⟨ask,make,ha,hc,_,ok⟩ := menu A
  exact ⟨_,evaluate ha (size_comp.comp A.countC) ho (Computable.encode.comp hc),ok⟩

theorem truth (O : Set (ℕ →. ℕ)) (ho : Nat.RecursiveIn O haltOracle) :
    Nat.RecursiveIn O (fun z => Part.some (if language A z 0 then 0 else 1)) := by
  obtain ⟨ask,make,ha,hc,total,ok⟩ := menu A
  let val (p : ℕ × List Bool) := ((make p).eval 0).get (total p.1 p.2 0)
  have hv : Computable val :=
    (Code.eval_part.comp hc (const 0)).of_eq_tot fun p => Part.get_mem (total p.1 p.2 0)
  have flip := Primrec.nat_sub.to_comp.comp (const 1) hv
  apply (evaluate ha (size_comp.comp A.countC) ho flip).of_eq
  intro z
  let l := Batch.replies ask z (size (A.count z))
  have eq : (make (z,l)).eval 0 = Part.some (val (z,l)) :=
    Part.eq_some_iff.mpr (Part.get_mem (total z l 0))
  have h := (ok z).spec 0
  rw [eq,Part.mem_some_iff] at h
  change Part.some (1 - val (z,l)) = _
  split
  · rename_i yes
    have ne : 0 ≠ val (z,l) := fun e => h.mp e yes
    rw [Nat.sub_eq_zero_of_le (by omega)]
  · rename_i no
    rw [← h.mpr no]

end Extensions.Machine
