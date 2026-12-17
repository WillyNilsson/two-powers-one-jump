import Extensions.Machine
import Extensions.Substitution

/-! Truth-table completeness. Quantify over all total computable rules
on all answer vectors, including the empty vector. -/
namespace Extensions.Tables

open FixedQuery Jump Substitution Tarski Batch
open scoped Classical

def UsesBatch (A : ℕ → Prop) : Prop :=
  ∃ (count : ℕ → ℕ) (ask : ℕ × ℕ → ℕ) (post : ℕ × List Bool → Bool),
    Computable count ∧ Computable ask ∧ Computable post ∧
    ∀ z, A z ↔ post (z,replies ask z (count z)) = true

theorem upper (F : Machine.Family) : UsesBatch (fun z => Machine.language F z 0) := by
  obtain ⟨ask,make,ha,hc,tot,ok⟩ := Machine.menu F
  let val (p : ℕ × List Bool) := ((make p).eval 0).get (tot p.1 p.2 0)
  have hv : Computable val :=
    (Nat.Partrec.Code.eval_part.comp hc (Computable.const 0)).of_eq_tot fun p =>
      Part.get_mem (tot p.1 p.2 0)
  refine ⟨_,ask,_,Rank.size_comp.comp F.countC,ha,
    (Primrec.eq.decide.to_comp.comp hv (Computable.const 0)).cond (Computable.const false) (Computable.const true),?_⟩
  intro z
  let l := replies ask z (Rank.size (F.count z))
  have eq : (make (z,l)).eval 0 = Part.some (val (z,l)) :=
    Part.eq_some_iff.mpr (Part.get_mem (tot z l 0))
  have h := (ok z).spec 0
  rw [eq,Part.mem_some_iff] at h
  change Machine.language F z 0 ↔ cond (decide (val (z,l) = 0)) false true = true
  rw [eq_comm] at h
  simp [h]


private def allP (l : List ℕ) := l.foldr Emit.conj (neg 0)
private def anyP (l : List ℕ) := l.foldr either 0

private theorem all_spec (R : Signature) (l : List ℕ) (x : ℕ) :
    holds R (allP l) x ↔ ∀ z ∈ l, holds R z x := by
  induction l with
  | nil => rw [allP,List.foldr_nil,not_hold,holds]; simp
  | cons a l ih => simp only [allP,List.foldr_cons,conj,List.forall_mem_cons] at ih ⊢; rw [ih]

private theorem any_spec (R : Signature) (l : List ℕ) (x : ℕ) :
    holds R (anyP l) x ↔ ∃ z ∈ l, holds R z x := by
  induction l with
  | nil => rw [anyP,List.foldr_nil,holds]; simp
  | cons a l ih =>
    change holds R (either a (anyP l)) x ↔ _
    rw [or_hold,ih]
    simp

private def vectors (n : ℕ) : List (List Bool) :=
  Nat.rec [[]] (fun _ l => l.map (false :: ·) ++ l.map (true :: ·)) n

private theorem vectors_spec (n : ℕ) (l : List Bool) : l ∈ vectors n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [vectors]
  | succ n ih =>
    change l ∈ (vectors n).map (false :: ·) ++ (vectors n).map (true :: ·) ↔ _
    cases l with
    | nil => simp
    | cons b l => cases b <;> simp [ih]

section
open Primrec

private theorem all_pr : Primrec allP :=
  list_foldr Primrec.id (const _) ((Emit.conj_comp.comp (fst.comp snd) (snd.comp snd)).to₂)

private theorem any_pr : Primrec anyP :=
  list_foldr Primrec.id (const _) ((either_pr.comp (fst.comp snd) (snd.comp snd)).to₂)

private theorem vectors_pr : Primrec vectors := by
  have prepend (b : Bool) : Primrec (fun l : List (List Bool) => l.map (b :: ·)) :=
    list_map Primrec.id (list_cons.comp (const b) snd).to₂
  exact nat_rec' Primrec.id (const [[]]) (list_append.comp
    ((prepend false).comp (snd.comp snd)) ((prepend true).comp (snd.comp snd))).to₂

end

open Computable

private theorem mapC {Y : Type} [Primcodable Y] (y : Y) {l : ℕ → List Y} {f : ℕ → Y → ℕ}
    (hl : Computable l) (hf : Computable₂ f) : Computable (fun z => (l z).map (f z)) := by
  have get : Computable₂ (fun z i => f z ((l z).getD i y)) :=
    hf.comp fst ((Primrec.list_getD y).to_comp.comp (hl.comp fst) snd)
  apply (tab_comp (list_length.comp hl) get).of_eq
  intro z
  apply List.ext_getElem (by simp [tab])
  intro i hi hj
  have h : i < (l z).length := by simpa using hj
  simp [tab,List.getD,h]

private def clause (g : ℕ → ℕ) (ask : ℕ × ℕ → ℕ) (p : ℕ × List Bool) :=
  allP (tab p.2.length fun i =>
    let a := g (ask (p.1,i))
    cond (p.2.getD i false) a (neg a))

private theorem clause_comp {g : ℕ → ℕ} {ask : ℕ × ℕ → ℕ}
    (hg : Computable g) (ha : Computable ask) : Computable (clause g ask) := by
  have a : Computable (fun p : (ℕ × List Bool) × ℕ => g (ask (p.1.1,p.2))) :=
    hg.comp (ha.comp ((fst.comp fst).pair snd))
  exact all_pr.to_comp.comp (tab_comp (list_length.comp snd)
    (((Primrec.list_getD false).to_comp.comp (snd.comp fst) snd).cond a (neg_pr.to_comp.comp a)).to₂)

private theorem clause_spec {R : Signature} {g : ℕ → ℕ} (e : ∀ z x, holds R (g z) x ↔ halts z)
    (ask : ℕ × ℕ → ℕ) (z x : ℕ) (l : List Bool) :
    holds R (clause g ask (z,l)) x ↔ l = replies ask z l.length := by
  simp only [clause,all_spec,tab,List.forall_mem_map,List.mem_range]
  have bit (i : ℕ) (hi : i < l.length) :
      holds R (cond (l.getD i false) (g (ask (z,i))) (neg (g (ask (z,i))))) x ↔
      l[i] = decide (halts (ask (z,i))) := by
    simp only [List.getD, List.getElem?_eq_getElem hi,Option.getD_some]
    cases l[i] <;> simp [e,not_hold]
  constructor
  · intro h
    apply List.ext_getElem (by simp [replies,tab])
    intro i hi _
    simpa [replies,tab] using (bit i hi).mp (h i hi)
  · intro h i hi
    apply (bit i hi).mpr
    have := congrArg (·[i]?) h
    simpa only [List.getElem?_eq_getElem hi,replies,tab_get _ hi,Option.some.injEq] using this

/-- A reduction of halting automatically suffices for all truth tables.
Every output has the intended truth value on every assignment. -/
theorem complete {R : Signature} {g : ℕ → ℕ} (hg : Computable g)
    (e : ∀ z x, holds R (g z) x ↔ halts z) {A : ℕ → Prop} (h : UsesBatch A) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ z x, holds R (f z) x ↔ A z := by
  obtain ⟨count,ask,post,hn,ha,hp,ok⟩ := h
  let f (z : ℕ) (l : List Bool) := cond (post (z,l)) (clause g ask (z,l)) 0
  have hf : Computable₂ f := (hp.cond (clause_comp hg ha) (const 0)).to₂
  refine ⟨_,any_pr.to_comp.comp (mapC [] (vectors_pr.to_comp.comp hn) hf),?_⟩
  intro z x
  have row (l : List Bool) (hl : l ∈ vectors (count z)) :
      holds R (f z l) x ↔ post (z,l) = true ∧ l = replies ask z (count z) := by
    have len := (vectors_spec _ _).mp hl
    have no : ¬holds R 0 x := by rw [holds]; simp
    cases hp' : post (z,l) <;> simp [f,hp',clause_spec e,len,no]
  rw [any_spec,ok]
  constructor
  · rintro ⟨w,hw,yes⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hw
    obtain ⟨yes',rfl⟩ := (row l hl).mp yes
    exact yes'
  · intro yes
    have hm : replies ask z (count z) ∈ vectors (count z) := by simp [vectors_spec,replies,tab]
    exact ⟨_,List.mem_map_of_mem hm,(row _ hm).mpr ⟨yes,rfl⟩⟩

end Extensions.Tables
