import FixedQuery.Jump

/-!
# Finding an ordinary program satisfying a system of semantic equations

A candidate c must be total. Its zero outputs must be exactly the domain
of the partial recursive checker F with c substituted. The tests below
compare halting computations, so the complete condition is Π₂ even when
the checker calls c. The mathematical hypotheses of existence and
semantic soundness are separate from this search.
-/

namespace FixedQuery.Tarski

open Nat.Partrec (Code)
open Computable Jump
open Encodable (encode)
open scoped Classical

variable {F : ℕ → Code → ℕ →. ℕ} {P : ℕ → ℕ → Prop} {O : Set (ℕ →. ℕ)}

def good (F : ℕ → Code → ℕ →. ℕ) (z : ℕ) (c : Code) : Prop :=
  (∀ x, (c.eval x).Dom) ∧ ∀ x, 0 ∈ c.eval x ↔ (F z c x).Dom

/-- At input x the challenger chooses a time s. The reply must exhibit a
halting run of c. On zero it must exhibit a halting run of d as well.
On nonzero it must show that d has not halted by s. -/
private def check (c d : Code) (x s t u : ℕ) : Bool :=
  let v := Code.evaln t c x
  v.isSome && cond (decide (v = some 0)) (Code.evaln u d x).isSome
    (!(Code.evaln s d x).isSome)

private theorem check_iff (c d : Code) (x : ℕ) :
    (∀ s, ∃ t u, check c d x s t u = true) ↔
      (c.eval x).Dom ∧ (0 ∈ c.eval x ↔ (d.eval x).Dom) := by
  constructor
  · intro h
    obtain ⟨t,u,h₀⟩ := h 0
    rw [check,Bool.and_eq_true] at h₀
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp h₀.1
    have hc : y ∈ c.eval x := Code.evaln_sound hy
    refine ⟨Part.dom_iff_mem.mpr ⟨y,hc⟩,?_,?_⟩
    · intro hz
      have he := Part.mem_unique hc hz
      subst y
      have hs : (Code.evaln u d x).isSome = true := by simpa [hy] using h₀.2
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
      exact Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound hv⟩
    · intro hd
      obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hd
      obtain ⟨s,hs⟩ := Code.evaln_complete.mp hv
      obtain ⟨t',u',he⟩ := h s
      by_cases hz : Code.evaln t' c x = some 0
      · exact Code.evaln_sound hz
      · change Code.evaln s d x = some v at hs
        simp [check,hz,hs] at he
  · rintro ⟨hc,he⟩ s
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hc
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp hy
    change Code.evaln t c x = some y at ht
    by_cases hz : y = 0
    · subst y
      obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (he.mp hy)
      obtain ⟨u,hu⟩ := Code.evaln_complete.mp hv
      change Code.evaln u d x = some v at hu
      exact ⟨t,u,by simp [check,ht,hu]⟩
    · have hnone : Code.evaln s d x = none := by
        cases hh : Code.evaln s d x with
        | none => rfl
        | some v =>
          have hd := Part.dom_iff_mem.mpr ⟨v,Code.evaln_sound hh⟩
          exact (hz (Part.mem_unique hy (he.mpr hd))).elim
      exact ⟨t,0,by simp [check,ht,hz,hnone]⟩

private def matrix (make : ℕ × Code → Code) (p : ℕ × ℕ) (w : ℕ) : Bool :=
  let c := decodeCode p.1.unpair.2
  check c (make (p.1.unpair.1,c)) p.2.unpair.1 p.2.unpair.2 w.unpair.1 w.unpair.2

private theorem matrix_comp {make : ℕ × Code → Code} (hm : Computable make) :
    Computable₂ (matrix make) := by
  apply Computable₂.mk
  have ha : Computable fun v : (ℕ × ℕ) × ℕ => v.1.1.unpair := unpair.comp (fst.comp fst)
  have hb : Computable fun v : (ℕ × ℕ) × ℕ => v.1.2.unpair := unpair.comp (snd.comp fst)
  have hw : Computable fun v : (ℕ × ℕ) × ℕ => v.2.unpair := unpair.comp snd
  have hc := decodeCode_computable.comp (snd.comp ha)
  have hd := hm.comp ((fst.comp ha).pair hc)
  have hx := fst.comp hb
  have eval := Code.primrec_evaln.to_comp
  have cand := eval.comp (((fst.comp hw).pair hc).pair hx)
  have test := eval.comp (((snd.comp hw).pair hd).pair hx)
  have trial := eval.comp (((snd.comp hb).pair hd).pair hx)
  have hits : Computable (fun p : Option ℕ => p.isSome) := Primrec.option_isSome.to_comp
  exact Primrec.and.to_comp.comp (hits.comp cand)
    ((Primrec.eq.decide.to_comp.comp cand (const (some 0))).cond
      (hits.comp test) (Primrec.not.to_comp.comp (hits.comp trial)))

theorem good_piTwo (hc : Partrec (fun p : ℕ × Code × ℕ => F p.1 p.2.1 p.2.2)) :
    ∃ R : ℕ × ℕ → ℕ → Bool, Computable₂ R ∧ ∀ z k,
      (∀ i, ∃ t, R (Nat.pair z k,i) t = true) ↔ good F z (decodeCode k) := by
  have hf : Partrec₂ (fun p : ℕ × Code => F p.1 p.2) :=
    hc.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  obtain ⟨make,hm,he⟩ := Runs.specialize_program hf
  refine ⟨matrix make,matrix_comp hm,fun z k => ?_⟩
  let c := decodeCode k
  let d := make (z,c)
  have hd (x : ℕ) : d.eval x = F z c x := he (z,c) x
  constructor
  · intro h
    have spec (x : ℕ) : (c.eval x).Dom ∧ (0 ∈ c.eval x ↔ (F z c x).Dom) := by
      rw [← hd,← check_iff]
      intro s
      obtain ⟨w,hw⟩ := h (Nat.pair x s)
      refine ⟨w.unpair.1,w.unpair.2,?_⟩
      simpa only [matrix,Nat.unpair_pair,c,d] using hw
    exact ⟨fun x => (spec x).1,fun x => (spec x).2⟩
  · rintro ⟨ht,hs⟩ i
    have h := (check_iff c d i.unpair.1).mpr
      ⟨ht _,by rw [hd]; exact hs _⟩ i.unpair.2
    obtain ⟨t,u,hu⟩ := h
    exact ⟨Nat.pair t u,by simpa only [matrix,Nat.unpair_pair,c,d] using hu⟩

/-- If a total, sound solution to the equations exists for every parameter,
the infinitude oracle suffices to select ordinary decision programs. -/
theorem compile (hc : Partrec (fun p : ℕ × Code × ℕ => F p.1 p.2.1 p.2.2))
    (ex : ∀ z, ∃ c, good F z c)
    (sound : ∀ z c, good F z c → Compiler.Decides c (P z))
    (hO : Nat.RecursiveIn O infOracle) : Compiles O P := by
  obtain ⟨R,hr,he⟩ := good_piTwo hc
  have found (z : ℕ) : ∃ k, good F z (decodeCode k) := by
    obtain ⟨c,hc⟩ := ex z
    exact ⟨encode c,by rwa [decodeCode_encode]⟩
  let k := fun z => Nat.find (found z)
  have spec (z : ℕ) : good F z (decodeCode (k z)) := Nat.find_spec (found z)
  have least : Nat.RecursiveIn {infOracle} (fun z => Part.some (k z)) := by
    apply (piTwo_recursiveIn hr).rfind.of_eq_tot
    intro z
    apply Nat.mem_rfind.mpr
    constructor
    · simp [he,spec]
    · intro i hi
      have hn : ¬good F z (decodeCode i) := Nat.find_min (found z) hi
      simp [he,hn]
  have low : Nat.RecursiveIn O (fun z => Part.some (k z)) :=
    least.subst (fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸ hO)
  have post : Nat.RecursiveIn O (fun i => Part.some (encode (decodeCode i))) :=
    RecursiveIn.iff_nat.mp (Computable.encode.comp decodeCode_computable).computableIn
  exact ⟨fun z => decodeCode (k z), (post.comp low).of_eq (fun _ => by simp),
    fun z => sound z _ (spec z)⟩

private def flip (n : ℕ) := 1 - n

/-- A program resolving all earlier negated rows also decides the current
positive row after fixing the first input and interchanging the answers. -/
theorem specialize (hc : Compiles O
    (fun z x => ¬ (x.unpair.1 ≤ z ∧ P x.unpair.1 x.unpair.2))) : Compiles O P := by
  obtain ⟨d,hd,ok⟩ := hc
  let run (p : ℕ × Code) (x : ℕ) := (p.2.eval (Nat.pair p.1 x)).map flip
  have hf : Computable flip := Primrec.nat_sub.to_comp.comp (const 1) Computable.id
  have hr : Partrec₂ run := by
    have h : Partrec (fun p : (ℕ × Code) × ℕ => p.1.2.eval (Nat.pair p.1.1 p.2)) :=
      Code.eval_part.comp (snd.comp fst) (Primrec₂.natPair.to_comp.comp (fst.comp fst) snd)
    exact h.map (hf.comp snd).to₂
  obtain ⟨make,hm,he⟩ := Runs.specialize_program hr
  refine ⟨fun z => make (z,d z),?_,fun z => ?_⟩
  · have post : Computable (fun x : ℕ => encode (make (x.unpair.1, decodeCode x.unpair.2))) :=
      Computable.encode.comp (hm.comp
        ((fst.comp unpair).pair (decodeCode_computable.comp (snd.comp unpair))))
    have e : Nat.RecursiveIn O (fun x => Part.some
        (encode (make (x.unpair.1, decodeCode x.unpair.2)))) :=
      RecursiveIn.iff_nat.mp post.computableIn
    have self : Nat.RecursiveIn O (fun x => Part.some x) :=
      RecursiveIn.iff_nat.mp Computable.id.computableIn
    have duo : Nat.RecursiveIn O (fun x => Part.some (Nat.pair x (encode (d x)))) :=
      (self.pair hd).of_eq (fun _ => by simp [Seq.seq])
    apply (e.comp duo).of_eq
    intro x
    simp [Nat.unpair_pair]
  · have get (x : ℕ) : ∃ y, (make (z,d z)).eval x = Part.some (flip y) ∧ (y = 0 ↔ P z x) := by
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((ok z).total (Nat.pair z x))
      have h := (ok z).spec (Nat.pair z x)
      rw [Part.eq_some_iff.mpr hy] at h
      refine ⟨y,?_,?_⟩
      · rw [he]
        simp [run,Part.eq_some_iff.mpr hy]
      · simpa [Nat.unpair_pair,Part.mem_some_iff,eq_comm] using h
    constructor
    · intro x
      obtain ⟨y,hy,_⟩ := get x
      rw [hy]
      trivial
    · intro x
      obtain ⟨y,hy,hp⟩ := get x
      rw [hy,Part.mem_some_iff,← hp,flip]
      omega

end FixedQuery.Tarski
