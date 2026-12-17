import FixedQuery.Local
import FixedQuery.Runs

/-!
# Effectivity of projection (Lemma 2.2)

A point assignment is computable when each coordinate is computable.
This works for any type of variable names, without coding arbitrary
function spaces. The only unbounded input-dependent list processed by
a single projection is the list of entries of a computable block.
-/

namespace FixedQuery.Local

open Computable

variable {I V X : Type} [Primcodable I] [Primcodable X] {B : Blocks I}

/-- Static iteration requires no coding of the entries. -/
private theorem computable_all (s : List V) (f : X → V → Bool)
    (h : ∀ a ∈ s, Computable (fun x => f x a)) :
    Computable (fun x => s.all (f x)) := by
  induction s with
  | nil => exact const true
  | cons a t ih =>
    simp only [List.all_cons]
    exact Primrec.and.to_comp.comp (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- Search a computable finite list with a computable test. -/
private theorem computable_any {s : X → List Nat} {f : X → Nat → Bool}
    (hs : Computable s) (hf : Computable₂ f) :
    Computable (fun x => (s x).any (f x)) := by
  let step (x : X) (p : Nat × Bool) := p.2 || f x ((s x).getD p.1 0)
  have hc : Computable₂ step :=
    Primrec.or.to_comp.comp (snd.comp snd)
      (hf.comp fst ((Primrec.list_getD 0).to_comp.comp (hs.comp fst) (fst.comp snd)))
  refine (nat_rec (list_length.comp hs) (const false) hc).of_eq fun x => ?_
  have h (n : Nat) (hn : n ≤ (s x).length) :
      Nat.rec (motive := fun _ => Bool) false (fun k a => step x (k, a)) n =
        ((s x).take n).any (f x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ht : n < (s x).length := hn
      rw [List.take_succ_eq_append_getElem ht]
      simp only [step, ih (Nat.le_of_lt ht), List.any_append]
      simp [List.getD_eq_getElem?_getD, ht]
  simpa using h _ (Nat.le_refl _)

private theorem computable_near {k l : X → Nat} (hk : Computable k) (hl : Computable l)
    (r : Nat) : Computable (fun x => decide (Near r (k x) (l x))) := by
  have ha := Primrec.nat_le.decide.to_comp.comp hk (Primrec.nat_add.to_comp.comp hl (const r))
  have hb := Primrec.nat_le.decide.to_comp.comp hl (Primrec.nat_add.to_comp.comp hk (const r))
  exact (Primrec.and.to_comp.comp ha hb).of_eq (by
    intro x
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq]
    rfl)

def Assignment (ρ : X → V → Point) : Prop :=
  ∀ a, Computable (fun x => (ρ x a).block) ∧ Computable (fun x => (ρ x a).index)

theorem Assignment.comp {Y : Type} [Primcodable Y] {ρ : X → V → Point}
    (h : Assignment ρ) {g : Y → X} (hg : Computable g) :
    Assignment (fun y => ρ (g y)) :=
  fun a => ⟨(h a).1.comp hg, (h a).2.comp hg⟩

theorem Assignment.push {ρ : X → V → Point} (h : Assignment ρ) {k n : X → Nat}
    (hk : Computable k) (hn : Computable n) :
    Assignment (fun x => Local.push ⟨k x, n x⟩ (ρ x)) := by
  rintro (_ | a)
  · exact ⟨hk, hn⟩
  · exact h a

/-- Atom evaluation along every computable family of assignments. -/
def Atom.Effective (a : Atom B V) : Prop :=
  ∀ {Y : Type} [Primcodable Y] {i : Y → I} {ρ : Y → V → Point},
    Computable i → Assignment ρ → Computable (fun x => a.test (i x) (ρ x))

def GoodLits (L : List (Lit B V)) : Prop := ∀ a ∈ L, a.atom.Effective

theorem Lit.lower_effective (a : Lit B (Option V)) (h : none ∉ a.atom.vars)
    (ha : a.atom.Effective) : (a.lower h).atom.Effective := by
  intro Y _ i ρ hi hρ
  exact ha hi (hρ.push (const 0) (const 0))

theorem Inner.search_computable {L : Inner B V} (hL : GoodLits L)
    (hc : Computable₂ B.cells) (r : Nat) {i : X → I} {k : X → Nat} {ρ : X → V → Point}
    (hi : Computable i) (hk : Computable k) (hρ : Assignment ρ) :
    Computable (fun x => L.search r (i x) (k x) (ρ x)) := by
  unfold search
  refine Primrec.and.to_comp.comp ?_ (computable_any (hc.comp hi hk) ?_)
  · exact computable_all (support L) _ fun a _ => computable_near hk (hρ a).1 r
  · apply Computable₂.mk
    apply computable_all L
    intro a ha
    have ht := hL a ha (hi.comp (fst : Computable (@Prod.fst X Nat)))
      ((hρ.comp fst).push (hk.comp fst) snd)
    exact Primrec.eq.decide.to_comp.comp ht (const a.want)

theorem Offset.target_computable {r : Nat} (o : Offset r)
    {k : X → Nat} (hk : Computable k) :
    Computable (fun x => o.target (k x)) := by
  unfold target
  by_cases h : o.forward = true
  · simp only [h, if_true]
    exact Primrec.nat_add.to_comp.comp hk (const o.steps.val)
  · simp only [if_neg h]
    exact Primrec.nat_sub.to_comp.comp hk (const o.steps.val)

theorem Inner.project_effective {L : Inner B V} (hL : GoodLits L)
    (hc : Computable₂ B.cells) (r : Nat) (a : V) (ha : a ∈ support L) (o : Offset r) :
    (L.project r a ha o).Effective := by
  intro Y _ i ρ hi hρ
  exact search_computable hL hc r hi (o.target_computable (hρ a).1) hρ

theorem Inner.color_computable {L : Inner B V} (hL : GoodLits L)
    (hc : Computable₂ B.cells) (r : Nat) (h : support L = []) :
    Computable₂ (L.color r h).bit := by
  apply Computable₂.mk
  exact search_computable hL hc r fst snd
    (ρ := fun _ _ => Lit.dummy) (fun _ => ⟨const 0, const 0⟩)

/-! ## Propagating the computation hypotheses through the compiler -/

def Word.Effective {V : Type} : Test B V → Prop
  | .top | .le _ _ => True
  | .bit c _ => Computable₂ c.bit
  | .neg p => p.Effective
  | .conj p q => p.Effective ∧ q.Effective
  | .ex p => p.Effective

theorem Word.effective_leAdd (a b : V) (r : Nat) :
    (leAdd a b r : Test B V).Effective := by
  induction r generalizing V with
  | zero => trivial
  | succ r ih => exact ⟨trivial, ih none (some b)⟩

theorem Word.effective_exactAdd (a b : V) (r : Nat) :
    (exactAdd a b r : Test B V).Effective := by
  cases r with
  | zero => exact ⟨trivial, trivial⟩
  | succ r => exact ⟨effective_leAdd _ _ _, effective_leAdd _ _ _⟩

theorem Word.effective_close (r : Nat) (s : List V) :
    (close r s : Test B (Option V)).Effective := by
  induction s with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨effective_leAdd _ _ _, effective_leAdd _ _ _⟩, ih⟩

theorem Offset.effective_guard {r : Nat} (o : Offset r) (a : V) :
    (o.guard a : Test B (Option V)).Effective := by
  unfold guard
  split <;> exact Word.effective_exactAdd _ _ _

def Clause.Effective (c : Clause B V) : Prop := c.word.Effective ∧ GoodLits c.lits

def DNF.Effective (d : DNF B V) : Prop := ∀ c ∈ d, c.Effective

theorem DNF.effective_conj {d e : DNF B V} (hd : Effective d) (he : Effective e) :
    Effective (conj d e) := by
  intro c hc
  obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
  obtain ⟨wu, au⟩ := hd u hu
  obtain ⟨wv, av⟩ := he v hv
  refine ⟨⟨wu, wv⟩, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact au a h
  · exact av a h

theorem DNF.effective_reject {c : Clause B V} (h : c.Effective) :
    Effective (reject c) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨h.1, by simp [GoodLits]⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    refine ⟨trivial, ?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact h.2 a ha

theorem DNF.effective_neg {d : DNF B V} (hd : Effective d) : Effective (neg d) := by
  induction d with
  | nil => simp [neg, Effective, Clause.Effective, Word.Effective, GoodLits]
  | cons c t ih =>
    rw [neg]
    exact effective_conj (effective_reject (hd c (by simp)))
      (ih fun a ha => hd a (List.mem_cons_of_mem _ ha))

def Branch.Effective (d : Branch B V) : Prop :=
  d.word.Effective ∧ GoodLits d.outside ∧ GoodLits d.inside

theorem good_cons {a : Lit B V} {s : List (Lit B V)} (ha : a.atom.Effective)
    (hs : GoodLits s) : GoodLits (a :: s) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hs b hb

theorem Branch.effective_extend {d : Branch B V} (hd : d.Effective) (r : Nat)
    {a : Lit B (Option V)} (ha : a.atom.Effective) :
    ∀ e ∈ d.extend r a, e.Effective := by
  intro e he
  unfold extend at he
  dsimp only at he
  split at he
  next =>
    split at he
    · obtain rfl := List.mem_singleton.mp he
      exact ⟨hd.1, hd.2.1, good_cons ha hd.2.2⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hd.1, hd.2.1, good_cons ha hd.2.2⟩
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨⟨Word.effective_close _ _, hd.1⟩, hd.2⟩
  next h =>
    obtain rfl := List.mem_singleton.mp he
    exact ⟨hd.1, good_cons (a.lower_effective h ha) hd.2.1, hd.2.2⟩

theorem Branch.effective_splitAll {w : Test B (Option V)} (hw : w.Effective) (r : Nat)
    {L : Inner B V} (h : GoodLits L) : ∀ d ∈ splitAll w r L, d.Effective := by
  induction L with
  | nil => simp [splitAll, Effective, GoodLits, hw]
  | cons a t ih =>
    intro d hd
    obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
    have hg := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) e he
    exact effective_extend hg r (h a (by simp)) d hd

theorem Branch.effective_project {d : Branch B V} (hd : d.Effective)
    (hc : Computable₂ B.cells) (r : Nat) : DNF.Effective (d.project r) := by
  unfold project
  split
  next h =>
    intro c he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨hd.1, Inner.color_computable hd.2.2 hc r h⟩, hd.2.1⟩
  next a _ h =>
    intro c he
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp he
    exact ⟨⟨hd.1, o.effective_guard a⟩,
      good_cons (Inner.project_effective hd.2.2 hc r a (by simp [h]) o) hd.2.1⟩

theorem DNF.effective_project {d : DNF B (Option V)} (hd : Effective d)
    (hc : Computable₂ B.cells) : Effective (project d) := by
  intro c he
  obtain ⟨e, he, hc'⟩ := List.mem_flatMap.mp he
  obtain ⟨w, a⟩ := hd e he
  unfold Clause.project at hc'
  obtain ⟨f, hf, he'⟩ := List.mem_flatMap.mp hc'
  exact Branch.effective_project (Branch.effective_splitAll w _ a f hf) hc _ c he'

def Formula.Effective {V : Type} : Formula B V → Prop
  | .atom a => a.Effective
  | .word w => w.Effective
  | .neg p => p.Effective
  | .conj p q => p.Effective ∧ q.Effective
  | .ex p => p.Effective

theorem Formula.effective_normalize {p : Formula B V} (hp : p.Effective)
    (hc : Computable₂ B.cells) : DNF.Effective p.normalize := by
  induction p with
  | word w =>
    simp [Effective] at hp
    simp [normalize, DNF.Effective, Clause.Effective, GoodLits, hp]
  | atom a =>
    simp [Effective] at hp
    simp [normalize, DNF.Effective, Clause.Effective, GoodLits, Word.Effective, hp]
  | neg _ ih => exact DNF.effective_neg (ih hp)
  | conj _ _ ih jh => exact DNF.effective_conj (ih hp.1) (jh hp.2)
  | ex _ ih => exact DNF.effective_project (ih hp) hc

theorem DNF.effective_sentence {d : DNF B Empty} (hd : Effective d) :
    (sentence d).Effective := by
  induction d with
  | nil => trivial
  | cons c t ih =>
    exact ⟨(hd c (by simp)).1, ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))⟩

/-! ## Assembling the computable finite-alphabet word -/

theorem Code.colors_computable {p : Test B V} (hp : p.Effective) :
    ∀ a, Computable₂ ((number p).colors a).bit := by
  induction p with
  | top => exact fun a => Fin.elim0 a
  | le _ _ => exact fun a => Fin.elim0 a
  | bit _ _ => exact fun _ => hp
  | neg _ ih => exact ih hp
  | ex _ ih => exact ih hp
  | conj p q ih jh =>
    rw [number, combine]
    apply Fin.addCases
    · intro a
      simp only [Fin.addCases_left]
      exact ih hp.1 a
    · intro a
      simp only [Fin.addCases_right]
      exact jh hp.2 a

theorem word_computable {p : Formula B Empty} (hp : p.Effective)
    (hc : Computable₂ B.cells) : Computable₂ (compile p).word := by
  have ht := Code.colors_computable (DNF.effective_sentence (Formula.effective_normalize hp hc))
  let f (a : Fin (compile p).size) (x : I × Nat) := (compile p).word x.1 x.2 a
  have hf : ∀ a, Computable (f a) := ht
  apply Computable₂.mk
  refine (Primrec.vector_get'.to_comp.comp (Computable.vector_ofFn hf)).of_eq ?_
  intro x
  funext a
  simp [f]

theorem common_computable {p : Formula B Empty} (hp : p.Effective)
    (hc : Computable₂ B.cells) : Computable (compile p).common :=
  (word_computable hp hc).comp (const B.base) succ

theorem Code.offset_computable (d : Code B V) (hs : Computable B.start) :
    Computable d.offset :=
  Primrec.nat_add.to_comp.comp hs (const (d.height - 1))

/-- The order sentence is fixed. The letters, reference suffix and its
starting position are computable functions on the given input encoding. -/
theorem effective_projection (p : Formula B Empty) (hp : p.Effective)
    (hc : Computable₂ B.cells) (hs : Computable B.start) :
    ∃ (n H : Nat) (q : Word (Fin n) Empty)
      (w : I → Nat → Fin n → Bool) (u : Nat → Fin n → Bool) (offset : I → Nat),
      1 ≤ H ∧ Computable₂ w ∧ Computable u ∧ Computable offset ∧
        (∀ i, p.sat i Empty.elim ↔ q.sat (w i) Empty.elim) ∧
        (∀ i, offset i = B.start i + (H - 1)) ∧
        (∀ i k, w i (H + k) = u (offset i + k)) :=
  ⟨_, _, (compile p).formula, (compile p).word, (compile p).common, (compile p).offset,
    (compile p).one_le_height, word_computable hp hc, common_computable hp hc,
    (compile p).offset_computable hs, compile_correct p, fun _ => rfl, (compile p).tail⟩

/-- The external word-automata step, stated on arbitrary infinite words.
Only an automaton for the one projected sentence is required. -/
def Recognized {n : Nat} (q : Word (Fin n) Empty) : Prop :=
  ∃ (m : Nat) (init : Fin m) (step : (Fin n → Bool) → Fin m → Fin m)
      (accept : (Fin m → Prop) → Bool),
    ∀ w, q.sat w Empty.elim ↔ accept (Runs.recurrent (Runs.state step init w)) = true

/-- An arithmetic query can be represented at a computably chosen stage.
The representation need only be correct at the chosen inputs. All raw
blocks, including those at stage zero, must still be computable. -/
theorem fixed_query_computable (p : Formula B Empty) (hp : p.Effective)
    (hc : Computable₂ B.cells) (hs : Computable B.start)
    (hm : Recognized (compile p).formula) {choose : X → I} (hchoose : Computable choose)
    {P : X → Prop} (hP : ∀ x, P x ↔ p.sat (choose x) Empty.elim) : ComputablePred P := by
  obtain ⟨m, init, step, accept, hm⟩ := hm
  let c := compile p
  have hw : Computable₂ (fun x => c.word (choose x)) :=
    (word_computable hp hc).comp (hchoose.comp fst) snd
  exact Runs.fixed_query_computable accept step init hw (common_computable hp hc)
    (const c.height) (c.offset_computable hs |>.comp hchoose)
    (fun x => c.tail (choose x))
    (fun x => (hP x).trans ((compile_correct p (choose x)).trans (hm _)))

end FixedQuery.Local
