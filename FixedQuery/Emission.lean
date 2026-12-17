import FixedQuery.Family

/-!
# Self-input emission and the trace of Section 8

Program p, on the paired input (e,i), computes the event emitted at
stage i with parameter e. It need only finish the searches for stages
strictly below i. The universal event relation uses e as its own
parameter. This presentation makes the order of emission and search
explicit in the partial recursive functions themselves.
-/

namespace FixedQuery.Emission

open Nat.Partrec (Code)
open Encodable (encode decode)
open Computable First

abbrev Event := Bool × ℕ
abbrev Request := Code × Event

def Emitted (e : Code) (v : Event) : Prop :=
  ∃ i : ℕ, encode v ∈ e.eval (encode (e, i))

/-- The arithmetic interface. A raw row is locally checkable, and its
tag and label are the output of the wire decoder. Exactness and
single-foldness refer to the universal event relation, without assuming
that all stages run or that emitted inputs are increasing. -/
structure Presentation (α : Type) [Primcodable α] where
  system : Code → System α
  label : Code → α → ℕ
  test : Request → α → Bool
  test_comp : Computable₂ test
  anchor_comp : Computable₂ (fun e => (system e).anchor)
  spec : ∀ e v r, test (e, v) r = true ↔
    (system e).valid r ∧ ((system e).tag r, label e r) = v
  hit : ∀ e v, Emitted e v ↔ ∃ r, test (e, v) r = true
  single : ∀ q r t, test q r = true → test q t = true → r = t
  floor : ∀ q r, test q r = true → q.2.2 ≤ (system q.1).anchor r

variable {α : Type} [Primcodable α] (M : Presentation α)

/-- Enumerate raw tuple codes. Failed decodes and failed tests are skipped. -/
def trial (q : Request) (n : ℕ) : Option α :=
  (decode n).bind fun r => cond (M.test q r) (some r) none

def search (q : Request) : Part α := Nat.rfindOpt (trial M q)

theorem search_partrec : Partrec (search M) := by
  apply Partrec.rfindOpt
  apply Computable₂.mk
  unfold trial
  apply (Primrec.decode.to_comp.comp snd).option_bind
  apply Computable₂.mk
  exact (M.test_comp.comp (fst.comp fst) snd).cond (option_some.comp snd) (const none)

theorem search_ready {e : Code} {v : Event} (h : Emitted e v) :
    (search M (e, v)).Dom := by
  obtain ⟨r, hr⟩ := (M.hit e v).mp h
  exact Nat.rfindOpt_dom.mpr ⟨encode r, r, by simp [trial, hr]⟩

theorem search_sound {q : Request} {r : α} (h : r ∈ search M q) : M.test q r = true := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  rw [trial, Option.mem_def, Option.bind_eq_some_iff] at hn
  obtain ⟨t, _, he⟩ := hn
  cases ht : M.test q t with
  | false => simp [ht] at he
  | true =>
    have : t = r := by simpa [ht] using he
    exact this ▸ ht

variable (rule : ℕ → ℕ → Bool) (jump : ℕ → ℕ)

/-- At the beginning of stage i the current search has not yet started. -/
def input (e : Code) (n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some 1)
    (fun i prev => prev.bind fun x =>
      (search M (e, rule i x, x)).map fun r => jump ((M.system e).anchor r)) n

def output (e : Code) (i : ℕ) : Part ℕ :=
  (input M rule jump e i).map fun x => encode (rule i x, x)

def Program (p : Code) : Prop :=
  ∀ (e : Code) (i : ℕ), p.eval (encode (e, i)) = output M rule jump e i

theorem input_partrec (hr : Computable₂ rule) (hj : Computable jump) :
    Partrec₂ (input M rule jump) := by
  let step (z : Code × ℕ) (u : ℕ × ℕ) :=
    (search M (z.1, rule u.1 u.2, u.2)).map fun r => jump ((M.system z.1).anchor r)
  have hc : Partrec₂ step := by
    have hs : Partrec fun t : (Code × ℕ) × (ℕ × ℕ) =>
        search M (t.1.1, rule t.2.1 t.2.2, t.2.2) :=
      (search_partrec M).comp ((fst.comp fst).pair
        ((hr.comp (fst.comp snd) (snd.comp snd)).pair (snd.comp snd)))
    exact hs.map (hj.comp (M.anchor_comp.comp (fst.comp (fst.comp fst)) snd))
  exact Partrec.nat_rec (snd (α := Code) (β := ℕ)) (const 1).partrec hc

theorem output_partrec (hr : Computable₂ rule) (hj : Computable jump) :
    Partrec₂ (output M rule jump) := by
  have h : Partrec fun t : Code × ℕ => input M rule jump t.1 t.2 :=
    input_partrec M rule jump hr hj
  exact h.map (Computable.encode.comp ((hr.comp (snd.comp fst) snd).pair snd))

/-- One code works for all parameters, before the self-input is selected. -/
theorem program_exists (hr : Computable₂ rule) (hj : Computable jump) :
    ∃ p, Program M rule jump p := by
  have h := output_partrec M rule jump hr hj
  unfold Partrec₂ Partrec at h
  obtain ⟨p, hp⟩ := Code.exists_code.mp h
  refine ⟨p, fun e i => ?_⟩
  rw [hp]
  simp [Part.map_id']


section Self

variable {M rule jump} {p : Code} (hp : Program M rule jump p)
include hp

/-- At stage i, the event is already certified by the previous work. -/
theorem emitted_at {i x : ℕ} (hx : x ∈ input M rule jump p i) :
    encode (rule i x, x) ∈ p.eval (encode (p, i)) := by
  rw [hp, output]
  exact (Part.mem_map_iff _).mpr ⟨x, hx, rfl⟩

/-- The noncircular induction. The current row is searched for only
after the stage output has a finite halting computation. -/
theorem terminates (i : ℕ) : ∃ x, x ∈ input M rule jump p i := by
  induction i with
  | zero => exact ⟨1, Part.mem_some _⟩
  | succ i ih =>
    obtain ⟨x, hx⟩ := ih
    have emitted : Emitted p (rule i x, x) := ⟨i, emitted_at hp hx⟩
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp (search_ready M emitted)
    exact ⟨jump ((M.system p).anchor r),
      Part.mem_bind_iff.mpr ⟨x, hx, (Part.mem_map_iff _).mpr ⟨r, hr, rfl⟩⟩⟩

/-- Every event on self-input arises from one of the computed stages.
The statement quantifies over the full event relation of the code. -/
theorem exhaustive {x : ℕ → ℕ} (hx : ∀ i, x i ∈ input M rule jump p i) (v : Event) :
    Emitted p v ↔ ∃ i, (rule i (x i), x i) = v := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Encodable.encode_injective (Part.mem_unique (emitted_at hp (hx i)) hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, emitted_at hp (hx i)⟩

/-- The entire trace, including exhaustiveness and the advance equation,
is derived from the program and the arithmetic interface. -/
theorem trace_of_program (hrule : Computable₂ rule) (hjump : Computable jump)
    (gt : ∀ a, a < jump a) :
    ∃ tr : Trace (M.system p),
      tr.input 0 = 1 ∧
      (∀ i, (M.system p).tag (tr.row i) = rule i (tr.input i)) ∧
      (∀ i, tr.input (i + 1) = jump ((M.system p).anchor (tr.row i))) ∧
      (∀ i, encode (rule i (tr.input i), tr.input i) ∈ p.eval (encode (p, i))) ∧
      Computable tr.input ∧ Computable tr.row := by
  let x (i : ℕ) := (terminates hp i).choose
  have hx (i : ℕ) : x i ∈ input M rule jump p i := (terminates hp i).choose_spec
  let v (i : ℕ) := (rule i (x i), x i)
  have he (i : ℕ) : Emitted p (v i) := ⟨i, emitted_at hp (hx i)⟩
  let row (i : ℕ) := (search M (p, v i)).get (search_ready M (he i))
  have hr (i : ℕ) : row i ∈ search M (p, v i) := Part.get_mem (search_ready M (he i))
  have test (i : ℕ) : M.test (p, v i) (row i) = true := search_sound M (hr i)
  have next (i : ℕ) : x (i + 1) = jump ((M.system p).anchor (row i)) :=
    Part.mem_unique (hx (i + 1))
      (Part.mem_bind_iff.mpr ⟨x i, hx i, (Part.mem_map_iff _).mpr ⟨row i, hr i, rfl⟩⟩)
  have cover (r : α) : (M.system p).valid r ↔ ∃ i, row i = r := by
    constructor
    · intro valid
      let w := ((M.system p).tag r, M.label p r)
      have good : M.test (p, w) r = true := (M.spec p w r).mpr ⟨valid, rfl⟩
      obtain ⟨i, hi⟩ := (exhaustive hp hx w).mp ((M.hit p w).mpr ⟨r, good⟩)
      change v i = w at hi
      rw [← hi] at good
      exact ⟨i, M.single _ _ _ (test i) good⟩
    · rintro ⟨i, rfl⟩
      exact ((M.spec p _ _).mp (test i)).1
  let tr : Trace (M.system p) :=
    ⟨row, x, cover, fun i => M.floor _ _ (test i),
      fun i => (gt _).trans_eq (next i).symm⟩
  refine ⟨tr, Part.mem_unique (hx 0) (Part.mem_some _), ?_, next, fun i => emitted_at hp (hx i),
    ?_, ?_⟩
  · intro i
    exact congrArg Prod.fst ((M.spec p _ _).mp (test i)).2
  · exact ((input_partrec M rule jump hrule hjump).comp (const p) Computable.id).of_eq_tot hx
  · have cx : Computable x :=
      ((input_partrec M rule jump hrule hjump).comp (const p) Computable.id).of_eq_tot hx
    exact ((search_partrec M).comp
      ((const p).pair ((hrule.comp Computable.id cx).pair cx))).of_eq_tot hr

end Self


/-- A finite certificate of an event consists of a stage and a budget
for evaluating the stage program. -/
def certificate (q : Request) (n : ℕ) : Bool :=
  let v := Nat.unpair n
  decide (Code.evaln v.2 q.1 (encode (q.1, v.1)) = some (encode q.2))

private theorem bounded_computable {X : Type} [Primcodable X]
    {e : X → Code} {i k y : X → ℕ} (he : Computable e) (hi : Computable i)
    (hk : Computable k) (hy : Computable y) :
    Computable fun t => decide (Code.evaln (k t) (e t) (i t) = some (y t)) :=
  Primrec.eq.decide.to_comp.comp
    (Code.primrec_evaln.to_comp.comp ((hk.pair he).pair hi)) (option_some.comp hy)

theorem certificate_computable : Computable₂ certificate := by
  apply Computable₂.mk
  have e : Computable fun t : Request × ℕ => t.1.1 := fst.comp fst
  have i : Computable fun t : Request × ℕ => (Nat.unpair t.2).1 := fst.comp (unpair.comp snd)
  have k : Computable fun t : Request × ℕ => (Nat.unpair t.2).2 := snd.comp (unpair.comp snd)
  have inp := Computable.encode.comp (e.pair i)
  have out := Computable.encode.comp (snd.comp (fst (α := Request) (β := ℕ)))
  exact (bounded_computable e inp k out).of_eq fun _ => rfl

theorem emitted_iff (e : Code) (v : Event) :
    Emitted e v ↔ ∃ n, certificate (e, v) n = true := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hi
    exact ⟨Nat.pair i k, by simp only [certificate, Nat.unpair_pair, decide_eq_true_iff]; exact hk⟩
  · rintro ⟨n, hn⟩
    simp only [certificate, decide_eq_true_iff] at hn
    exact ⟨n.unpair.1, Code.evaln_sound hn⟩

theorem emitted_re : REPred fun q : Request => Emitted q.1 q.2 := by
  let test (q : Request) (n : ℕ) := cond (certificate q n) (some 0) none
  have hc : Computable₂ test :=
    Computable.cond certificate_computable (const (some 0)) (const none)
  apply (Partrec.rfindOpt hc).dom_re.of_eq
  intro q
  rw [Nat.rfindOpt_dom, emitted_iff]
  apply exists_congr
  intro n
  unfold test
  cases certificate q n <;> simp

section Growth

private theorem powers : Computable (fun n : ℕ => 2 ^ n) := by
  let step (_ : ℕ) (u : ℕ × ℕ) := u.2 * 2
  have h : Computable₂ step := Primrec.nat_mul.to_comp.comp (snd.comp snd) (const 2)
  apply (Computable.nat_rec Computable.id (const 1) h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ * 2 = 2 ^ (n + 1)
    rw [Nat.pow_succ]
    exact congrArg (· * 2) ih

theorem bits_computable : Computable bits := by
  have ex (n : ℕ) : ∃ k, n < 2 ^ k := ⟨n.size, Nat.lt_size_self n⟩
  have test : ComputablePred fun p : ℕ × ℕ => p.1 < 2 ^ p.2 :=
    (Primrec.nat_lt.decide.to_comp.comp fst (powers.comp snd)).computablePred
  have size : Computable Nat.size := by
    apply (Computable.find (P := fun n k => n < 2 ^ k) test ex).of_eq
    intro n
    exact le_antisymm (Nat.find_min' (ex n) (Nat.lt_size_self n))
      (Nat.size_le.mpr (Nat.find_spec (ex n)))
  exact Primrec.nat_max.to_comp.comp (const 1) size

variable {f : ℕ → ℕ}

theorem advance_computable (hf : Computable f) : Computable (advance f) := by
  let step (_ : ℕ) (u : ℕ × ℕ) := max u.2 (f (bits (u.1 + 1)))
  have h : Computable₂ step := Primrec.nat_max.to_comp.comp (snd.comp snd)
    (hf.comp (bits_computable.comp (succ.comp (fst.comp snd))))
  have hp : Computable (peak f) := by
    apply (Computable.nat_rec Computable.id (const (f (bits 0))) h).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change max _ _ = peak f (n + 1)
      rw [peak]
      exact congrArg (fun z => max z (f (bits (n+1)))) ih
  exact Primrec.nat_add.to_comp.comp (const 1)
    (Primrec.nat_max.to_comp.comp Computable.id (powers.comp hp))

def diagonal (sim : Simulator) (f : ℕ → ℕ) (i x : ℕ) : Bool :=
  flipOutput (sim (Nat.unpair i).1 x (allowance f x))

theorem diagonal_computable {sim : Simulator}
    (hs : Computable₂ (fun p : ℕ × ℕ => sim p.1 p.2)) (hf : Computable f) :
    Computable₂ (diagonal sim f) := by
  have allowance_c : Computable (allowance f) :=
    Primrec.nat_mul.to_comp.comp bits_computable
      (Primrec.nat_add.to_comp.comp (const 1) (hf.comp bits_computable))
  apply Computable₂.mk
  have flip : Computable flipOutput := by
    exact (Computable.option_casesOn Computable.id (const false)
      (g := fun (_ : Option Bool) (x : Bool) => !x) (Primrec.not.to_comp.comp snd)).of_eq
      (by intro a; cases a <;> rfl)
  have k : Computable fun t : ℕ × ℕ => ((Nat.unpair t.1).1, t.2) :=
    (fst.comp (unpair.comp fst)).pair snd
  exact (flip.comp (hs.comp k (allowance_c.comp snd))).of_eq fun _ => rfl

end Growth


/-- The arithmetic presentation and a computable bounded simulator suffice.
No trace, self-index, stage bound or witness-search termination is assumed. -/
theorem time_and_size [Nonempty α] {sim : Simulator} {f : ℕ → ℕ}
    (hs : Computable₂ (fun p : ℕ × ℕ => sim p.1 p.2)) (hf : Computable f) :
    ∃ p : Code, Program M (diagonal sim f) (advance f) p ∧
      (∀ k c n : ℕ, ¬∀ b, n ≤ b → c * (1 + f (bits b)) ≤ allowance f b →
        ∃ bit, sim k b (allowance f b) = some bit ∧ ((M.system p).answer true b ↔ bit = true)) ∧
      (∀ j b r, (∀ w, (M.system p).matrix j b r w) →
        ∃ x y, r = (some x, some y) ∧ f (bits b) < ((M.system p).anchor y).size) := by
  have hd := diagonal_computable hs hf
  have ha := advance_computable hf
  obtain ⟨p, hp⟩ := program_exists M _ _ hd ha
  obtain ⟨tr, _, tags, next, _, _, _⟩ := trace_of_program hp hd ha (advance_gt f)
  exact ⟨p, hp, tr.no_bound sim f tags, tr.winning_large f next⟩


/-- Uniformly specialize the universal relation to the positive events of
any halting domain. The stage program ignores its parameter. -/
theorem positive_programs :
    ∃ g : Code → Code, Computable g ∧ ∀ c v, Emitted (g c) v ↔
      v.1 = true ∧ (c.eval v.2).Dom := by
  let f (c : Code) (n : ℕ) :=
    (c.eval n.unpair.2).map fun _ => encode (true, n.unpair.2)
  have hf : Partrec₂ f := by
    have h : Partrec fun t : Code × ℕ => t.1.eval t.2.unpair.2 :=
      Code.eval_part.comp fst (snd.comp (unpair.comp snd))
    exact h.map (Computable.encode.comp
      ((const true).pair (snd.comp (unpair.comp (snd.comp fst)))))
  obtain ⟨g, hg, he⟩ := Runs.specialize_program hf
  have eq (c : Code) (i : ℕ) : (g c).eval (encode (g c, i)) =
      (c.eval i).map (fun _ => encode (true, i)) := by simp [he, f]
  refine ⟨g, hg, fun c v => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    rw [eq, Part.mem_map_iff] at hi
    obtain ⟨z, hz, hv⟩ := hi
    obtain rfl := Encodable.encode_injective hv
    exact ⟨rfl, hz.1⟩
  · rcases v with ⟨j, i⟩
    rintro ⟨rfl, hd⟩
    refine ⟨i, ?_⟩
    rw [eq, Part.mem_map_iff]
    exact ⟨_, Part.get_mem hd, rfl⟩

/-- The arithmetic interface used in the time and size proof supplies
the positive marked systems used in the two-call compiler lower bound. -/
theorem positive_specialization :
    ∃ g : Code → Code, Computable g ∧
      Nonempty (∀ c, Compiler.Marked c (M.system (g c))) ∧
      ∀ c r, (M.system (g c)).valid r → (M.system (g c)).tag r = true := by
  obtain ⟨g, hg, he⟩ := positive_programs
  have pos (c : Code) (r : α) (hr : (M.system (g c)).valid r) :
      (M.system (g c)).tag r = true := by
    let v := ((M.system (g c)).tag r, M.label (g c) r)
    exact ((he c v).mp ((M.hit _ v).mpr ⟨r, (M.spec _ _ _).mpr ⟨hr, rfl⟩⟩)).1
  refine ⟨g, hg, ⟨fun c => ⟨M.label (g c), ?_, ?_, ?_⟩⟩, pos⟩
  · intro t
    constructor
    · intro hd
      obtain ⟨r, h⟩ := (M.hit _ _).mp ((he c (true, t)).mpr ⟨rfl, hd⟩)
      obtain ⟨hr, hv⟩ := (M.spec _ _ _).mp h
      exact ⟨r, hr, congrArg Prod.snd hv⟩
    · rintro ⟨r, hr, rfl⟩
      exact ((he c (true, _)).mp ((M.hit _ _).mpr
        ⟨r, (M.spec _ _ _).mpr ⟨hr, Prod.ext (pos c r hr) rfl⟩⟩)).2
  · intro r t hr ht eq
    exact M.single (g c, true, M.label (g c) t) r t
      ((M.spec _ _ _).mpr ⟨hr, Prod.ext (pos c r hr) eq⟩)
      ((M.spec _ _ _).mpr ⟨ht, Prod.ext (pos c t ht) rfl⟩)
  · intro r hr
    exact M.floor (g c, true, M.label (g c) r) r
      ((M.spec _ _ _).mpr ⟨hr, Prod.ext (pos c r hr) rfl⟩)

end FixedQuery.Emission
