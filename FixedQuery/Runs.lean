import Mathlib.Computability.RE
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod

/-!
# Synchronized runs in Lemma 2.3

A deterministic transition at each absolute time represents a fixed word.
Runs can start at arbitrary times. A maximal family of nonmerging runs
gives a finite table. With this table fixed, an unbounded search computes
acceptance. The construction imposes no recurrence condition on the word.
-/

namespace FixedQuery.Runs

variable {Q A X : Type}

/-- The Muller condition receives exactly the set of recurrent states. -/
def recurrent (v : ℕ → Q) (q : Q) : Prop :=
  ∀ n, ∃ t, n ≤ t ∧ v t = q

theorem recurrent_eq {v w : ℕ → Q} {N : ℕ} (h : ∀ t ≥ N, v t = w t) :
    recurrent v = recurrent w := by
  funext q
  apply propext
  constructor
  · intro hv n
    obtain ⟨t, ht, hq⟩ := hv (max n N)
    exact ⟨t, (le_max_left _ _).trans ht, (h t ((le_max_right _ _).trans ht)).symm.trans hq⟩
  · intro hw n
    obtain ⟨t, ht, hq⟩ := hw (max n N)
    exact ⟨t, (le_max_left _ _).trans ht, (h t ((le_max_right _ _).trans ht)).trans hq⟩

theorem recurrent_shift (v : ℕ → Q) (i : ℕ) :
    recurrent (fun t => v (i + t)) = recurrent v := by
  funext q
  apply propext
  constructor
  · intro hv n
    obtain ⟨t, ht, hq⟩ := hv n
    exact ⟨i + t, by omega, hq⟩
  · intro hv n
    obtain ⟨t, ht, hq⟩ := hv (i + n)
    exact ⟨t - i, by omega, by dsimp only; rwa [Nat.add_sub_of_le (by omega : i ≤ t)]⟩

/-- A start consists of an absolute time and the state just before its letter. -/
abbrev Start (Q : Type) := ℕ × Q

variable (δ : ℕ → Q → Q)

/-- Hold the initial state fixed until the starting time. -/
def run (p : Start Q) : ℕ → Q
  | 0 => p.2
  | t + 1 => cond (decide (t < p.1)) p.2 (δ t (run p t))

theorem run_before (p : Start Q) (t : ℕ) (ht : t ≤ p.1) : run δ p t = p.2 := by
  cases t with
  | zero => rfl
  | succ t => simp [run, show t < p.1 from ht]

theorem run_next (p : Start Q) (t : ℕ) (ht : p.1 ≤ t) :
    run δ p (t + 1) = δ t (run δ p t) := by
  simp [run, Nat.not_lt_of_ge ht]

/-- Equality only counts after both starts. -/
def Meet (p r : Start Q) (t : ℕ) : Prop :=
  p.1 ≤ t ∧ r.1 ≤ t ∧ run δ p t = run δ r t

def Merge (p r : Start Q) : Prop := ∃ t, Meet δ p r t

variable {δ}

theorem Meet.later {p r : Start Q} {t : ℕ} (h : Meet δ p r t) (u : ℕ) (hu : t ≤ u) :
    Meet δ p r u := by
  induction u, hu using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    refine ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2.1, ?_⟩
    rw [run_next δ p n ih.1, run_next δ r n ih.2.1, ih.2.2]

theorem Merge.symm {p r : Start Q} (h : Merge δ p r) : Merge δ r p := by
  obtain ⟨t, hp, hr, e⟩ := h
  exact ⟨t, hr, hp, e.symm⟩

theorem merge_equivalence (δ : ℕ → Q → Q) : Equivalence (Merge δ) := by
  refine ⟨fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩, fun h => h.symm, ?_⟩
  rintro p r s ⟨t, ht⟩ ⟨u, hu⟩
  have a := ht.later (max t u) (le_max_left _ _)
  have b := hu.later (max t u) (le_max_right _ _)
  exact ⟨_, a.1, b.2.1, a.2.2.trans b.2.2⟩

theorem Merge.recurrent_eq {p r : Start Q} (h : Merge δ p r) :
    recurrent (run δ p) = recurrent (run δ r) := by
  obtain ⟨t, ht⟩ := h
  exact Runs.recurrent_eq (N := t) fun u hu => (ht.later u hu).2.2

variable (δ)

/-- Each entry comes from a distinct merger class. -/
def Separate (L : List (Start Q)) : Prop :=
  L.Pairwise fun p r => ¬Merge δ p r

def Covers (L : List (Start Q)) : Prop :=
  ∀ p, ∃ r ∈ L, Merge δ p r

theorem separate_bound [Fintype Q] (L : List (Start Q)) (h : Separate δ L) :
    L.length ≤ Fintype.card Q := by
  let T := Finset.univ.sup fun i : Fin L.length => (L.get i).1
  have after (i : Fin L.length) : (L.get i).1 ≤ T :=
    Finset.le_sup (f := fun j => (L.get j).1) (Finset.mem_univ i)
  have sep := List.pairwise_iff_get.mp h
  have inj : Function.Injective (fun i => run δ (L.get i) T) := by
    intro i j e
    have m : Merge δ (L.get i) (L.get j) := ⟨T, after i, after j, e⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (sep i j hij m).elim
    · exact hij
    · exact (sep j i hij m.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem maximal_covers (L : List (Start Q)) (sep : Separate δ L)
    (bound : ∀ K, Separate δ K → K.length ≤ L.length) : Covers δ L := by
  intro p
  by_contra h
  have hp : Separate δ (p :: L) :=
    List.pairwise_cons.mpr ⟨fun r hr hm => h ⟨r, hr, hm⟩, sep⟩
  exact Nat.not_succ_le_self _ (bound _ hp)

theorem representatives [Fintype Q] :
    ∃ L, Separate δ L ∧ L.length ≤ Fintype.card Q ∧ Covers δ L := by
  classical
  let P (k : ℕ) := ∃ L, Separate δ L ∧ L.length = k
  have h0 : P 0 := ⟨[], List.Pairwise.nil, rfl⟩
  obtain ⟨L, sep, e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card Q)) h0
  refine ⟨L, sep, separate_bound δ L sep, maximal_covers δ L sep ?_⟩
  intro K hk
  rw [e]
  exact Nat.le_findGreatest (separate_bound δ K hk) (show P K.length from ⟨K, hk, rfl⟩)

/-- The nonuniform data consist only of finitely many starts and bits. -/
abbrev Table (Q : Type) := List (Start Q × Bool)

variable (F : (Q → Prop) → Bool)

def answer (p : Start Q) : Bool := F (recurrent (run δ p))

structure Valid (D : Table Q) : Prop where
  covers : ∀ p, ∃ d ∈ D, Merge δ p d.1
  sound : ∀ d ∈ D, d.2 = answer δ F d.1

theorem valid_table [Fintype Q] :
    ∃ D, Valid δ F D ∧ D.length ≤ Fintype.card Q := by
  obtain ⟨L, _, bound, cov⟩ := representatives δ
  refine ⟨L.map fun p => (p, answer δ F p), ⟨?_, ?_⟩, by simpa using bound⟩
  · intro p
    obtain ⟨r, hr, hm⟩ := cov p
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hm⟩
  · intro d hd
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
    rfl

section Search

variable [DecidableEq Q]

instance meetDecidable (p r : Start Q) (t : ℕ) : Decidable (Meet δ p r t) := by
  unfold Meet
  infer_instance

/-- At time t, return the bit of the first matching representative, if any. -/
def scan (p : Start Q) (t : ℕ) : Table Q → Option Bool
  | [] => none
  | d :: ds => if Meet δ p d.1 t then some d.2 else scan p t ds

theorem scan_sound (p : Start Q) (t : ℕ) (D : Table Q) (b : Bool)
    (h : b ∈ scan δ p t D) : ∃ d ∈ D, Meet δ p d.1 t ∧ b = d.2 := by
  induction D with
  | nil => simp [scan] at h
  | cons d ds ih =>
    by_cases m : Meet δ p d.1 t
    · exact ⟨d, by simp, m, by simpa [scan, m, eq_comm] using h⟩
    · obtain ⟨r, hr, hm⟩ := ih (by simpa [scan, m] using h)
      exact ⟨r, List.mem_cons_of_mem _ hr, hm⟩

theorem scan_complete (p : Start Q) (t : ℕ) (D : Table Q)
    (h : ∃ d ∈ D, Meet δ p d.1 t) : ∃ b, b ∈ scan δ p t D := by
  induction D with
  | nil => simp at h
  | cons d ds ih =>
    by_cases m : Meet δ p d.1 t
    · exact ⟨d.2, by simp [scan, m]⟩
    · rw [scan, if_neg m]
      apply ih
      obtain ⟨r, hr, hm⟩ := h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (m hm).elim
      · exact ⟨r, hr, hm⟩

/-- Search increasing absolute times. A covering table ensures termination. -/
def search (D : Table Q) (p : Start Q) : Part Bool :=
  Nat.rfindOpt fun t => scan δ p t D

variable {δ F} {D : Table Q}

theorem Valid.terminates (h : Valid δ F D) (p : Start Q) : (search δ D p).Dom := by
  obtain ⟨d, hd, t, hm⟩ := h.covers p
  exact Nat.rfindOpt_dom.mpr ⟨t, scan_complete δ p t D ⟨d, hd, hm⟩⟩

theorem Valid.correct (h : Valid δ F D) (p : Start Q) (b : Bool)
    (hb : b ∈ search δ D p) : b = answer δ F p := by
  obtain ⟨t, ht⟩ := Nat.rfindOpt_spec hb
  obtain ⟨d, hd, hm, rfl⟩ := scan_sound δ p t D b ht
  have he : Merge δ p d.1 := ⟨t, hm⟩
  rw [h.sound d hd, answer, answer, he.recurrent_eq]

/-- With the table supplied, neither the Muller condition nor any oracle
is consulted at run time. -/
def lookup (h : Valid δ F D) (p : Start Q) : Bool :=
  (search δ D p).get (h.terminates p)

theorem lookup_eq (h : Valid δ F D) (p : Start Q) :
    lookup h p = answer δ F p :=
  h.correct p _ (Part.get_mem (h.terminates p))

end Search

section Computability

variable [Primcodable Q] {δ}

open Computable

/-- Joint computability in the machine parameter, start and absolute time. -/
theorem run_family [Primcodable X] {D : X × ℕ → Q → Q} (hD : Computable₂ D)
    {Y : Type} [Primcodable Y] {x : Y → X} {p : Y → Start Q} {t : Y → ℕ}
    (hx : Computable x) (hp : Computable p) (ht : Computable t) :
    Computable fun y => run (fun i => D (x y, i)) (p y) (t y) := by
  let step (y : Y) (u : ℕ × Q) :=
    cond (decide (u.1 < (p y).1)) (p y).2 (D (x y, u.1) u.2)
  have hc : Computable₂ step := by
    apply Computable₂.mk
    exact (Primrec.nat_lt.decide.to_comp.comp (fst.comp snd) (fst.comp (hp.comp fst))).cond
      (snd.comp (hp.comp fst)) (hD.comp ((hx.comp fst).pair (fst.comp snd)) (snd.comp snd))
  apply (Computable.nat_rec ht (snd.comp hp) hc).of_eq
  intro y
  induction t y with
  | zero => rfl
  | succ n ih =>
    change cond _ _ (D (x y, n) _) = run _ _ (n + 1)
    rw [run, ih]

theorem run_computable (hδ : Computable₂ δ) : Computable₂ (run δ) :=
  run_family (D := fun p : ℕ × ℕ => δ p.2) (hδ.comp (snd.comp fst) snd) (const 0) fst snd

variable [DecidableEq Q]

theorem meet_family [Primcodable X] {D : X × ℕ → Q → Q} (hD : Computable₂ D)
    {Y : Type} [Primcodable Y] {x : Y → X} {p r : Y → Start Q} {t : Y → ℕ}
    (hx : Computable x) (hp : Computable p) (hr : Computable r) (ht : Computable t) :
    Computable fun y => decide (Meet (fun i => D (x y, i)) (p y) (r y) (t y)) := by
  exact (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (fst.comp hp) ht)
    (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (fst.comp hr) ht)
      (Primrec.eq.decide.to_comp.comp (run_family hD hx hp ht) (run_family hD hx hr ht)))).of_eq
      fun _ => by rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [Meet]

theorem meet_computable (hδ : Computable₂ δ) {Y : Type} [Primcodable Y]
    {p r : Y → Start Q} {t : Y → ℕ} (hp : Computable p) (hr : Computable r)
    (ht : Computable t) : Computable fun y => decide (Meet δ (p y) (r y) (t y)) :=
  meet_family (D := fun p : ℕ × ℕ => δ p.2) (hδ.comp (snd.comp fst) snd) (const 0) hp hr ht

theorem scan_computable (hδ : Computable₂ δ) (D : Table Q) :
    Computable₂ fun p t => scan δ p t D := by
  induction D with
  | nil => exact const none
  | cons d ds ih =>
    apply Computable₂.mk
    exact (meet_computable hδ fst (const d.1) snd |>.cond (const (some d.2)) ih).of_eq
      fun _ => by simp [scan, Bool.cond_decide]

theorem search_partrec (hδ : Computable₂ δ) (D : Table Q) : Partrec (search δ D) :=
  Partrec.rfindOpt (scan_computable hδ D)

theorem lookup_computable (hδ : Computable₂ δ) {D : Table Q} (h : Valid δ F D) :
    Computable (lookup h) :=
  (search_partrec hδ D).of_eq_tot fun p => Part.get_mem (h.terminates p)

end Computability

/-- Nonuniform computability of Muller acceptance from any starting pair.
The table is fixed before the input is read. -/
theorem answer_computable [Finite Q] [Primcodable Q] {δ : ℕ → Q → Q}
    (hδ : Computable₂ δ) : Computable (answer δ F) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨_, h, _⟩ := valid_table δ F
  exact (lookup_computable F hδ h).of_eq (lookup_eq h)

section Words

variable (step : A → Q → Q) (q₀ : Q)

/-- State after reading the first t letters from the initial state. -/
def state (w : ℕ → A) (t : ℕ) : Q := run (fun i => step (w i)) (0, q₀) t

theorem state_next (w : ℕ → A) (t : ℕ) :
    state step q₀ w (t + 1) = step (w t) (state step q₀ w t) :=
  run_next _ _ _ (Nat.zero_le _)

theorem tail_run {w u : ℕ → A} {H i : ℕ} (ht : ∀ k, w (H + k) = u (i + k)) (k : ℕ) :
    state step q₀ w (H + k) =
      run (fun j => step (u j)) (i, state step q₀ w H) (i + k) := by
  induction k with
  | zero => exact (run_before _ (i, state step q₀ w H) i le_rfl).symm
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, state_next,
      run_next _ _ (i + k) (Nat.le_add_right i k), ht k, ih]

theorem tail_answer {w u : ℕ → A} {H i : ℕ} (ht : ∀ k, w (H + k) = u (i + k)) :
    F (recurrent (state step q₀ w)) =
      answer (fun j => step (u j)) F (i, state step q₀ w H) := by
  unfold answer
  rw [← recurrent_shift (state step q₀ w) H,
    ← recurrent_shift (run _ _) i, funext (tail_run step q₀ ht)]

variable [Primcodable A] [Primcodable Q] [Primcodable X]

open Computable

/-- Uniform finite simulation, including when the machine varies with x. -/
theorem uniform_state_computable {W : X → ℕ → A} {init : X → Q} {trans : X × A → Q → Q}
    (hW : Computable₂ W) (hi : Computable init) (hd : Computable₂ trans) :
    Computable₂ fun x t => state (fun a => trans (x, a)) (init x) (W x) t := by
  let next (p : X × ℕ) (u : ℕ × Q) := trans (p.1, W p.1 u.1) u.2
  have hc : Computable₂ next := by
    apply Computable₂.mk
    exact hd.comp ((fst.comp fst).pair (hW.comp (fst.comp fst) (fst.comp snd))) (snd.comp snd)
  apply Computable₂.mk
  apply (Computable.nat_rec (snd (α := X) (β := ℕ)) (hi.comp fst) hc).of_eq
  rintro ⟨x, t⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    change trans (x, W x t) _ = state _ _ _ (t + 1)
    rw [state_next, ih]

variable [Finite A] [Finite Q]

theorem transition_computable : Computable₂ step :=
  (Primrec.dom_finite fun p : A × Q => step p.1 p.2).to_comp

theorem state_computable {W : X → ℕ → A} (hW : Computable₂ W) :
    Computable₂ fun x t => state step q₀ (W x) t :=
  uniform_state_computable (trans := fun p => step p.2) hW (const q₀)
    ((transition_computable step).comp (snd.comp fst) snd)

/-- Computable input-dependent prefixes and offsets into one computable word
give an ordinary recursive acceptance function. Prefix lengths may also vary. -/
theorem fixed_word_computable {W : X → ℕ → A} {u : ℕ → A} {H offset : X → ℕ}
    (hW : Computable₂ W) (hu : Computable u) (hH : Computable H) (ho : Computable offset)
    (ht : ∀ x k, W x (H x + k) = u (offset x + k)) :
    Computable fun x => F (recurrent (state step q₀ (W x))) := by
  have hδ : Computable₂ (fun i => step (u i)) :=
    (transition_computable step).comp (hu.comp fst) snd
  have hs := (state_computable step q₀ hW).comp Computable.id hH
  exact ((answer_computable F hδ).comp (ho.pair hs)).of_eq fun x =>
    (tail_answer F step q₀ (ht x)).symm

/-- Apply the word theorem to any predicate represented by those words. -/
theorem fixed_query_computable {W : X → ℕ → A} {u : ℕ → A} {H offset : X → ℕ}
    {P : X → Prop} (hW : Computable₂ W) (hu : Computable u) (hH : Computable H)
    (ho : Computable offset) (ht : ∀ x k, W x (H x + k) = u (offset x + k))
    (hP : ∀ x, P x ↔ F (recurrent (state step q₀ (W x))) = true) : ComputablePred P :=
  ComputablePred.computable_iff.mpr ⟨_, fixed_word_computable F step q₀ hW hu hH ho ht,
    funext fun x => propext (hP x)⟩

end Words

section Stabilization

/-- Dovetail cut numbers and witness numbers. A successful test contributes
one more than the cut, while a failed test contributes zero. -/
def report (test : ℕ → ℕ → Bool) (r : ℕ) : ℕ :=
  let p := Nat.unpair r
  cond (test p.1 p.2) (p.1 + 1) 0

def estimate (base : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => base
  | r + 1 => max (estimate base test r) (report test r)

variable (base : ℕ) (test : ℕ → ℕ → Bool)

theorem estimate_mono : Monotone (estimate base test) := by
  intro i j h
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [estimate]
    exact ih.trans (le_max_left _ _)

/-- The limiting estimate is valid simultaneously at every later cut.
No computable bound on the bad cuts or on the stabilization time is used. -/
theorem estimate_stabilizes {bad : ℕ → Prop} (ht : ∀ i, bad i ↔ ∃ k, test i k = true)
    (hb : ∃ B, ∀ i ≥ B, ¬bad i) :
    ∃ s ≥ base, (∀ i ≥ s, ¬bad i) ∧ ∃ N, ∀ r ≥ N, estimate base test r = s := by
  classical
  obtain ⟨B, hB⟩ := hb
  have rep (r : ℕ) : report test r ≤ B := by
    unfold report
    dsimp only
    cases e : test (Nat.unpair r).1 (Nat.unpair r).2 with
    | false => exact Nat.zero_le _
    | true => exact Nat.lt_of_not_ge (fun h => hB _ h ((ht _).mpr ⟨_, e⟩))
  have bound (r : ℕ) : estimate base test r ≤ max base B := by
    induction r with
    | zero => exact le_max_left _ _
    | succ r ih => exact max_le ih ((rep r).trans (le_max_right _ _))
  let P (n : ℕ) := ∃ r, estimate base test r = n
  let s := Nat.findGreatest P (max base B)
  have le (r : ℕ) : estimate base test r ≤ s :=
    Nat.le_findGreatest (bound r) (show P _ from ⟨r, rfl⟩)
  obtain ⟨N, hN⟩ : P s :=
    Nat.findGreatest_spec (P := P) (bound 0) ⟨0, rfl⟩
  refine ⟨s, le 0, ?_, N, fun r hr => le_antisymm (le r)
    (hN ▸ estimate_mono base test hr : s ≤ estimate base test r)⟩
  intro i hi hbad
  obtain ⟨k, hk⟩ := (ht i).mp hbad
  have hr := le (Nat.pair i k + 1)
  rw [estimate, report, Nat.unpair_pair] at hr
  have hl : i + 1 ≤ s := by simpa [hk] using (le_max_right _ _).trans hr
  exact Nat.not_succ_le_self i (hl.trans hi)

variable [Primcodable X]

open Computable

theorem report_computable {T : X × ℕ → ℕ → Bool} (hT : Computable₂ T) :
    Computable₂ fun x r => report (fun i => T (x, i)) r := by
  apply Computable₂.mk
  have a : Computable fun p : X × ℕ => (Nat.unpair p.2).1 := fst.comp (unpair.comp snd)
  have b : Computable fun p : X × ℕ => (Nat.unpair p.2).2 := snd.comp (unpair.comp snd)
  exact (hT.comp (fst.pair a) b).cond (succ.comp a) (const 0)

theorem estimate_computable {T : X × ℕ → ℕ → Bool} {b : X → ℕ}
    (hT : Computable₂ T) (hb : Computable b) :
    Computable₂ fun x r => estimate (b x) (fun i => T (x, i)) r := by
  let next (p : X × ℕ) (u : ℕ × ℕ) := max u.2 (report (fun i => T (p.1, i)) u.1)
  have hc : Computable₂ next := by
    apply Computable₂.mk
    exact Primrec.nat_max.to_comp.comp (snd.comp snd)
      ((report_computable hT).comp (fst.comp fst) (fst.comp snd))
  apply Computable₂.mk
  apply (Computable.nat_rec (snd (α := X) (β := ℕ)) (hb.comp fst) hc).of_eq
  rintro ⟨x, t⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    change max _ _ = estimate _ _ (t + 1)
    rw [estimate, ih]

end Stabilization

section TruthTable

/- The sentence, automaton and number of states may all vary with x.
States are coded by naturals. A table asks one question for every code
strictly below count x. Only the semantic oracle replies use classical
decisions. Both the question matrix and the final Boolean rule are recursive. -/

/-- The nonadaptive vector of answers indexed by the first n numbers. -/
noncomputable def replies (n : ℕ) (p : ℕ → Prop) : List Bool := by
  classical
  exact (List.range n).map fun i => decide (p i)

theorem replies_length (n : ℕ) (p : ℕ → Prop) : (replies n p).length = n := by
  simp [replies]

variable [Primcodable X]

/-- Truth-table reduction to a uniformly Π₂ predicate. -/
def PiTwoTable (P : X → Prop) : Prop :=
  ∃ (count : X → ℕ) (matrix : (X × ℕ) × ℕ → ℕ → Bool) (rule : X → List Bool → Bool),
    Computable count ∧ Computable₂ matrix ∧ Computable₂ rule ∧
    ∀ x, P x ↔ rule x (replies (count x)
      (fun q => ∀ n, ∃ t, matrix ((x, q), n) t = true)) = true

/-- At stage r, restart at the current estimate and read r letters. -/
def diagonalState (b : X → ℕ) (T : X × ℕ → ℕ → Bool) (S : X × ℕ → ℕ → Q)
    (x : X) (r : ℕ) : Q :=
  S (x, estimate (b x) (fun i => T (x, i)) r) r

open Computable

theorem diagonalState_computable [Primcodable Q]
    {b : X → ℕ} {T : X × ℕ → ℕ → Bool} {S : X × ℕ → ℕ → Q}
    (hb : Computable b) (hT : Computable₂ T) (hS : Computable₂ S) :
    Computable₂ (diagonalState b T S) :=
  hS.comp (fst.pair ((estimate_computable hT hb).comp fst snd)) snd

/-- A recurrent-state question has a single uniform computable matrix. -/
def visit (V : X → ℕ → ℕ) (p : (X × ℕ) × ℕ) (t : ℕ) : Bool :=
  decide (p.2 ≤ t) && decide (V p.1.1 t = p.1.2)

theorem visit_computable {V : X → ℕ → ℕ} (hV : Computable₂ V) :
    Computable₂ (visit V) := by
  apply Computable₂.mk
  exact Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) snd)
    (Primrec.eq.decide.to_comp.comp (hV.comp (fst.comp (fst.comp fst)) snd)
      (snd.comp (fst.comp fst)))

omit [Primcodable X] in
theorem visit_iff (V : X → ℕ → ℕ) (x : X) :
    (fun q => ∀ n, ∃ t, visit V ((x, q), n) t = true) = recurrent (V x) := by
  funext q
  simp [visit, recurrent]

/-- Sentence truth has a uniform finite truth table whenever the state
at any finite time and any proposed threshold can be computed, and every
sufficiently large valid threshold gives the specified Muller semantics. -/
theorem sentence_truth_table {P : X → Prop} {bad : X → ℕ → Prop}
    {b count : X → ℕ} {T : X × ℕ → ℕ → Bool} {V : X × ℕ → ℕ → ℕ}
    {rule : X → List Bool → Bool}
    (hb : Computable b) (hT : Computable₂ T) (hV : Computable₂ V)
    (hc : Computable count) (hr : Computable₂ rule)
    (enum : ∀ x i, bad x i ↔ ∃ k, T (x, i) k = true)
    (bounded : ∀ x, ∃ B, ∀ i ≥ B, ¬bad x i)
    (sem : ∀ x s, b x ≤ s → (∀ i ≥ s, ¬bad x i) →
      (P x ↔ rule x (replies (count x) (recurrent (V (x, s)))) = true)) :
    PiTwoTable P := by
  refine ⟨count, visit (diagonalState b T V), rule, hc,
    visit_computable (diagonalState_computable hb hT hV), hr, ?_⟩
  intro x
  obtain ⟨s, hs, good, N, he⟩ :=
    estimate_stabilizes (b x) (fun i => T (x, i)) (enum x) (bounded x)
  have heq : recurrent (diagonalState b T V x) = recurrent (V (x, s)) := by
    apply recurrent_eq (N := N)
    intro t ht
    rw [diagonalState, he t ht]
  rw [visit_iff, heq]
  exact sem x s hs good

end TruthTable

section Compiler

/- Here an oracle accepts a computable Boolean matrix and returns its
∀∃ truth value. This gives the questions themselves, independently of
any choice of indices for a universal machine. -/

/-- Interface for the Π₂ questions asked while compiling. -/
structure Oracle where
  ask : (ℕ → ℕ → Bool) → Bool
  spec : ∀ M, Computable₂ M → (ask M = true ↔ ∀ n, ∃ t, M n t = true)

variable (O : Oracle)

open Computable

/-- A universal question is a special case, with a dummy witness. -/
def Oracle.all (f : ℕ → Bool) : Bool := O.ask (fun n _ => f n)

theorem Oracle.all_iff {f : ℕ → Bool} (hf : Computable f) :
    O.all f = true ↔ ∀ n, f n = true := by
  rw [Oracle.all, O.spec (fun n _ => f n) (hf.comp fst)]
  simp

/-- Negate a Π₂ question for the Σ₂ test. -/
def Oracle.existsAll (M : ℕ → ℕ → Bool) : Bool :=
  !(O.ask (fun n t => !(M n t)))

theorem Oracle.existsAll_iff {M : ℕ → ℕ → Bool} (hm : Computable₂ M) :
    O.existsAll M = true ↔ ∃ n, ∀ t, M n t = true := by
  have hc : Computable₂ fun n t => !(M n t) := Primrec.not.to_comp.comp hm
  rw [Oracle.existsAll, Bool.not_eq_true', ← Bool.not_eq_true, O.spec _ hc]
  simp

/-- The witness code checks one pair of entries at one absolute time.
Out-of-range indices and unordered pairs impose no constraint. -/
def collision [DecidableEq Q] (q₀ : Q) (L : List (Start Q)) (c : ℕ) : Bool :=
  let ij := (Nat.unpair c).1
  let i := (Nat.unpair ij).1
  let j := (Nat.unpair ij).2
  decide (i < j) && decide (j < L.length) &&
    decide (Meet δ (L.getD i (0, q₀)) (L.getD j (0, q₀)) (Nat.unpair c).2)

variable [DecidableEq Q] (q₀ : Q)

theorem collision_iff (L : List (Start Q)) :
    Separate δ L ↔ ∀ c, collision δ q₀ L c = false := by
  rw [Separate, List.pairwise_iff_getElem]
  constructor
  · intro sep c
    simp [collision, List.getD_eq_getElem?_getD]
    intro hij hj
    have hi := hij.trans hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    exact fun hm => sep _ _ hi hj hij ⟨_, hm⟩
  · rintro h i j hi hj hij ⟨t, hm⟩
    have hc := h (Nat.pair (Nat.pair i j) t)
    simp [collision, hij, hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hm] at hc

variable [Primcodable Q] {δ}

theorem collision_family [Primcodable X] {D : X × ℕ → Q → Q} (hD : Computable₂ D)
    {Y : Type} [Primcodable Y] {x : Y → X} {L : Y → List (Start Q)} {u : Y → ℕ}
    (hx : Computable x) (hL : Computable L) (hu : Computable u) :
    Computable fun y => collision (fun i => D (x y, i)) q₀ (L y) (u y) := by
  have ij := fst.comp (unpair.comp hu)
  have i := fst.comp (unpair.comp ij)
  have j := snd.comp (unpair.comp ij)
  have get := (Primrec.list_getD (0, q₀)).to_comp
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp i j)
      (Primrec.nat_lt.decide.to_comp.comp j (list_length.comp hL)))
    (meet_family hD hx (get.comp hL i) (get.comp hL j) (snd.comp (unpair.comp hu)))

/-- Guess a list by an ordinary natural-number code. Failed decoding gives
the empty list, which is already a legitimate candidate of length zero. -/
def candidate (Q : Type) [Primcodable Q] (n : ℕ) : List (Start Q) :=
  (Encodable.decode n).getD []

omit [DecidableEq Q] in
theorem candidate_computable : Computable (candidate Q) :=
  Primrec.decode.to_comp.option_getD (const [])

variable (δ)

def checkList (k n c : ℕ) : Bool :=
  let L := candidate Q n
  decide (L.length = k) && !(collision δ q₀ L c)

theorem checkList_family [Primcodable X] {D : X × ℕ → Q → Q} (hD : Computable₂ D)
    {Y : Type} [Primcodable Y] {x : Y → X} {k n c : Y → ℕ}
    (hx : Computable x) (hk : Computable k) (hn : Computable n) (hc : Computable c) :
    Computable fun y => checkList (fun i => D (x y, i)) q₀ (k y) (n y) (c y) := by
  have hL : Computable fun y => candidate Q (n y) := candidate_computable.comp hn
  exact Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (list_length.comp hL) hk)
    (Primrec.not.to_comp.comp (collision_family q₀ hD hx hL hc))

theorem checkList_computable (hδ : Computable₂ δ) (k : ℕ) :
    Computable₂ (checkList δ q₀ k) :=
  checkList_family q₀ (D := fun p : ℕ × ℕ => δ p.2) (hδ.comp (snd.comp fst) snd)
    (const 0) (const k) fst snd

theorem checkList_iff (k n : ℕ) :
    (∀ c, checkList δ q₀ k n c = true) ↔
      Separate δ (candidate Q n) ∧ (candidate Q n).length = k := by
  rw [collision_iff δ q₀]
  simp [checkList, forall_and, and_comm]

theorem rank_question (hδ : Computable₂ δ) (k : ℕ) :
    O.existsAll (checkList δ q₀ k) = true ↔ ∃ L, Separate δ L ∧ L.length = k := by
  rw [O.existsAll_iff (checkList_computable δ q₀ hδ k)]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, (checkList_iff δ q₀ k n).mp hn⟩
  · rintro ⟨L, hL⟩
    refine ⟨Encodable.encode L, (checkList_iff δ q₀ k _).mpr ?_⟩
    simpa [candidate, Encodable.encodek] using hL

variable [Fintype Q]

/-- First ask finitely many Σ₂ rank questions. Then use only universal
tests to search candidate codes at the maximal rank. -/
def select (hδ : Computable₂ δ) :
    {L : List (Start Q) // Separate δ L ∧ Covers δ L} := by
  let good (k : ℕ) := O.existsAll (checkList δ q₀ k) = true
  let k := Nat.findGreatest good (Fintype.card Q)
  have hz : good 0 := (rank_question δ O q₀ hδ 0).mpr ⟨[], List.Pairwise.nil, rfl⟩
  have hk : good k := Nat.findGreatest_spec (P := good) (Nat.zero_le _) hz
  let ok (n : ℕ) := O.all (checkList δ q₀ k n) = true
  have ok_iff (n : ℕ) : ok n ↔ Separate δ (candidate Q n) ∧ (candidate Q n).length = k :=
    (O.all_iff ((checkList_computable δ q₀ hδ k).comp (const n) Computable.id)).trans
      (checkList_iff δ q₀ k n)
  have hex : ∃ n, ok n := by
    obtain ⟨n, hn⟩ := (O.existsAll_iff (checkList_computable δ q₀ hδ k)).mp hk
    exact ⟨n, (ok_iff n).mpr ((checkList_iff δ q₀ k n).mp hn)⟩
  let n := Nat.find hex
  have hl := (ok_iff n).mp (Nat.find_spec hex)
  refine ⟨candidate Q n, hl.1, maximal_covers δ _ hl.1 ?_⟩
  intro L hL
  rw [hl.2]
  exact Nat.le_findGreatest (P := good) (separate_bound δ L hL)
    ((rank_question δ O q₀ hδ _).mpr ⟨L, hL, rfl⟩)

/-- The semantics of a Muller test given by a Boolean rule on state bits. -/
noncomputable def muller (f : (Q → Bool) → Bool) (R : Q → Prop) : Bool := by
  classical
  exact f (fun q => decide (R q))

def recurringTest (p : Start Q) (q : Q) (n t : ℕ) : Bool :=
  decide (n ≤ t) && decide (run δ p t = q)

omit [Fintype Q] in
theorem recurringTest_computable (hδ : Computable₂ δ) (p : Start Q) (q : Q) :
    Computable₂ (recurringTest δ p q) := by
  apply Computable₂.mk
  exact Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp fst snd)
    (Primrec.eq.decide.to_comp.comp ((run_computable hδ).comp (const p) snd) (const q))

omit [Fintype Q] in
theorem recurringTest_correct (hδ : Computable₂ δ) (p : Start Q) (q : Q) :
    O.ask (recurringTest δ p q) = true ↔ recurrent (run δ p) q := by
  rw [O.spec _ (recurringTest_computable δ hδ p q)]
  simp [recurringTest, recurrent]

/-- Compilation returns ordinary data. The proof of validity, erased during
evaluation, ensures termination and correctness for every input pair. -/
def compileTable (hδ : Computable₂ δ) (f : (Q → Bool) → Bool) :
    {D : Table Q // Valid δ (muller f) D ∧ D.length ≤ Fintype.card Q} := by
  let L := select δ O q₀ hδ
  let bit (p : Start Q) := f (fun q => O.ask (recurringTest δ p q))
  refine ⟨L.val.map (fun p => (p, bit p)), ⟨?_, ?_⟩,
    by simpa using separate_bound δ L.val L.property.1⟩
  · intro p
    obtain ⟨r, hr, hm⟩ := L.property.2 p
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, hm⟩
  · intro d hd
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
    change bit p = answer δ (muller f) p
    classical
    unfold bit answer muller
    apply congrArg f
    funext q
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact recurringTest_correct δ O hδ p q

/-- Check a single encoded potential witness to failure beyond cut s. -/
def cutTest (T : ℕ → ℕ → Bool) (s c : ℕ) : Bool :=
  !(decide (s ≤ (Nat.unpair c).1) && T (Nat.unpair c).1 (Nat.unpair c).2)

/-- Select a valid threshold using the same universal-question interface. -/
def compileThreshold (bad : ℕ → Prop) (T : ℕ → ℕ → Bool) (hT : Computable₂ T)
    (enum : ∀ i, bad i ↔ ∃ k, T i k = true) (bounded : ∃ B, ∀ i ≥ B, ¬bad i) :
    {s : ℕ // ∀ i ≥ s, ¬bad i} := by
  let safe := cutTest T
  have hc (s : ℕ) : Computable (safe s) :=
    Primrec.not.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp (const s) (fst.comp unpair))
      (hT.comp (fst.comp unpair) (snd.comp unpair)))
  have iff_safe (s : ℕ) : O.all (safe s) = true ↔ ∀ i ≥ s, ¬bad i := by
    rw [O.all_iff (hc s)]
    constructor
    · intro h i hi hbad
      obtain ⟨k, hk⟩ := (enum i).mp hbad
      have := h (Nat.pair i k)
      simp [safe, cutTest, hi, hk] at this
    · intro h c
      have ht : s ≤ (Nat.unpair c).1 →
          T (Nat.unpair c).1 (Nat.unpair c).2 = false := by
        intro hi
        rw [← Bool.not_eq_true]
        exact fun e => h _ hi ((enum _).mpr ⟨_, e⟩)
      by_cases hi : s ≤ (Nat.unpair c).1
      · simp [safe, cutTest, ht hi]
      · simp [safe, cutTest, hi]
  have hex : ∃ s, O.all (safe s) = true := by
    obtain ⟨B, hB⟩ := bounded
    exact ⟨B, (iff_safe B).mpr hB⟩
  exact ⟨Nat.find hex, (iff_safe _).mp (Nat.find_spec hex)⟩

end Compiler

section Inf

/-! ### Replacing Π₂ matrices by questions about infinite halting domains -/

open Nat.Partrec (Code)
open Computable

/-- Unbounded halting inputs, equivalently an infinite subset of ℕ. -/
def InfDomain (c : Code) : Prop := ∀ b, ∃ n ≥ b, (c.eval n).Dom

theorem infDomain_iff_infinite (c : Code) :
    InfDomain c ↔ {n | (c.eval n).Dom}.Infinite := by
  classical
  constructor
  · intro h hfin
    let B := hfin.toFinset.sup id
    obtain ⟨n, hn, hd⟩ := h (B + 1)
    have hle : n ≤ B := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hd)
    exact Nat.not_succ_le_self B (hn.trans hle)
  · intro h b
    by_contra hb
    apply h
    apply (Finset.finite_toSet (Finset.range b)).subset
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge => hb ⟨n, hge, hn⟩)

variable (M : X × ℕ → ℕ → Bool)

/-- Search for a witness to one row of the matrix. -/
def witness (p : X × ℕ) : Part ℕ :=
  Nat.rfindOpt fun t => cond (M p t) (some 0) none

theorem witness_dom (p : X × ℕ) :
    (witness M p).Dom ↔ ∃ t, M p t = true := by
  rw [witness, Nat.rfindOpt_dom]
  apply exists_congr
  intro t
  cases M p t <;> simp

/-- On input n, search the first n rows in sequence. -/
def verifyRows (x : X) (n : ℕ) : Part ℕ :=
  Nat.rec (motive := fun _ => Part ℕ) (Part.some 0)
    (fun i prev => prev.bind fun _ => witness M (x, i)) n

theorem verifyRows_dom (x : X) (n : ℕ) :
    (verifyRows M x n).Dom ↔ ∀ i < n, ∃ t, M (x, i) t = true := by
  induction n with
  | zero => exact iff_of_true trivial (by simp)
  | succ n ih =>
    change ((verifyRows M x n).bind fun _ => witness M (x, n)).Dom ↔ _
    have hb : ((verifyRows M x n).bind fun _ => witness M (x, n)).Dom ↔
        (verifyRows M x n).Dom ∧ (witness M (x, n)).Dom :=
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [hb, ih, witness_dom]
    constructor
    · rintro ⟨prev, last⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact prev i hi
      · exact last
    · exact fun h => ⟨fun i hi => h i (by omega), h n (Nat.lt_succ_self n)⟩

variable [Primcodable X] {M}

theorem witness_partrec (hM : Computable₂ M) : Partrec (witness M) :=
  Partrec.rfindOpt (f := fun p t => cond (M p t) (some 0) none)
    (Computable.cond hM (const (some 0)) (const none))

theorem verifyRows_partrec (hM : Computable₂ M) : Partrec₂ (verifyRows M) := by
  let next (p : X × ℕ) (u : ℕ × ℕ) := witness M (p.1, u.1)
  have hc : Partrec₂ next :=
    (witness_partrec hM).comp ((fst.comp fst).pair (fst.comp snd))
  exact Partrec.nat_rec (snd (α := X) (β := ℕ)) (const 0).partrec hc

/-- For a partial recursive family, specialize one program to any input x.
The returned map from x to program codes is computable. -/
theorem specialize_program {f : X → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ g : X → Code, Computable g ∧ ∀ x n, (g x).eval n = f x n := by
  unfold Partrec₂ Partrec at hf
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  refine ⟨fun x => Code.curry c (Encodable.encode x),
    Code.primrec₂_curry.to_comp.comp (const c) Primrec.encode.to_comp, ?_⟩
  intro x n
  rw [Code.eval_curry, hc]
  change ((↑(Encodable.decode (α := X × ℕ) (Encodable.encode (x, n))) : Part (X × ℕ)).bind
    (fun p => (f p.1 p.2).map Encodable.encode)) = f x n
  simp [Encodable.encodek, Part.map_id']

theorem specialize_domain {f : X → ℕ → Part ℕ} (hf : Partrec₂ f) :
    ∃ g : X → Code, Computable g ∧ ∀ x n, ((g x).eval n).Dom ↔ (f x n).Dom := by
  obtain ⟨g, hg, he⟩ := specialize_program hf
  exact ⟨g, hg, fun x n => by rw [he]⟩

/-- The uniform reduction from Π₂ to INF, including program specialization. -/
theorem piTwo_to_inf (hM : Computable₂ M) :
    ∃ g : X → Code, Computable g ∧
      ∀ x, (∀ i, ∃ t, M (x, i) t = true) ↔ InfDomain (g x) := by
  obtain ⟨g, hg, he⟩ := specialize_domain (verifyRows_partrec hM)
  refine ⟨g, hg, fun x => ?_⟩
  constructor
  · intro rows b
    exact ⟨b, le_rfl, (he x b).mpr ((verifyRows_dom M x b).mpr fun i _ => rows i)⟩
  · intro inf i
    obtain ⟨n, hn, hdom⟩ := inf (i + 1)
    exact (verifyRows_dom M x n).mp ((he x n).mp hdom) i hn

/-- Ordinary program codes for all the nonadaptive questions. -/
def InfTable (P : X → Prop) : Prop :=
  ∃ (count : X → ℕ) (program : X × ℕ → Code) (rule : X → List Bool → Bool),
    Computable count ∧ Computable program ∧ Computable₂ rule ∧
    ∀ x, P x ↔ rule x (replies (count x) (fun q => InfDomain (program (x, q)))) = true

theorem PiTwoTable.to_inf {P : X → Prop} (ht : PiTwoTable P) : InfTable P := by
  obtain ⟨count, matrix, rule, hc, hm, hr, h⟩ := ht
  obtain ⟨program, hp, he⟩ := piTwo_to_inf hm
  refine ⟨count, program, rule, hc, hp, hr, fun x => ?_⟩
  have eq : (fun q => ∀ n, ∃ t, matrix ((x, q), n) t = true) =
      fun q => InfDomain (program (x, q)) :=
    funext fun q => propext (he (x, q))
  rw [h, eq]

/-- A bounded evaluation certificate for a halting input above a bound. -/
def haltTest (p : Code × ℕ) (u : ℕ) : Bool :=
  let v := Nat.unpair u
  decide (p.2 ≤ v.1) && (Code.evaln v.2 p.1 v.1).isSome

theorem haltTest_computable : Computable₂ haltTest := by
  apply Computable₂.mk
  have n : Computable fun t : (Code × ℕ) × ℕ => (Nat.unpair t.2).1 :=
    fst.comp (unpair.comp snd)
  have k : Computable fun t : (Code × ℕ) × ℕ => (Nat.unpair t.2).2 :=
    snd.comp (unpair.comp snd)
  exact Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) n)
    (Primrec.option_isSome.to_comp.comp
      (Code.primrec_evaln.to_comp.comp ((k.pair (fst.comp fst)).pair n)))

theorem inf_iff_piTwo (c : Code) :
    InfDomain c ↔ ∀ b, ∃ u, haltTest (c, b) u = true := by
  constructor
  · intro h b
    obtain ⟨n, hn, hd⟩ := h b
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    refine ⟨Nat.pair n k, ?_⟩
    have hs : (Code.evaln k c n).isSome := Option.isSome_iff_exists.mpr ⟨x, hk⟩
    simp [haltTest, hn, hs]
  · intro h b
    obtain ⟨u, hu⟩ := h b
    simp only [haltTest, Bool.and_eq_true, decide_eq_true_iff] at hu
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hu.2
    exact ⟨_, hu.1, Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound hx⟩⟩

theorem InfTable.to_piTwo {P : X → Prop} (ht : InfTable P) : PiTwoTable P := by
  obtain ⟨count, program, rule, hc, hp, hr, h⟩ := ht
  let matrix (q : (X × ℕ) × ℕ) := haltTest (program q.1, q.2)
  have hm : Computable₂ matrix :=
    haltTest_computable.comp ((hp.comp (fst.comp fst)).pair (snd.comp fst)) snd
  refine ⟨count, matrix, rule, hc, hm, hr, fun x => ?_⟩
  have eq : (fun q => InfDomain (program (x, q))) =
      fun q => ∀ n, ∃ t, matrix ((x, q), n) t = true :=
    funext fun q => propext (inf_iff_piTwo (program (x, q)))
  rw [h, eq]

end Inf

section Codes

open Nat.Partrec (Code)
open Computable

variable [Primcodable X] (O : Oracle)

/-- A family of Boolean answers has uniformly produced INF indices. -/
def HasIndices (R : X → Bool) : Prop :=
  ∃ g : X → Code, Computable g ∧ ∀ x, R x = true ↔ InfDomain (g x)

theorem Oracle.indices {M : X → ℕ → ℕ → Bool}
    (hM : Computable₂ fun p : X × ℕ => M p.1 p.2) :
    HasIndices fun x => O.ask (M x) := by
  obtain ⟨g, hg, he⟩ := piTwo_to_inf hM
  refine ⟨g, hg, fun x => ?_⟩
  have hc : Computable₂ (M x) := hM.comp ((const x).pair fst) snd
  exact (O.spec _ hc).trans (he x)

theorem Oracle.all_indices {T : X → ℕ → Bool} (hT : Computable₂ T) :
    HasIndices fun x => O.all (T x) :=
  O.indices (M := fun x n _ => T x n) (hT.comp (fst.comp fst) (snd.comp fst))

theorem Oracle.existsAll_indices {M : X → ℕ → ℕ → Bool}
    (hM : Computable₂ fun p : X × ℕ => M p.1 p.2) :
    HasIndices fun x => !(O.existsAll (M x)) := by
  simp only [Oracle.existsAll, Bool.not_not]
  exact O.indices (M := fun x n t => !(M x n t)) (Primrec.not.to_comp.comp hM)

theorem threshold_indices {T : X × ℕ → ℕ → Bool} (hT : Computable₂ T) :
    HasIndices fun p : X × ℕ => O.all (cutTest (fun i => T (p.1, i)) p.2) := by
  apply Oracle.all_indices
  apply Computable₂.mk
  have i : Computable fun t : (X × ℕ) × ℕ => (Nat.unpair t.2).1 := fst.comp (unpair.comp snd)
  exact Primrec.not.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) i)
    (hT.comp ((fst.comp fst).pair i) (snd.comp (unpair.comp snd))))

variable [DecidableEq Q] [Primcodable Q] (q₀ : Q) {D : X × ℕ → Q → Q}

/-- Rank questions use the complement of an INF answer. The program
generator is computable jointly in the machine and proposed rank. -/
theorem rank_indices (hD : Computable₂ D) :
    HasIndices fun p : X × ℕ => !(O.existsAll (checkList (fun i => D (p.1, i)) q₀ p.2)) := by
  apply Oracle.existsAll_indices
  apply Computable₂.mk
  exact checkList_family q₀ hD (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
    (snd.comp fst) snd

/-- The individual list tests use the machine, rank and candidate code. -/
theorem list_indices (hD : Computable₂ D) :
    HasIndices fun p : (X × ℕ) × ℕ =>
      O.all (checkList (fun i => D (p.1.1, i)) q₀ p.1.2 p.2) := by
  apply Oracle.all_indices
  apply Computable₂.mk
  exact checkList_family q₀ hD (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
    (snd.comp fst) snd

/-- Infinitely recurring states also have uniformly produced INF indices. -/
theorem recurrent_indices (hD : Computable₂ D) :
    HasIndices fun p : (X × Start Q) × Q =>
      O.ask (recurringTest (fun i => D (p.1.1, i)) p.1.2 p.2) := by
  apply Oracle.indices
  apply Computable₂.mk
  exact Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) snd)
    (Primrec.eq.decide.to_comp.comp
      (run_family hD (fst.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp (fst.comp fst))) snd)
      (snd.comp (fst.comp fst)))

end Codes



section Programs

/-! ### Generating ordinary decider programs -/

open Nat.Partrec (Code)
open Computable

variable [DecidableEq Q]

/-- Encode a stage and a table index in one natural. This allows program
specialization in the whole table, including its length. -/
def tryEntry (L : Table Q) (p : Start Q) (c : ℕ) : Option ℕ :=
  let v := Nat.unpair c
  L[v.2]?.bind fun d =>
    if Meet δ p d.1 v.1 then some d.2.toNat else none

def tableEval (L : Table Q) (p : Start Q) : Part ℕ :=
  Nat.rfindOpt (tryEntry δ L p)

/-- The coded search halts and returns exactly zero or one. -/
theorem tableEval_eq {L : Table Q} (h : Valid δ F L) (p : Start Q) :
    tableEval δ L p = Part.some (answer δ F p).toNat := by
  have dom : (tableEval δ L p).Dom := by
    obtain ⟨d, hd, t, hm⟩ := h.covers p
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hd
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair t i, d.2.toNat, ?_⟩
    simp [tryEntry, List.getElem?_eq_getElem hi, he, hm]
  have hmem := Part.get_mem dom
  obtain ⟨c, hc⟩ := Nat.rfindOpt_spec hmem
  rw [tryEntry, Option.mem_def, Option.bind_eq_some_iff] at hc
  obtain ⟨d, hd, hb⟩ := hc
  have hL : d ∈ L := List.mem_of_getElem? hd
  split at hb
  · rename_i hm
    have merge : Merge δ p d.1 := ⟨_, hm⟩
    have ha : d.2 = answer δ F p := by
      rw [h.sound d hL, answer, answer, merge.recurrent_eq]
    rw [← ha, Option.some.inj hb]
    exact Part.eq_some_iff.mpr hmem
  · contradiction

variable [Primcodable Q] [Primcodable X] {D : X × ℕ → Q → Q}

theorem tryEntry_family (hD : Computable₂ D)
    {Y : Type} [Primcodable Y] {x : Y → X} {L : Y → Table Q} {p : Y → Start Q} {c : Y → ℕ}
    (hx : Computable x) (hL : Computable L) (hp : Computable p) (hc : Computable c) :
    Computable fun y => tryEntry (fun i => D (x y, i)) (L y) (p y) (c y) := by
  have ht := fst.comp (unpair.comp hc)
  have he := Computable.list_getElem?.comp hL (snd.comp (unpair.comp hc))
  unfold tryEntry
  apply he.option_bind
  apply Computable₂.mk
  have hb : Computable Bool.toNat := (Primrec.dom_finite _).to_comp
  exact ((meet_family hD (hx.comp fst) (hp.comp fst) (fst.comp snd) (ht.comp fst)).cond
    (option_some.comp (hb.comp (snd.comp snd))) (const none)).of_eq
      fun _ => by simp [Bool.cond_decide]

/-- Given computable transition and prefix algorithms, one ordinary
computable generator takes the machine parameter and finite table to
a program. The table can be supplied by `compileTable`. The output
program uses no oracle and is total on all inputs for any valid table. -/
theorem decider_programs {start : X × ℕ → Start Q}
    (hD : Computable₂ D) (hs : Computable start) :
    ∃ g : X × Table Q → Code, Computable g ∧
      ∀ x L G, Valid (fun i => D (x, i)) G L → ∀ n,
        (g (x, L)).eval n =
          Part.some (answer (fun i => D (x, i)) G (start (x, n))).toNat := by
  let f (z : X × Table Q) (n : ℕ) :=
    tableEval (fun i => D (z.1, i)) z.2 (start (z.1, n))
  have hf : Partrec₂ f := by
    let trial (p : (X × Table Q) × ℕ) :=
      tryEntry (fun i => D (p.1.1, i)) p.1.2 (start (p.1.1, p.2))
    have ht : Computable₂ trial :=
      tryEntry_family hD (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
        (hs.comp ((fst.comp (fst.comp fst)).pair (snd.comp fst))) snd
    exact Partrec.rfindOpt ht
  obtain ⟨g, hg, he⟩ := specialize_program hf
  exact ⟨g, hg, fun x L G hv n => (he (x, L) n).trans (tableEval_eq _ G hv _)⟩

end Programs

end FixedQuery.Runs
