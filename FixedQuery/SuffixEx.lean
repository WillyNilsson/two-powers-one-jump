import FixedQuery.Suffix
import FixedQuery.Reach

/-!
# Existential projection for a reader with a fixed tail

Before the cut, the new state remembers the child run with no new mark,
and the set of runs with exactly one new mark. After the cut, older
variables have no more marks. A first mark there is a reachability test
along the unmarked run, with the child's answer evaluated one step later.
-/

namespace FixedQuery.Suffix
open Local Computable
open scoped Classical

variable {C V Q : Type}

private abbrev Summary (Q : Type) := Q × (Q → Prop)

private def insertBit (l : Letter C V) (b : Bool) : Letter C (Option V) :=
  (l.1, push b l.2)

private def advance (step : Letter C (Option V) → Q → Q)
    (l : Letter C V) (s : Summary Q) : Summary Q :=
  (step (insertBit l false) s.1, fun r =>
    r = step (insertBit l true) s.1 ∨
      ∃ v, s.2 v ∧ step (insertBit l false) v = r)

private def history (step : Letter C (Option V) → Q → Q) (q : Q)
    (w : ℕ → C → Bool) (ρ : V → ℕ) (n : ℕ) : Summary Q :=
  Runs.state (advance step) (q,fun _ => False) (marks w ρ) n

private def child (step : Letter C (Option V) → Q → Q) (q : Q)
    (w : ℕ → C → Bool) (ρ : V → ℕ) (k n : ℕ) : Q :=
  Runs.state step q (marks w (push k ρ)) n

private theorem next (step : Letter C (Option V) → Q → Q) (q : Q)
    (w : ℕ → C → Bool) (ρ : V → ℕ) (k n : ℕ) :
    child step q w ρ k (n+1) =
      step (insertBit (marks w ρ n) (decide (k = n))) (child step q w ρ k n) := by
  have he : marks w (push k ρ) n = insertBit (marks w ρ n) (decide (k = n)) := by
    refine Prod.ext rfl (funext ?_)
    rintro (_|v) <;> rfl
  unfold child
  rw [Runs.state_next, he]

private theorem history_spec (step : Letter C (Option V) → Q → Q) (q : Q)
    (w : ℕ → C → Bool) (ρ : V → ℕ) (n : ℕ) :
    (∀ k ≥ n, child step q w ρ k n = (history step q w ρ n).1) ∧
    ∀ r, (history step q w ρ n).2 r ↔ ∃ k < n, child step q w ρ k n = r := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl,fun _ => ?_⟩
    exact ⟨False.elim,fun ⟨_,hk,_⟩ => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    have hs : history step q w ρ (n+1) =
        advance step (marks w ρ n) (history step q w ρ n) := Runs.state_next _ _ _ _
    rw [hs]
    constructor
    · intro k hk
      rw [next, ih.1 k (by omega), decide_eq_false (by omega : k ≠ n)]
      rfl
    · intro r
      constructor
      · rintro (rfl|⟨v,hv,rfl⟩)
        · exact ⟨n,by omega,by rw [next,ih.1 n le_rfl,decide_eq_true rfl]⟩
        · obtain ⟨k,hk,rfl⟩ := (ih.2 v).mp hv
          exact ⟨k,by omega,by rw [next,decide_eq_false hk.ne]⟩
      · rintro ⟨k,hk,rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|rfl
        · exact .inr ⟨_,(ih.2 _).mpr ⟨k,hl,rfl⟩,by rw [next,decide_eq_false hl.ne]⟩
        · exact .inl (by rw [next,ih.1 k le_rfl,decide_eq_true rfl])

private def tick (u : ℕ → C → Bool) (step : Letter C (Option V) → Q → Q)
    (b : Bool) (t : ℕ) : Q → Q :=
  step (insertBit (u t, fun _ => false) b)

private def hit (u : ℕ → C → Bool) (step : Letter C (Option V) → Q → Q)
    (out : ℕ → Q → Bool) (t : ℕ) (r : Q) : Bool :=
  out (t+1) (tick u step true t r)

variable {u w : ℕ → C → Bool} {ρ : V → ℕ} {n t : ℕ}

private theorem tail_next (step : Letter C (Option V) → Q → Q) (q : Q)
    (hr : ∀ v, ρ v < n) (ht : ∀ k, w (n+k) = u (t+k)) (k i : ℕ) :
    child step q w ρ k (n+i+1) =
      tick u step (decide (k = n+i)) (t+i) (child step q w ρ k (n+i)) := by
  have he : marks w ρ (n+i) = (u (t+i), fun _ => false) :=
    Prod.ext (ht i) (funext fun v => decide_eq_false ((hr v).trans_le (Nat.le_add_right _ _)).ne)
  rw [next,he]
  rfl

private theorem late (step : Letter C (Option V) → Q → Q) (q : Q)
    (hr : ∀ v, ρ v < n) (ht : ∀ k, w (n+k) = u (t+k)) (i k : ℕ) (hk : n+i ≤ k) :
    child step q w ρ k (n+i) =
      walk (tick u step false) t (history step q w ρ n).1 i := by
  induction i with
  | zero => exact (history_spec step q w ρ n).1 k hk
  | succ i ih =>
    rw [← Nat.add_assoc, tail_next step q hr ht, ih (by omega),
      decide_eq_false (by omega : k ≠ n+i), walk]

private theorem late_mark (step : Letter C (Option V) → Q → Q) (q : Q)
    (hr : ∀ v, ρ v < n) (ht : ∀ k, w (n+k) = u (t+k)) (i : ℕ) :
    child step q w ρ (n+i) (n+i+1) =
      tick u step true (t+i) (walk (tick u step false) t (history step q w ρ n).1 i) := by
  rw [tail_next step q hr ht, late step q hr ht i (n+i) le_rfl, decide_eq_true rfl]

private theorem before [Fintype Q] [Primcodable Q] [Primcodable (Q → Prop)]
    (out : ℕ → Q → Bool) (hc : Computable₂ out) :
    ∃ prior : ℕ → (Q → Prop) → Bool, Computable₂ prior ∧
      ∀ t r, prior t r = true ↔ ∃ q, r q ∧ out t q = true := by
  let f (t : ℕ) (r : Q → Prop) (q : Q) := decide (r q) && out t q
  have test (q : Q) : Computable₂ (fun t r => f t r q) :=
    Primrec.and.to_comp.comp
      ((Primrec.dom_finite (fun r : Q → Prop => decide (r q))).to_comp.comp snd)
      (hc.comp fst (const q))
  have scan (L : List Q) : Computable₂ (fun t r => L.any (f t r)) := by
    induction L with
    | nil => exact const false
    | cons q L ih =>
      apply Computable₂.mk
      simp only [List.any_cons]
      exact Primrec.or.to_comp.comp (test q) ih
  obtain ⟨L,_,hL⟩ := Finite.exists_univ_list Q
  refine ⟨_,scan L, fun t r => ?_⟩
  simp [f,hL]

private theorem tick_comp [Fintype C] [Primcodable (C → Bool)] [Fintype Q] [Primcodable Q]
    (hu : Computable u) (step : Letter C (Option V) → Q → Q) (b : Bool) :
    Computable₂ (tick u step b) := by
  let f (p : (C → Bool) × Q) := step (insertBit (p.1,fun _ => false) b) p.2
  exact (Primrec.dom_finite f).to_comp.comp ((hu.comp fst).pair snd)

/-- The set of states reached with one mark handles positions before the
cut. Reachability along the other component handles every later position,
including the cut itself. -/
theorem reads_ex [Fintype C] [Primcodable (C → Bool)]
    (hu : Computable u) {p : Word C (Option V)} (hp : Reads u p) :
    Reads u (.ex p) := by
  obtain ⟨Q,fi,pr,q,step,out,hc,correct⟩ := hp
  let _ : Primcodable (Q → Prop) := Primcodable.ofEquiv _ (Fintype.equivFin _)
  obtain ⟨prior,hprior,pe⟩ := before out hc
  have hh : Computable₂ (hit u step out) :=
    hc.comp (succ.comp fst) (tick_comp hu step true)
  have future := reach (tick u step false) (hit u step out) (tick_comp hu step false) hh
  obtain ⟨after,ha,ae⟩ := ComputablePred.computable_iff.mp future
  let finish (t : ℕ) (s : Summary Q) := prior t s.2 || after (t,s.1)
  have comp : Computable₂ finish :=
    Primrec.or.to_comp.comp (hprior.comp fst (snd.comp snd)) (ha.comp (fst.pair (fst.comp snd)))
  refine ⟨Summary Q,inferInstance,inferInstance,(q,fun _ => False),advance step,finish,
    comp,?_⟩
  intro w ρ n t hr ht
  have early (k : ℕ) (hk : k < n) :
      p.sat w (push k ρ) ↔ out t (child step q w ρ k n) = true :=
    correct w (push k ρ) n t (fun v => by cases v with
      | none => exact hk
      | some v => exact hr v) ht
  have ahead (i : ℕ) : p.sat w (push (n+i) ρ) ↔
      hit u step out (t+i) (walk (tick u step false) t (history step q w ρ n).1 i) = true := by
    have old : ∀ v, push (n+i) ρ v < n+i+1 := by
      rintro (_|v)
      · exact Nat.lt_succ_self _
      · exact (hr v).trans_le (by omega)
    have tail (k) : w (n+i+1+k) = u (t+i+1+k) := by
      rw [show n+i+1+k = n+(i+1+k) by omega, show t+i+1+k = t+(i+1+k) by omega]
      exact ht _
    rw [correct w (push (n+i) ρ) (n+i+1) (t+i+1) old tail]
    change out _ (child step q w ρ (n+i) (n+i+1)) = true ↔ _
    rw [late_mark step q hr ht i]
    rfl
  change (∃ k, p.sat w (push k ρ)) ↔ finish t (history step q w ρ n) = true
  have past := (history_spec step q w ρ n).2
  have future_iff := Iff.of_eq (congrFun ae (t,(history step q w ρ n).1))
  unfold finish
  rw [Bool.or_eq_true,pe,← future_iff]
  constructor
  · rintro ⟨k,hk⟩
    rcases lt_or_ge k n with h|h
    · exact .inl ⟨_,(past _).mpr ⟨k,h,rfl⟩,(early _ h).mp hk⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
      exact .inr ⟨i,(ahead i).mp hk⟩
  · rintro (⟨r,m,ok⟩|⟨i,hi⟩)
    · obtain ⟨k,hk,rfl⟩ := (past r).mp m
      exact ⟨k,(early _ hk).mpr ok⟩
    · exact ⟨n+i,(ahead i).mpr hi⟩

end FixedQuery.Suffix
