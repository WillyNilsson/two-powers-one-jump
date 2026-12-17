import Extensions.Readout

/-! Adding one exponent graph turns the formula *family* for a counter
machine into one fixed formula with a numerical input. -/
namespace Extensions.Clock

open FixedQuery Tarski Pooling Formula Substitution OAI.SingleFold Counter Trace History Readout Words

variable {S R : Signature} {X : Type} {E : X → ℕ} {a b d : X → ℕ}

/-- A fixed formula whose only relevant free variable is at the top. -/
def Defines (S : Signature) (P : ℕ → Prop) :=
  ∃ k, ∀ x, holds S k x ↔ P (lookup x 0)

def Binary (S : Signature) :=
  ∀ {X : Type} {E u v : X → ℕ}, Var E u → Var E v →
    Form S E (fun _ x => v x = 2^(u x))

structure Exposes (S : Signature) : Prop where
  graph : Binary S
  ternary : Defines S (power 3)

theorem liftForm (tr : Translates R S) {P : ℕ → X → Prop} (h : Form R E P) : Form S E P := by
  obtain ⟨f,hf,ef⟩ := tr
  obtain ⟨g,hg,eg⟩ := h
  exact ⟨_,hf.to_comp.comp hg,fun z x => (ef (g z) (E x)).trans (eg z x)⟩

theorem atTop : Var id (fun x => lookup x 0) := ⟨0,fun _ => rfl⟩

theorem close {P : ℕ → Prop} (h : Form S id (fun _ x => P (lookup x 0))) : Defines S P := by
  obtain ⟨f,_,e⟩ := h
  exact ⟨f 0,e 0⟩

def plug (k i : ℕ) := Emit.ex (Emit.conj (Emit.eq 0 (i+1)) k)

theorem plug_pr (k : ℕ) : Primrec (plug k) := by
  open Primrec in
    have le (p q : ℕ → ℕ) (hp : Primrec p) (hq : Primrec q) :
        Primrec (fun i => Emit.le (p i) (q i)) :=
      code_pr.comp (const 1) (Primrec₂.natPair.comp hp (Primrec₂.natPair.comp hq (const 0)))
    exact Emit.ex_comp.comp (Emit.conj_comp.comp
      (Emit.conj_comp.comp (le _ _ (const 0) succ) (le _ _ succ (const 0))) (const k))

theorem plug_ok {k : ℕ} {P : ℕ → Prop} (e : ∀ x, holds S k x ↔ P (lookup x 0)) (i x : ℕ) :
    holds S (plug k i) x ↔ P (lookup x i) := by
  simp [plug,ex,conj,eq_spec,e,lookup_pair_zero,lookup_pair_succ]

theorem single_tr {P : ℕ → Prop} (h : Defines S P) : Translates (single P) S := by
  obtain ⟨k,e⟩ := h
  exact Substitution.translate (f := fun _ i => plug k i) ((plug_pr k).comp Primrec.snd).to₂ (fun _ i x _ _ _ _ => plug_ok e i x)

theorem pair_tr (hb : Defines S (power 2)) (ht : Defines S (power 3)) :
    Translates two S := by
  obtain ⟨k,e⟩ := hb
  obtain ⟨l,u⟩ := ht
  let f (t i : ℕ) := cond (decide (t=3)) (plug k i) (plug l i)
  have hc : Primrec₂ f :=
    (Primrec.eq.decide.comp Primrec.fst (Primrec.const 3)).cond
      ((plug_pr k).comp Primrec.snd) ((plug_pr l).comp Primrec.snd)
  apply translate hc
  intro t i x _ _ _ _
  by_cases eq : t = 3
  · simp [f,eq,plug_ok e,two,paired]
  · simp [f,eq,plug_ok u,two,paired]

theorem toTwo (h : Exposes S) : Translates two S := by
  have hb : Defines S (power 2) := by
    apply close
    apply Form.ex
    exact h.graph top atTop.up
  exact pair_tr hb h.ternary

theorem literal (S : Signature) (h : Var E a) (k : ℕ) : Form S E (fun _ x => a x = k) := by
  obtain ⟨i,e⟩ := h
  refine ⟨_,Computable.const (Emit.const i k),fun z x => ?_⟩
  rw [Emit.const,holds]
  simp [atomic,e]

theorem plusOne (S : Signature) (h : Var E a) (k : Var E b) :
    Form S E (fun _ x => b x = a x + 1) := by
  suffices q : Form S E (fun _ x => ∃ v, v = 1 ∧ a x + v = b x) from
    q.change (fun _ _ => by simp [eq_comm])
  apply Form.ex
  exact (literal S top 1).and (h.up.add top k.up)

private theorem index (h : Exposes S) (hb : Var E b) (ha : Var E a) (hd : Var E d) :
    Form S E (fun _ x => d x = letter (b x) (a x) ∧ power 2 (b x)) := by
  suffices q : Form S E (fun _ x => ∃ r s t, b x = 2^r ∧ r+a x = s ∧ t = s+1 ∧ d x = 2^t) by
    apply q.change
    intro z x
    constructor
    · rintro ⟨r,_,_,e,rfl,rfl,u⟩
      exact ⟨by rw [u,e,letter,add_assoc,pow_add],r,e⟩
    · rintro ⟨e,r,v⟩
      exact ⟨r,_,_,v,rfl,rfl,by rw [e,v,letter,add_assoc,pow_add _ r]⟩
  apply Form.ex
  apply Form.ex
  apply Form.ex
  exact (h.graph top.up.up hb.up.up.up).and ((top.up.up.add ha.up.up.up top.up).and
    ((plusOne S top.up top).and (h.graph top hd.up.up.up)))

variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]
    {y z : X → ℕ}

/- Only the input cells change when the external parameter becomes a
free variable. Conjoin the base guard to avoid interpreting a fake clock. -/
omit [DecidableEq J] in
private theorem input (h : Exposes S) (hb : Var E b) (hc : Var E d)
    (hy : Var E y) (ha : Var E a) (j : J) :
    Form S E (fun _ x => reg (b x) (d x) (y x) j (letter (b x) (a x)) ∧ power 2 (b x)) := by
  suffices q : Form S E (fun _ x => ∃ v, (v = letter (b x) (a x) ∧ power 2 (b x)) ∧
      reg (b x) (d x) (y x) j v) from q.change (fun _ _ => by simp [and_comm])
  apply Form.ex
  exact (index h hb.up ha.up top).and (liftForm (toTwo h) (regF hb.up hc.up hy.up top j))

private theorem fixed (h : Exposes S) (M : Machine Q J) (slot : J → Bool)
    (hb : Var E b) (hc : Var E d) (hy : Var E y) (hz : Var E z) (ha : Var E a) :
    Form S E (fun _ x => valid M (fun j => cond (slot j) (a x) 0) (b x) (d x) (y x) (z x)) := by
  have tr := toTwo h
  have guarded : Form S E (fun _ x => ∀ j,
      reg (b x) (d x) (y x) j (letter (b x) (cond (slot j) (a x) 0)) ∧ power 2 (b x)) := by
    apply Form.finite
    intro j
    cases slot j with
    | true => exact input h hb hc hy ha j
    | false => exact liftForm tr ((letterF hb hc hy (idx j+2) (Computable.const 0)).and hb.bin)
  have steps : Form S E (fun _ x => ∀ w, y x ≤ w → w < z x → token (b x) (d x) w (b x) →
      ∃ v, v ≤ z x ∧ advance (b x) (d x) w (width J) v ∧ token (b x) (d x) v (b x) ∧
        transition M (b x) (d x) w v) := by
    apply liftForm tr
    apply Form.all
    apply (hy.up.le top).imp
    apply (top.lt hz.up).imp
    apply (tokenF hb.up hc.up top hb.up).imp
    apply Form.ex
    apply (top.le hz.up.up).and
    apply (advanceF hb.up.up hc.up.up top.up top (width J)).and
    apply (tokenF hb.up.up hc.up.up top hb.up.up).and
    exact transitionF hb.up.up hc.up.up top.up top M
  have q := (liftForm tr hb.bin).and ((liftForm tr hc.bin).and
    ((hy.le hz).and ((liftForm tr (tokenF hb hc hy hb)).and
      (((liftForm tr (stateF hb hc hy M.start)).and guarded).and
        ((liftForm tr (stateF hb hc hz M.halt)).and steps)))))
  exact q.change (fun _ x => by
    simp only [valid,row]
    by_cases ok : power 2 (b x) <;> simp [ok])

/-- Every c.e. unary set is individually definable, by a single formula
with one numerical input. -/
theorem universal (h : Exposes S) {P : ℕ → Prop} (hp : REPred P) : Defines S P := by
  open TM2Macro in
    have hv : REPred (fun a : Fin 1 → ℕ => P (a 0)) :=
      Partrec.comp hp (Computable.fin_app.comp Computable.id (Computable.const 0))
    obtain ⟨Q,_,_,M,eq⟩ := exists_counter hv
    let slot (j : Macro.Reg (Reg 1)) := (inputSlot j).isSome
    have entry (n : ℕ) : P n ↔ ∃ b c f l, valid M (fun j => cond (slot j) n 0) b c f l := by
      have e : (fun j => cond (slot j) n 0) = counterInput (fun _ : Fin 1 => n) := by
        funext j
        unfold slot counterInput
        cases inputSlot j <;> rfl
      rw [e,certificate]
      exact eq (fun _ => n)
    apply close
    simp only [entry]
    apply Form.ex
    apply Form.ex
    apply Form.ex
    apply Form.ex
    exact fixed h M slot top.up.up.up top.up.up top.up top atTop.up.up.up.up

end Extensions.Clock
