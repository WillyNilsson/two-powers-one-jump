import Extensions.Formula
import Extensions.History

/-! Emit the local history checks using only first-order addition, order
and the two named predicates. All finite index sets are fixed for the
machine. The numerical input varies through a computable syntax map. -/
namespace Extensions.Readout

open FixedQuery OAI.SingleFold Counter Trace History Formula Words Pooling

variable {X : Type} {E : X → ℕ} {b c y z x : X → ℕ}
    (hb : Var E b) (hc : Var E c) (hy : Var E y) (hz : Var E z) (hx : Var E x)

include hb hc hy hx in
theorem tokenF : Form two E (fun _ u => token (b u) (c u) (y u) (x u)) := by
  apply hy.ternary.and
  apply hx.bin.and
  apply (hb.le hx).and
  apply (hx.lt hc).and
  apply Form.ex
  apply top.bin.and
  apply (hc.up.le top).and
  suffices h : Form two (push E) (fun _ p => ∃ s t, p.2+x p.1 = s ∧ s+x p.1 = t ∧
      s ≤ y p.1 ∧ y p.1 < t) from h.change (fun _ _ => by simp)
  apply Form.ex
  apply Form.ex
  exact (top.up.up.add hx.up.up.up top.up).and ((top.up.add hx.up.up.up top).and
    ((top.up.le hy.up.up.up).and (hy.up.up.up.lt top)))

include hb hc hy in
theorem markF : Form two E (fun _ u => mark (b u) (c u) (y u)) := by
  apply Form.ex
  exact tokenF hb.up hc.up hy.up top

include hb hc hy hz in
theorem nextF : Form two E (fun _ u => Words.next (b u) (c u) (y u) (z u)) := by
  apply (hy.lt hz).and
  apply (markF hb hc hz).and
  apply Form.all
  exact (hy.up.lt top).imp ((top.lt hz.up).imp (markF hb.up hc.up top).not)

include hb hc hy hz in
theorem advanceF (i : ℕ) : Form two E (fun _ u => advance (b u) (c u) (y u) i (z u)) := by
  induction i generalizing X with
  | zero => exact hy.eq hz
  | succ i ih =>
    simp only [advance]
    apply Form.ex
    exact (nextF hb.up hc.up hy.up top).and (ih hb.up hc.up top hz.up)

include hb hc hy hx in
theorem cellF (i : ℕ) : Form two E (fun _ u => cell (b u) (c u) (y u) i (x u)) := by
  apply Form.ex
  exact (advanceF hb.up hc.up hy.up top i).and (tokenF hb.up hc.up top hx.up)

include hb hc hy in
theorem letterF (i : ℕ) {f : ℕ → ℕ} (hf : Computable f) :
    Form two E (fun n u => cell (b u) (c u) (y u) i (letter (b u) (f n))) := by
  have mul := (Separation.primrec_power 2).to_comp.comp (Primrec.succ.to_comp.comp hf)
  suffices h : Form two E (fun n u => ∃ v, v = b u * 2^(f n+1) ∧ cell (b u) (c u) (y u) i v) from
    h.change (fun _ _ => by simp [letter])
  apply Form.ex
  exact (top.scale hb.up mul).and (cellF hb.up hc.up hy.up top i)

variable {Q J : Type} [Fintype Q] [Fintype J]

include hb hc hy in
theorem stateF (q : Q) : Form two E (fun _ u => state (b u) (c u) (y u) q) :=
  letterF hb hc hy 1 (Computable.const (idx q))

include hb hc hy hx in
theorem regF (j : J) : Form two E (fun _ u => reg (b u) (c u) (y u) j (x u)) :=
  cellF hb hc hy hx (idx j+2)

def Rule (r : J → ℕ → ℕ → Prop) := ∀ j, ∀ {A : Type} {e : A → ℕ} {p q : A → ℕ},
    Var e p → Var e q → Form two e (fun _ u => r j (p u) (q u))

include hb hc hy hz in
theorem followF (q : Q) {r : J → ℕ → ℕ → Prop} (hr : Rule r) :
    Form two E (fun _ u => follow (b u) (c u) (y u) (z u) q r) := by
  apply (stateF hb hc hz q).and
  apply Form.finite
  intro j
  apply Form.all
  apply (regF hb.up hc.up hy.up top j).imp
  apply Form.ex
  exact (regF hb.up.up hc.up.up hz.up.up top j).and (hr j top.up top)

omit [Fintype J] in
theorem keepF : Rule (keep (J := J)) := fun _ _ _ _ _ h k => k.eq h

variable [DecidableEq J]

omit [Fintype J] in
theorem raiseF (j : J) : Rule (raise j) := by
  intro i A e p q h k
  by_cases a : i=j
  · simpa only [raise,a,if_true] using k.sumEq h h
  · simpa only [raise,if_neg a] using k.eq h

omit [Fintype J] in
theorem lowerF (j : J) : Rule (lower j) := by
  intro i A e p q h k
  by_cases a : i=j
  · simpa only [lower,a,if_true] using h.sumEq k k
  · simpa only [lower,if_neg a] using k.eq h

include hb hc hy hz in
theorem instructionF (q : Q) (f : Instr Q J) :
    Form two E (fun _ u => instruction (b u) (c u) (y u) (z u) q f) := by
  cases f with
  | halt => exact followF hb hc hy hz q (keepF (J := J))
  | inc j p => exact followF hb hc hy hz p (raiseF j)
  | test j p d =>
    simp only [instruction]
    apply Form.all
    apply (regF hb.up hc.up hy.up top j).imp
    exact (top.sumEq hb.up hb.up).branch (followF hb.up hc.up hy.up hz.up p (keepF (J := J)))
      (followF hb.up hc.up hy.up hz.up d (lowerF j))

include hb hc hy hz in
theorem transitionF (M : Machine Q J) :
    Form two E (fun _ u => transition M (b u) (c u) (y u) (z u)) := by
  apply Form.finite
  intro q
  exact (stateF hb hc hy q).imp (instructionF hb hc hy hz q (M.instr q))

include hb hc hy hz in
theorem validF (M : Machine Q J) (d : ℕ → J → ℕ) (hd : ∀ j, Computable (fun n => d n j)) :
    Form two E (fun n u => valid M (d n) (b u) (c u) (y u) (z u)) := by
  apply hb.bin.and
  apply hc.bin.and
  apply (hy.le hz).and
  apply (tokenF hb hc hy hb).and
  apply Form.and
  · apply (stateF hb hc hy M.start).and
    apply Form.finite
    intro j
    exact letterF hb hc hy (idx j+2) (hd j)
  apply (stateF hb hc hz M.halt).and
  apply Form.all
  apply (hy.up.le top).imp
  apply (top.lt hz.up).imp
  apply (tokenF hb.up hc.up top hb.up).imp
  apply Form.ex
  apply (top.le hz.up.up).and
  apply (advanceF hb.up.up hc.up.up top.up top (width J)).and
  apply (tokenF hb.up.up hc.up.up top hb.up.up).and
  exact transitionF hb.up.up hc.up.up top.up top M

theorem halting [DecidableEq Q] (M : Machine Q J) (d : ℕ → J → ℕ)
    (hd : ∀ j, Computable (fun n => d n j)) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n x, Substitution.holds two (g n) x ↔ Halts M (d n) := by
  change Form two id (fun n _ => Halts M (d n))
  simp only [← certificate]
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply Form.ex
  exact validF top.up.up.up top.up.up top.up top M d hd

end Extensions.Readout
