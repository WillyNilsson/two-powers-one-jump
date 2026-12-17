import Extensions.Substitution
import Extensions.Pooling

/-! A semantic interface to effective first-order formula construction.
E maps a context to its actual stack code. The external parameter z
may affect syntax, never the stack. -/
namespace Extensions.Formula

open FixedQuery Tarski Substitution Pooling

variable {X : Type} {E : X → ℕ} {a b d : X → ℕ} {P Q : ℕ → X → Prop}

def push (E : X → ℕ) (p : X × ℕ) := Nat.pair p.2 (E p.1)

def Var (E v : X → ℕ) := ∃ i, ∀ x, lookup (E x) i = v x

def Form (S : Signature) (E : X → ℕ) (P : ℕ → X → Prop) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ z x, holds S (g z) (E x) ↔ P z x

theorem top : Var (push E) Prod.snd :=
  ⟨0,fun _ => lookup_pair_zero _ _⟩

theorem Var.up (h : Var E a) : Var (push E) (fun p => a p.1) := by
  obtain ⟨i,e⟩ := h
  exact ⟨i+1,fun p => by simp only [push,lookup_pair_succ,e]⟩

variable {S : Signature}

theorem Form.change (h : Form S E P) (e : ∀ z x, P z x ↔ Q z x) : Form S E Q := by
  obtain ⟨g,c,h⟩ := h
  exact ⟨g,c,fun z x => (h z x).trans (e z x)⟩

theorem Form.and (h : Form S E P) (k : Form S E Q) : Form S E (fun z x => P z x ∧ Q z x) := by
  obtain ⟨g,c,h⟩ := h
  obtain ⟨f,d,k⟩ := k
  exact ⟨_,Emit.conj_comp.to_comp.comp c d,fun _ _ => (conj _ _ _ _).trans (and_congr (h _ _) (k _ _))⟩

theorem Form.not (h : Form S E P) : Form S E (fun z x => ¬P z x) := by
  obtain ⟨g,c,h⟩ := h
  exact ⟨_,neg_pr.to_comp.comp c,fun _ _ => (not_hold _ _ _).trans (not_congr (h _ _))⟩

theorem Form.imp (h : Form S E P) (k : Form S E Q) : Form S E (fun z x => P z x → Q z x) :=
  (h.and k.not).not.change (fun _ _ => by tauto)

theorem Form.branch (h : Form S E P) (k : Form S E Q) {R : ℕ → X → Prop}
    (l : Form S E R) [∀ z x, Decidable (P z x)] :
    Form S E (fun z x => if P z x then Q z x else R z x) :=
  ((h.imp k).and (h.not.imp l)).change (fun z x => by by_cases e : P z x <;> simp [e])

theorem Form.ex {R : ℕ → X → ℕ → Prop}
    (h : Form S (push E) (fun z p => R z p.1 p.2)) : Form S E (fun z x => ∃ y, R z x y) := by
  obtain ⟨g,c,h⟩ := h
  exact ⟨_,Emit.ex_comp.to_comp.comp c,fun z x =>
    (Substitution.ex _ _ _).trans (exists_congr fun y => h z (x,y))⟩

theorem Form.all {R : ℕ → X → ℕ → Prop}
    (h : Form S (push E) (fun z p => R z p.1 p.2)) : Form S E (fun z x => ∀ y, R z x y) :=
  (Form.ex (R := fun z x y => ¬ R z x y) h.not).not.change (fun _ _ => by simp)

theorem Form.finite {I : Type} [Fintype I] {R : ℕ → X → I → Prop}
    (h : ∀ i, Form S E (fun z x => R z x i)) : Form S E (fun z x => ∀ i, R z x i) := by
  classical
  suffices H : ∀ s : Finset I, Form S E (fun z x => ∀ i ∈ s, R z x i) from
    (H Finset.univ).change (fun _ _ => by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Computable.const (neg 0),fun z x => by rw [not_hold,holds]; simp⟩
  | @insert j s _ ih => exact ((h j).and ih).change (fun z x => by simp)

theorem le_spec (S : Signature) (i j x : ℕ) : holds S (Emit.le i j) x ↔ lookup x i ≤ lookup x j := by
  rw [Emit.le,holds]
  simp [atomic]

theorem eq_spec (S : Signature) (i j x : ℕ) : holds S (Emit.eq i j) x ↔ lookup x i = lookup x j := by
  rw [Emit.eq,conj,le_spec,le_spec,le_antisymm_iff]

theorem Var.eq (h : Var E a) (k : Var E b) : Form S E (fun _ x => a x = b x) := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := k
  exact ⟨_,Computable.const (Emit.eq i j),fun _ _ => by rw [eq_spec,e,f]⟩

theorem Var.le (h : Var E a) (k : Var E b) : Form S E (fun _ x => a x ≤ b x) := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := k
  exact ⟨_,Computable.const (Emit.le i j),fun _ _ => by rw [le_spec,e,f]⟩

theorem Var.lt (h : Var E a) (k : Var E b) : Form S E (fun _ x => a x < b x) :=
  (k.le h).not.change (fun _ _ => not_le)

theorem Var.add (h : Var E a) (k : Var E b) (l : Var E d) :
    Form S E (fun _ x => a x + b x = d x) := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := k
  obtain ⟨m,u⟩ := l
  exact ⟨_,Computable.const (Emit.add i j m),fun _ _ => by rw [Substitution.add,e,f,u]⟩

theorem Var.sumEq (h : Var E d) (k : Var E a) (l : Var E b) :
    Form S E (fun _ x => d x = a x + b x) := (k.add l h).change (fun _ _ => eq_comm)

theorem Var.bin (h : Var E a) : Form two E (fun _ x => power 2 (a x)) := by
  obtain ⟨i,e⟩ := h
  exact ⟨_,Computable.const (mem 3 i),fun _ _ => by rw [mem3,e]; rfl⟩

theorem Var.ternary (h : Var E a) : Form two E (fun _ x => power 3 (a x)) := by
  obtain ⟨i,e⟩ := h
  exact ⟨_,Computable.const (mem 7 i),fun _ _ => by rw [mem7,e]; rfl⟩

private theorem product (S : Signature) (z x : ℕ) :
    holds S (Emit.product z) x ↔ lookup x 1 = z * lookup x 0 := by
  induction z generalizing x with
  | zero => rw [Emit.product,Emit.const,holds]; simp [atomic]
  | succ z ih =>
    rw [Emit.product,Emit.next,Substitution.ex,Nat.succ_mul]
    simp only [Substitution.ex,conj,eq_spec,Substitution.add,ih,lookup_pair_zero,lookup_pair_succ]
    constructor
    · rintro ⟨_,_,rfl,h,rfl⟩
      exact h.symm
    · exact fun h => ⟨_,_,rfl,h.symm,rfl⟩

theorem Var.scale (h : Var E a) (k : Var E b) {f : ℕ → ℕ} (hf : Computable f) :
    Form S E (fun z x => a x = b x * f z) := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,g⟩ := k
  let pair := Emit.conj (Emit.eq 1 (i+2)) (Emit.eq 0 (j+2))
  refine ⟨_,Emit.ex_comp.to_comp.comp (Emit.ex_comp.to_comp.comp
    (Emit.conj_comp.to_comp.comp (Computable.const pair) (Emit.product_primrec.to_comp.comp hf))),?_⟩
  intro z x
  simp only [Substitution.ex,conj,pair,eq_spec,product,lookup_pair_zero,lookup_pair_succ,e,g]
  simp [mul_comm]

end Extensions.Formula
