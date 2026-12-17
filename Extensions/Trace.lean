import Extensions.Words
import OAI.NumberTheory.SingleFold.RecursiveEnumeration

/-! A row is a marker, one state letter, and one letter per register.
Numerical values are represented by b times 2^(v+1), leaving b for
the marker. Syntactic predicates never quantify over exponents. -/
namespace Extensions.Trace

open OAI.SingleFold Counter Words Pooling

def advance (b c y : ℕ) : ℕ → ℕ → Prop
  | 0, z => y = z
  | i+1, z => ∃ w, Words.next b c y w ∧ advance b c w i z

def cell (b c y i x : ℕ) := ∃ z, advance b c y i z ∧ token b c z x

variable {b c y z w i : ℕ}

theorem advance_unique (a : advance b c y i z) (d : advance b c y i w) : z = w := by
  induction i generalizing y with
  | zero => rw [advance] at a d; exact a.symm.trans d
  | succ i ih =>
    rw [advance] at a d
    obtain ⟨p,hp,ap⟩ := a
    obtain ⟨q,hq,aq⟩ := d
    obtain rfl := next_unique hp hq
    exact ih ap aq

theorem advance_pos (a : advance b c y i z) (pos : 0 < i) : y < z := by
  induction i generalizing y with
  | zero => omega
  | succ i ih =>
    rw [advance] at a
    obtain ⟨p,hp,e⟩ := a
    rcases Nat.eq_zero_or_pos i with rfl|h
    · rw [advance] at e; exact e ▸ hp.1
    exact hp.1.trans (ih e h)

theorem cell_unique (hc : power 2 c) {x x' : ℕ}
    (a : cell b c y i x) (d : cell b c y i x') : x = x' := by
  obtain ⟨z,l,p⟩ := a
  obtain ⟨w,r,q⟩ := d
  obtain rfl := advance_unique l r
  exact unique hc p q

def letter (b v : ℕ) := b*2^(v+1)
noncomputable def idx {I : Type} [Fintype I] (i : I) := (Fintype.equivFin I i).val
def width (J : Type) [Fintype J] := Fintype.card J + 2

theorem letter_eq (hb : 0 < b) {u v : ℕ} (e : letter b u = letter b v) : u = v := by
  have eq := Nat.eq_of_mul_eq_mul_left hb e
  exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) eq)

theorem letter_step (b v : ℕ) : letter b (v+1) = letter b v + letter b v := by
  unfold letter
  rw [pow_succ _ (v+1),← Nat.mul_assoc,Nat.mul_two]

variable {Q J : Type} [Fintype Q] [Fintype J]

def state (b c y : ℕ) (q : Q) := cell b c y 1 (letter b (idx q))
def reg (b c y : ℕ) (j : J) (x : ℕ) := cell b c y (idx j+2) x
def row (b c y : ℕ) (a : Cfg Q J) :=
  state b c y a.state ∧ ∀ j, reg b c y j (letter b (a.value j))

theorem state_unique (hb : 0 < b) (hc : power 2 c) {q p : Q}
    (a : state b c y q) (d : state b c y p) : q = p :=
  (Fintype.equivFin Q).injective (Fin.ext (letter_eq hb (cell_unique hc a d)))

def follow (b c y z : ℕ) (p : Q) (rule : J → ℕ → ℕ → Prop) :=
  state b c z p ∧ ∀ j : J, ∀ x, reg b c y j x → ∃ v, reg b c z j v ∧ rule j x v

def keep (_ : J) (x v : ℕ) := v = x

variable [DecidableEq J]
def raise (j i : J) (x v : ℕ) := if i = j then v = x+x else v = x
def lower (j i : J) (x v : ℕ) := if i = j then x = v+v else v = x

def instruction (b c y z : ℕ) (q : Q) : Instr Q J → Prop
  | .halt => follow b c y z q (keep (J := J))
  | .inc j p => follow b c y z p (raise j)
  | .test j p d => ∀ x, reg b c y j x →
      if x = b+b then follow b c y z p (keep (J := J)) else follow b c y z d (lower j)

def transition (M : Machine Q J) (b c y z : ℕ) :=
  ∀ q, state b c y q → instruction b c y z q (M.instr q)

omit [DecidableEq J] in
private theorem follow_iff {a : Cfg Q J} (hc : power 2 c) (h : row b c y a)
    (p : Q) (rule : J → ℕ → ℕ → Prop) (d : J → ℕ)
    (spec : ∀ i v, rule i (letter b (a.value i)) v ↔ v = letter b (d i)) :
    follow b c y z p rule ↔ row b c z (⟨p,d⟩ : Cfg Q J) := by
  unfold follow row
  constructor
  · rintro ⟨s,r⟩
    refine ⟨s,fun j => ?_⟩
    obtain ⟨v,hv,e⟩ := r j _ (h.2 j)
    exact (spec j v).mp e ▸ hv
  · rintro ⟨s,r⟩
    refine ⟨s,fun j x gx => ?_⟩
    obtain rfl := cell_unique hc gx (h.2 j)
    exact ⟨_,r j,(spec j _).mpr rfl⟩

theorem transition_iff (M : Machine Q J) {a : Cfg Q J}
    (hb : 0 < b) (hc : power 2 c) (h : row b c y a) :
    transition M b c y z ↔ row b c z (Counter.next M a) := by
  have choose : transition M b c y z ↔ instruction b c y z a.state (M.instr a.state) := by
    refine ⟨fun f => f _ h.1,fun f q hq => ?_⟩
    obtain rfl := state_unique hb hc hq h.1
    exact f
  rw [choose,Counter.next]
  cases M.instr a.state with
  | halt =>
    exact follow_iff hc h _ _ a.value (fun _ _ => Iff.rfl)
  | inc j p =>
    apply follow_iff hc h
    intro i v
    by_cases e : i=j
    · simp [e,raise,letter_step]
    · simp [e,raise]
  | test j p d =>
    simp only [instruction]
    have unique (x) (hx : reg b c y j x) : x = letter b (a.value j) := cell_unique hc hx (h.2 j)
    have zero : letter b (a.value j) = b+b ↔ a.value j = 0 := by
      have eq : letter b 0 = b+b := by simp [letter,Nat.mul_two]
      rw [← eq]
      exact ⟨letter_eq hb,fun e => by rw [e]⟩
    by_cases e : a.value j = 0
    · rw [if_pos e,← follow_iff hc h p (keep (J := J)) a.value (fun _ _ => Iff.rfl)]
      exact ⟨fun r => by simpa only [zero.mpr e,if_true] using r _ (h.2 j),
        fun r x hx => by rw [unique x hx,if_pos (zero.mpr e)]; exact r⟩
    · have ne := mt zero.mp e
      rw [if_neg e]
      have spec (i : J) (v : ℕ) : lower j i (letter b (a.value i)) v ↔
          v = letter b (Function.update a.value j (a.value j - 1) i) := by
        by_cases ij : i = j
        · subst i
          simp only [lower,if_true,Function.update_self]
          have eq := letter_step b (a.value j-1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ a.value j)] at eq
          omega
        · simp [lower,ij]
      rw [← follow_iff hc h d _ _ spec]
      exact ⟨fun r => by simpa only [if_neg ne] using r _ (h.2 j),
        fun r x hx => by rw [unique x hx,if_neg ne]; exact r⟩

end Extensions.Trace
