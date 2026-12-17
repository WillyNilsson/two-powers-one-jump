import Extensions.Terms
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Arithmetic can be presented with a single unary squares predicate.
First recover the graph of multiplication. Then use Gödel's beta lemma
to define the two exponential graphs without an external oracle. -/
namespace Extensions.Arithmetic

open FixedQuery Formula Clock Terms Substitution Pooling

def sq (i : ℕ) := i*i
def arithmetic := single (fun x => ∃ i, x = sq i)

variable {X : Type} {E u v w : X → ℕ}

private theorem square (h : Var E u) (k : Var E v) :
    Form arithmetic E (fun _ x => v x = sq (u x)) := by
  suffices q : Form arithmetic E (fun _ x =>
      ∃ z, Adjacent sq (v x) z ∧ z = v x + u x*2 + 1) by
    apply q.change
    intro _ x
    have mono : StrictMono sq := strictMono_nat_of_lt_succ fun i => by
      unfold sq
      nlinarith
    simp only [adjacent mono]
    constructor
    · rintro ⟨_,⟨i,e,rfl⟩,eq⟩
      have step : sq (i+1) = sq i+i*2+1 := by unfold sq; ring
      have : i = u x := by omega
      exact this ▸ e
    · intro a
      exact ⟨_,⟨_,a,rfl⟩,by rw [a]; unfold sq; ring⟩
  apply Form.ex
  apply (adjacentF (f := sq) (fun a => (arg arithmetic a).member 3 (.inl rfl)) k.up top).and
  exact (((arg arithmetic k.up).add ((arg arithmetic h.up).scale 2)).add (num _ _ 1)).eqVar top

/-- Polarization recovers the full multiplication graph. -/
theorem multiplication : Graph arithmetic Nat.mul := by
  intro X E u v w a b c
  suffices q : Form arithmetic E (fun _ x => ∃ s t p r,
      u x + v x = s ∧ t = sq s ∧ p = sq (u x) ∧ r = sq (v x) ∧ t = p+r+w x*2) by
    apply q.change
    intro n x
    constructor
    · rintro ⟨_,_,_,_,rfl,rfl,rfl,rfl,e⟩
      unfold sq at e
      change w x = u x * v x
      nlinarith
    · intro e
      change w x = u x * v x at e
      exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,by rw [e]; unfold sq; ring⟩
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply Form.ex
  apply (a.up.up.up.up.add b.up.up.up.up top.up.up.up).and
  apply (square top.up.up.up top.up.up).and
  apply (square a.up.up.up.up top.up).and
  apply (square b.up.up.up.up top).and
  exact (((arg arithmetic top.up).add (arg arithmetic top)).add
    ((arg arithmetic c.up.up.up.up).scale 2)).eqVar top.up.up

private theorem remainder (s : Term arithmetic E u) (t : Term arithmetic E v) :
    Term arithmetic E (fun x => u x % (v x+1)) := by
  intro Y D f e a ha
  have su : Term arithmetic D (fun y => u (f y)) :=
    fun _ _ g eg => s (fun z => f (g z)) (fun _ h => eg _ (e _ h))
  have tv : Term arithmetic D (fun y => v (f y)) :=
    fun _ _ g eg => t (fun z => f (g z)) (fun _ h => eg _ (e _ h))
  suffices q : Form arithmetic D (fun _ y => a y < v (f y)+1 ∧
      ∃ k, u (f y) = a y + (v (f y)+1)*k) by
    apply q.change
    intro n y
    dsimp only
    constructor
    · rintro ⟨lt,k,eq⟩
      rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    · intro eq
      rw [eq]
      exact ⟨Nat.mod_lt _ (by omega),_,(Nat.mod_add_div _ _).symm⟩
  have m := tv.add (num _ _ 1)
  apply ((arg arithmetic ha).lt m).and
  apply Form.ex
  exact su.up.eq ((arg arithmetic ha.up).add (m.up.comp (arg arithmetic top) multiplication))

private def get (a c i : ℕ) := a % ((i+1)*c+1)

private theorem getF (a : Var E u) (c : Var E v) (i : Term arithmetic E w) :
    Term arithmetic E (fun x => get (u x) (v x) (w x)) :=
  remainder (arg arithmetic a) ((i.add (num _ _ 1)).comp (arg arithmetic c) multiplication)

private theorem code (b n z : ℕ) :
    (∃ a c, get a c 0 = 1 ∧ get a c n = z ∧
      ∀ i < n, get a c (i+1) = get a c i * b) ↔ z = b^n := by
  constructor
  · rintro ⟨a,c,init,finish,step⟩
    have eq (i) (hi : i ≤ n) : get a c i = b^i := by
      induction i with
      | zero => simpa using init
      | succ i ih => rw [step i hi,ih (by omega),pow_succ]
    exact finish.symm.trans (eq n le_rfl)
  · rintro rfl
    let l := (List.range (n+1)).map fun i => b^i
    let d := Nat.unbeta l
    have eq (i) (hi : i ≤ n) : get d.unpair.1 d.unpair.2 i = b^i := by
      have len : i < l.length := by simp [l]; omega
      have e := Nat.beta_unbeta_coe l ⟨i,len⟩
      exact e.trans (by simp [l])
    refine ⟨_,_,(eq 0 (by omega)).trans (pow_zero _),eq n le_rfl,?_⟩
    intro i hi
    rw [eq _ hi,eq _ hi.le,pow_succ]

theorem exponential (b : ℕ) (n : Var E u) (z : Var E v) :
    Form arithmetic E (fun _ x => v x = b^(u x)) := by
  simp only [← code]
  apply Form.ex
  apply Form.ex
  apply ((getF top.up top (num _ _ 0)).eq (num _ _ 1)).and
  apply ((getF top.up top (arg arithmetic n.up.up)).eq (arg arithmetic z.up.up)).and
  apply Form.all
  apply (top.lt n.up.up.up).imp
  have i := arg arithmetic (top (E := push (push E)))
  exact (getF top.up.up top.up (i.add (num _ _ 1))).eq
    ((getF top.up.up top.up i).scale b)

theorem exposed : Exposes arithmetic := by
  refine ⟨fun n z => exponential 2 n z,?_⟩
  apply close
  apply Form.ex
  exact exponential 3 top atTop.up

theorem enumerable {P : ℕ → Prop} (hp : REPred P) : Translates (single P) arithmetic :=
  single_tr (universal exposed hp)

end Extensions.Arithmetic
