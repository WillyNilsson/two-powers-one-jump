import FixedQuery.Emission

/-! Section 8, numerical leading blocks. The two systems may have different
arities. The matrix is actual quantifier-free syntax. The only universal
variables are one challenger from each system. All leading fields range
over the naturals, including the two presence and the two tag fields. -/

namespace FixedQuery.Raw
open First

abbrev Vec (n : ℕ) := Fin n → ℕ
variable {n m : ℕ} {I J : Type}

inductive Term (I : Type) where
  | var (i : I)
  | lit (n : ℕ)
  | add (x y : Term I)

def Term.val (ρ : I → ℕ) : Term I → ℕ
  | .var i => ρ i
  | .lit n => n
  | .add x y => x.val ρ + y.val ρ

/-- 'block' is finite conjunction over the indicated fixed arity. -/
inductive Form (I : Type) where
  | eq (x y : Term I)
  | le (x y : Term I)
  | mem (x : Term I)
  | neg (x : Form I)
  | both (x y : Form I)
  | either (x y : Form I)
  | block (n : ℕ) (xs : Fin n → Form I)

def Form.holds (U : ℕ → Prop) (ρ : I → ℕ) : Form I → Prop
  | .eq x y => x.val ρ = y.val ρ
  | .le x y => x.val ρ ≤ y.val ρ
  | .mem x => U (x.val ρ)
  | .neg x => ¬ x.holds U ρ
  | .both x y => x.holds U ρ ∧ y.holds U ρ
  | .either x y => x.holds U ρ ∨ y.holds U ρ
  | .block _ xs => ∀ i, (xs i).holds U ρ

def Term.ren (f : I → J) : Term I → Term J
  | .var x => .var (f x)
  | .lit n => .lit n
  | .add x y => .add (x.ren f) (y.ren f)

def Form.ren (f : I → J) : Form I → Form J
  | .eq x y => .eq (x.ren f) (y.ren f)
  | .le x y => .le (x.ren f) (y.ren f)
  | .mem x => .mem (x.ren f)
  | .neg x => .neg (x.ren f)
  | .both x y => .both (x.ren f) (y.ren f)
  | .either x y => .either (x.ren f) (y.ren f)
  | .block k xs => .block k (fun i => (xs i).ren f)

theorem term_ren (f : I → J) (ρ : J → ℕ) (t : Term I) :
    (t.ren f).val ρ = t.val (ρ ∘ f) := by
  induction t <;> simp_all [Term.ren,Term.val]

theorem form_ren (f : I → J) (U : ℕ → Prop) (ρ : J → ℕ) (φ : Form I) :
    (φ.ren f).holds U ρ ↔ φ.holds U (ρ ∘ f) := by
  induction φ <;> simp_all [Form.ren,Form.holds,term_ren]

structure Input (n m : ℕ) where
  left : Form (Fin n)
  right : Form (Fin m)
  a : Fin n
  d : Fin m

abbrev Event (n m : ℕ) := Sum (Vec n) (Vec m)

variable (D : Input n m) (U : ℕ → Prop)

def sys : System (Event n m) where
  valid := Sum.elim (fun x => D.left.holds U x) (fun y => D.right.holds U y)
  tag := Sum.elim (fun _ => false) (fun _ => true)
  anchor := Sum.elim (fun x => x D.a) (fun y => y D.d)

structure Row (n m : ℕ) (A : Type) where
  p : A
  t : A
  l : Fin n → A
  r : Fin m → A
  k : A

abbrev Fields (n m : ℕ) := Row n m ℕ

inductive V (n m : ℕ) where
  | input
  | flag (s : Bool)
  | tag (s : Bool)
  | left (s : Bool) (i : Fin n)
  | right (s : Bool) (i : Fin m)
  | key (s : Bool)
  | x (i : Fin n)
  | y (i : Fin m)

def env (b : ℕ) (w : Bool → Fields n m) (x : Vec n) (y : Vec m) : V n m → ℕ
  | .input => b
  | .flag s => (w s).p
  | .tag s => (w s).t
  | .left s i => (w s).l i
  | .right s i => (w s).r i
  | .key s => (w s).k
  | .x i => x i
  | .y i => y i

def pack : Option (Event n m) → Fields n m
  | none => ⟨0,0,fun _ => 0,fun _ => 0,0⟩
  | some (.inl x) => ⟨1,0,x,fun _ => 0,2 * x D.a⟩
  | some (.inr y) => ⟨1,1,fun _ => 0,y,2 * y D.d + 1⟩

open Term Form
local infixr:35 " ⋏ " => Form.both
local infixr:30 " ⋎ " => Form.either

def dbl (t : Term I) := add t t
def bitkey (t : Term I) := add (dbl t) (lit 1)

def layout (s : Bool) : Form (V n m) :=
  let p := var (V.flag s)
  let t := var (V.tag s)
  let k := var (V.key s)
  let l := block n (fun i => eq (var (.left s i)) (lit 0))
  let r := block m (fun i => eq (var (.right s i)) (lit 0))
  (eq p (lit 0) ⋏ eq t (lit 0) ⋏ l ⋏ r ⋏ eq k (lit 0)) ⋎
  (eq p (lit 1) ⋏ eq t (lit 0) ⋏ r ⋏ eq k (dbl (var (.left s D.a)))) ⋎
  (eq p (lit 1) ⋏ eq t (lit 1) ⋏ l ⋏ eq k (bitkey (var (.right s D.d))))

theorem row_eta (r : Fields n m) : Row.mk r.p r.t r.l r.r r.k = r := rfl

theorem layout_iff (b : ℕ) (w : Bool → Fields n m) (x : Vec n) (y : Vec m) (s : Bool) :
    (layout D s).holds U (env b w x y) ↔ ∃ a, w s = pack D a := by
  simp only [layout, Form.holds, Term.val, dbl, bitkey, env, ← two_mul]
  constructor
  · rintro (⟨hp,ht,hl,hr,hk⟩|⟨hp,ht,hr,hk⟩|⟨hp,ht,hl,hk⟩)
    · refine ⟨none,?_⟩
      rw [← row_eta (w s)]
      simp only [hp,ht,funext hl,funext hr,hk,pack]
    · refine ⟨some (.inl (w s).l),?_⟩
      conv => lhs; rw [← row_eta (w s)]
      simp only [hp,ht,funext hr,hk,pack]
    · refine ⟨some (.inr (w s).r),?_⟩
      conv => lhs; rw [← row_eta (w s)]
      simp only [hp,ht,funext hl,hk,pack]
  · rintro ⟨(_|(_|_)),h⟩ <;> simp [h,pack]

def imp (a b : Form I) := neg (a ⋏ neg b)

/-- Hit at or above u, excluding both sorts of earlier challengers. -/
def hit (s : Bool) (u : Term (V n m)) : Form (V n m) :=
  let p := var (V.flag s)
  let t := var (V.tag s)
  let k := var (V.key s)
  let a := dbl (var (V.x D.a))
  let d := bitkey (var (V.y D.d))
  imp (eq p (lit 1)) (le u k ⋏
    imp (eq t (lit 0)) (D.left.ren (V.left s)) ⋏
    imp (eq t (lit 1)) (D.right.ren (V.right s))) ⋏
  imp (D.left.ren V.x ⋏ le u a) (eq p (lit 1) ⋏ le k a) ⋏
  imp (D.right.ren V.y ⋏ le u d) (eq p (lit 1) ⋏ le k d)

theorem imp_iff (ρ : I → ℕ) (P Q : Form I) :
    (imp P Q).holds U ρ ↔ (P.holds U ρ → Q.holds U ρ) := by
  classical
  simp [imp,Form.holds]

theorem hit_iff (b : ℕ) (w : Bool → Fields n m) (s : Bool)
    (a : Option (Event n m)) (hw : w s = pack D a)
    (u : Term (V n m)) (v : ℕ) (hu : ∀ x y, u.val (env b w x y) = v) :
    (∀ x y, (hit D s u).holds U (env b w x y)) ↔ (sys D U).keyed.Pick v a := by
  have ll : ∀ x y, env b w x y ∘ V.left s = (pack D a).l := fun x y => by
    funext i
    simp [env,hw]
  have rr : ∀ x y, env b w x y ∘ V.right s = (pack D a).r := fun x y => by
    funext i
    simp [env,hw]
  have xx : ∀ x y, env b w x y ∘ V.x = x := fun _ _ => rfl
  have yy : ∀ x y, env b w x y ∘ V.y = y := fun _ _ => rfl
  simp only [hit,Form.holds,imp_iff,form_ren,hu,dbl,bitkey,Term.val,env,hw,ll,rr,xx,yy,
    ← two_mul]
  rcases a with _|x|y
  · simp [pack,System.Pick,System.Eligible,System.keyed,sys,Sum.forall,forall_and]
  · simp [pack,System.Pick,System.Least,System.Eligible,System.keyed,sys,Sum.forall,forall_and]
    exact fun _ _ => and_comm
  · simp [pack,System.Pick,System.Least,System.Eligible,System.keyed,sys,Sum.forall,forall_and]
    exact fun _ _ => and_comm

def matrix (j : Bool) : Form (V n m) :=
  layout D false ⋏ layout D true ⋏ eq (var (.tag false)) (lit j.toNat) ⋏
  hit D false (dbl (var .input)) ⋏
  imp (eq (var (.flag false)) (lit 0)) (eq (var (.flag true)) (lit 0)) ⋏
  imp (eq (var (.flag false)) (lit 1)) (hit D true (add (var (.key false)) (lit 1)))

def works (j : Bool) (b : ℕ) (w : Bool → Fields n m) :=
  ∀ x y, (matrix D j).holds U (env b w x y)

def encode (z : System.Records (Event n m)) (s : Bool) : Fields n m :=
  if s then pack D z.2 else pack D z.1

theorem on_codes (j : Bool) (b : ℕ) (z : System.Records (Event n m)) :
    works D U j b (encode D z) ↔ ∀ w, (sys D U).matrix j b z w := by
  let r := encode D z
  have e0 : r false = pack D z.1 := rfl
  have e1 : r true = pack D z.2 := rfl
  have h0 := hit_iff D U b r false z.1 e0 (dbl (var .input)) (2*b)
    (fun _ _ => (two_mul b).symm)
  have h1 := hit_iff D U b r true z.2 e1 (add (var (.key false)) (lit 1)) ((r false).k+1)
    (fun _ _ => rfl)
  rw [System.matrix_iff]
  change (∀ x y, (matrix D j).holds U (env b r x y)) ↔ _
  simp only [matrix,Form.holds,layout_iff,imp_iff,Term.val,env,forall_and]
  have l0 : ∃ a, r false = pack D a := ⟨_,e0⟩
  have l1 : ∃ a, r true = pack D a := ⟨_,e1⟩
  simp only [l0,l1,true_and,forall_const,h0]
  have t : ∀ a : Option (Event n m), (pack D a).p = 0 ↔ a = none := by
    rintro (_|(_|_)) <;> simp [pack]
  obtain ⟨(_|x|y),q⟩ := z
  all_goals
    simp only [e0,e1,pack,Nat.zero_ne_one,Nat.one_ne_zero,false_implies,
      forall_const,h1,System.Pair,System.Next,System.result,System.keyed,sys]
  all_goals cases j <;> simp
  exact fun _ => t q

theorem decode (j : Bool) (b : ℕ) (w : Bool → Fields n m)
    (h : works D U j b w) :
    ∃ z, w = encode D z ∧ ∀ u, (sys D U).matrix j b z u := by
  have hw := h (fun _ => 0) (fun _ => 0)
  rw [matrix,Form.holds,Form.holds] at hw
  obtain ⟨x,hx⟩ := (layout_iff D U _ _ _ _ false).mp hw.1
  obtain ⟨y,hy⟩ := (layout_iff D U _ _ _ _ true).mp hw.2.1
  have e : w = encode D (x,y) := by
    funext s
    cases s
    · exact hx
    · exact hy
  exact ⟨_,e,(on_codes D U _ _ _).mp (e ▸ h)⟩

/-- Each bit corresponds to a formula ∃ w ∀ x y. A leading tuple is
two numerical records, each with n+m+3 entries, with no free padding. -/
theorem unique_raw (h : (sys D U).PerTag) (b : ℕ) :
    ∃! q : Bool × (Bool → Fields n m), works D U q.1 b q.2 := by
  obtain ⟨⟨j,z⟩,hz,hu⟩ := (sys D U).total h b
  refine ⟨(j,encode D z),(on_codes D U j b z).mpr hz,?_⟩
  rintro ⟨i,w⟩ hw
  obtain ⟨v,rfl,hv⟩ := decode D U i b w hw
  have e : (i,v) = (j,z) := hu _ hv
  exact congrArg (fun p => (p.1,encode D p.2)) e

theorem raw_iff (j : Bool) (b : ℕ) :
    (∃ w, works D U j b w) ↔ (sys D U).answer j b := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨v,_,hv⟩ := decode D U j b w h
    exact ⟨_,hv⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,(on_codes D U _ _ _).mpr hz⟩

theorem dual_raw (h : (sys D U).PerTag) (b : ℕ) :
    (∃ w, works D U true b w) ↔ ∀ w, ∃ x y,
      ¬ (matrix D false).holds U (env b w x y) := by
  classical
  have ex := unique_raw D U h b
  obtain ⟨⟨j,z⟩,hz,hu⟩ := ex
  constructor
  · rintro ⟨v,hv⟩ w
    by_contra! hw
    have e : (true,v) = (false,w) := (hu (true,v) hv).trans (hu (false,w) hw).symm
    exact Bool.noConfusion (congrArg Prod.fst e)
  · intro hn
    cases j
    · obtain ⟨x,y,h⟩ := hn z
      exact (h (hz x y)).elim
    · exact ⟨_,hz⟩

theorem same_guards (e : Trace (sys D U)) (b : ℕ) (j : Bool) :
    (∃ w, works D U j b w) ↔ ∃ z, (sys D U).Guards j b z :=
  (raw_iff D U j b).trans (e.preserves j b)


/-- The lower bound concerns a genuine coordinate of the numerical
existential block even after compiling both records to the matrix. -/
theorem coordinate_large (e : Trace (sys D U)) (f : ℕ → ℕ)
    (hg : ∀ i, e.input (i+1) = advance f ((sys D U).anchor (e.row i)))
    (j : Bool) (b : ℕ) (w : Bool → Fields n m) (h : works D U j b w) :
    f (bits b) < ((w true).l D.a).size ∨ f (bits b) < ((w true).r D.d).size := by
  obtain ⟨z,rfl,hz⟩ := decode D U j b w h
  obtain ⟨_,y,rfl,hy⟩ := e.winning_large f hg j b z hz
  cases y with
  | inl x => exact Or.inl hy
  | inr y => exact Or.inr hy


/-- From a uniform single-fold presentation for self-input stage events and a
computable bounded simulator to actual quantifier-free matrices. In particular
the stage sequence, search termination and numerical certificates are derived.
The simulator's relation to a physical time model is a separate premise
when interpreting the last conclusion as a time lower bound. -/
theorem syntax_diagonal [Primcodable (Event n m)]
    (M : Emission.Presentation (Event n m))
    (data : Nat.Partrec.Code → Input n m)
    (link : ∀ p, M.system p = sys (data p) U)
    {sim : Simulator} {f : ℕ → ℕ}
    (hs : Computable₂ (fun p : ℕ × ℕ => sim p.1 p.2)) (hf : Computable f) :
    ∃ p : Nat.Partrec.Code,
      (∀ b, ∃! q : Bool × (Bool → Fields n m), works (data p) U q.1 b q.2) ∧
      (∀ b, (∃ w, works (data p) U true b w) ↔
        ∀ w, ∃ x y, ¬ (matrix (data p) false).holds U (env b w x y)) ∧
      (∀ j b w, works (data p) U j b w →
        f (bits b) < ((w true).l (data p).a).size ∨
        f (bits b) < ((w true).r (data p).d).size) ∧
      (∀ k c n₀ : ℕ, ¬∀ b, n₀ ≤ b → c * (1 + f (bits b)) ≤ allowance f b →
        ∃ bit, sim k b (allowance f b) = some bit ∧
          ((∃ w, works (data p) U true b w) ↔ bit = true)) := by
  obtain ⟨p,hp,_,_⟩ := Emission.time_and_size M hs hf
  have ht := Emission.trace_of_program hp (Emission.diagonal_computable hs hf)
    (Emission.advance_computable hf) (advance_gt f)
  rw [link p] at ht
  obtain ⟨tr,_,tags,step,_⟩ := ht
  refine ⟨p,unique_raw _ _ tr.per_tag,dual_raw _ _ tr.per_tag,
    coordinate_large _ _ tr f step,?_⟩
  intro k c n₀
  simp only [raw_iff]
  exact tr.no_bound sim f tags k c n₀

end FixedQuery.Raw
