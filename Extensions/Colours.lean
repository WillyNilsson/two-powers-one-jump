import Extensions.Anchors
import FixedQuery.EliminateSyntax

/-! Finite colours of tuples in a translated tail. Record each small
pair of subtotals exactly. Outside the box only the sign is needed. -/
namespace Extensions.Colours
open Anchors Transport FixedQuery.Eliminate
open scoped Classical

variable {F : Frame} {s d b : Cut} {I J : Type}

def vec (F : Frame) (p : Point) : Pair :=
  if p.1 then (0,(3:ℤ)^(F.T+p.2)) else ((2:ℤ)^(F.T+p.2),0)

def bump (b : Cut) (p : Point) : Point := (p.1,p.2 + if p.1 then b.2 else b.1)
def Below (b : Cut) (p : Point) := p.2 < if p.1 then b.2 else b.1

theorem split_point (b : Cut) (p : Point) : Below b p ∨ ∃ q, p = bump b q := by
  by_cases h : Below b p
  · exact Or.inl h
  · refine Or.inr ⟨(p.1,p.2 - if p.1 then b.2 else b.1),?_⟩
    exact Prod.ext rfl (Nat.sub_add_cancel (le_of_not_gt h)).symm

theorem vec_bump (F : Frame) (b : Cut) (p : Point) :
    vec F (bump b p) = expand b (vec F p) := by
  cases p with | mk i n => cases i <;> simp [vec,bump,expand,← add_assoc,pow_add,mul_comm]

def value (F : Frame) (s : Cut) (p : Point) : ℕ :=
  if p.1 then 3^(F.T+p.2+s.2) else 2^(F.T+p.2+s.1)

theorem val_vec (F : Frame) (s : Cut) (p : Point) :
    val s (vec F p) = ↑(value F s p) := by
  cases p with | mk i n => cases i <;> simp [value,val,vec,expand,pow_add,mul_comm]

def scale (F : Frame) (s : Cut) := unitSize F * 2^s.1

theorem low (r : Regular F (s+b)) {p : Point} (h : Below b p) :
    value F s p ≤ scale F (s+b) := by
  unfold Below at h
  unfold value scale
  split <;> rename_i e <;> simp [e] at h
  · exact (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show F.T+p.2+s.2 ≤ F.T+(s+b).2 by simp; omega)).trans r.1.le
  · simp only [unitSize,← pow_add,Prod.fst_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def rem (F : Frame) (s : Cut) (p : Point) : Fin F.m :=
  ⟨value F s p % F.m,Nat.mod_lt _ F.modulus⟩

theorem rem_bump (F : Frame) (s b : Cut) (p : Point) :
    rem F s (bump b p) = rem F (s+b) p := by
  have eq := val_vec F s (bump b p)
  rw [vec_bump,val_shift,val_vec] at eq
  simp [rem,Int.ofNat_inj.mp eq]

theorem rem_near {D : ℕ} (a : Near F D d) (s : Cut) (p : Point) :
    rem F s p = rem F (s+d) p := by
  apply Fin.ext
  simp only [rem,value,Prod.fst_add,Prod.snd_add,← Nat.add_assoc]
  split
  · exact (F.residue 3 (Or.inr rfl) _ (by omega) _ a.2.1).symm
  · exact (F.residue 2 (Or.inl rfl) _ (by omega) _ a.1).symm

abbrev Row (I : Type) := List (ℤ × I)

def cost : Row I → ℕ
  | [] => 0
  | (a,_)::l => a.natAbs + 1 + cost l

def row (F : Frame) (u : I → Point) : Row I → Pair
  | [] => 0
  | (a,i)::l => a • vec F (u i) + row F u l

theorem val_mul (s : Cut) (a : ℤ) (x : Pair) : val s (a • x) = a * val s x := by
  simp [val,expand]; ring

theorem valid (F : Frame) (u : I → Point) (l : Row I) (h : cost l ≤ F.K) :
    Valid F (row F u l) := by
  suffices ∃ a b, weight a + weight b ≤ cost l ∧
      row F u l = (total 2 F.T a,total 3 F.T b) by
    obtain ⟨a,b,w,e⟩ := this
    exact ⟨a,b,w.trans h,e⟩
  clear h
  induction l with
  | nil => exact ⟨[],[],by simp [weight],by simp [row,total]; rfl⟩
  | cons p l ih =>
    obtain ⟨c,i⟩ := p
    obtain ⟨a,b,w,e⟩ := ih
    rw [row,e,cost]
    by_cases q : (u i).1 = true
    · refine ⟨a,(c,(u i).2)::b,?_,?_⟩
      · simp [weight] at w ⊢; omega
      · ext <;> simp [vec,q,total]
    · refine ⟨(c,(u i).2)::a,b,?_,?_⟩
      · simp [weight] at w ⊢; omega
      · ext <;> simp [vec,q,total]

instance small_int (k : ℕ) : Finite {z : ℤ // z.natAbs ≤ k} := by
  apply Finite.of_injective (fun z => ((⟨z.val.natAbs,Nat.lt_succ_iff.mpr z.property⟩ : Fin (k+1)),
    decide (z.val < 0)))
  intro x y e
  have a := congrArg Fin.val (Prod.mk.inj e).1
  have b := (Prod.mk.inj e).2
  simp at a b
  apply Subtype.ext; omega

instance small_rows [Finite I] (k : ℕ) : Finite {l : Row I // cost l ≤ k} := by
  induction k with
  | zero =>
    apply Finite.of_injective (fun _ => ())
    have eq (x : {l : Row I // cost l ≤ 0}) : x.val = [] := by
      obtain ⟨_|⟨⟨c,i⟩,l⟩,h⟩ := x
      · rfl
      · simp [cost] at h
    intro x y _
    exact Subtype.ext ((eq x).trans (eq y).symm)
  | succ k ih =>
    let f : {l : Row I // cost l ≤ k+1} →
        Option ({z : ℤ // z.natAbs ≤ k} × I × {l : Row I // cost l ≤ k})
      | ⟨[],_⟩ => none
      | ⟨(a,i)::l,h⟩ => some (⟨a,by rw [cost] at h; omega⟩,i,⟨l,by rw [cost] at h; omega⟩)
    apply Finite.of_injective f
    rintro ⟨_|⟨⟨a,i⟩,l⟩,h⟩ ⟨_|⟨⟨c,j⟩,r⟩,g⟩ <;> simp [f]
    grind

abbrev Small (F : Frame) := {z : Pair // amount z ≤ box F}

instance (F : Frame) : Finite (Small F) := by
  let f : Small F → {z : ℤ // z.natAbs ≤ box F} × {z : ℤ // z.natAbs ≤ box F} :=
    fun z => (⟨z.val.1,(Nat.le_add_right _ _).trans z.property⟩,
              ⟨z.val.2,(Nat.le_add_left _ _).trans z.property⟩)
  apply Finite.of_injective f
  intro x y e
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj e).1)
    (congrArg Subtype.val (Prod.mk.inj e).2))

abbrev Label (F : Frame) := Bool × Bool × Option (Small F)

def lab (F : Frame) (s : Cut) (z : Pair) : Label F :=
  (decide (0 < val s z),decide (val s z = 0),if h : amount z ≤ box F then some ⟨z,h⟩ else none)

theorem lab_eq {t : Cut} {x y : Pair} :
    lab F s x = lab F t y ↔ Agree (val s x) (val t y) ∧
      (amount x ≤ box F ∨ amount y ≤ box F → x = y) := by
  simp only [lab,Prod.mk.injEq,decide_eq_decide,Agree,and_assoc]
  split <;> split <;> simp_all <;> grind

abbrev Atoms (F : Frame) (I : Type) :=
  (I → Fin F.m) × ({l : Row I // cost l ≤ F.K} → Label F)

def atoms (F : Frame) (s : Cut) (u : I → Point) : Atoms F I :=
  (fun i => rem F s (u i),fun l => lab F s (row F u l.val))

def Hue (F : Frame) (I : Type) : ℕ → Type
  | 0 => Atoms F I
  | n+1 => Atoms F I × Set (Hue F (Option I) n)

instance hue_finite (F : Frame) (I : Type) [Finite I] (n : ℕ) : Finite (Hue F I n) := by
  induction n generalizing I with
  | zero => rw [Hue]; infer_instance
  | succ n ih =>
    rw [Hue]
    have := ih (Option I)
    infer_instance

def colour (F : Frame) (s : Cut) {I : Type} (u : I → Point) : (n : ℕ) → Hue F I n
  | 0 => atoms F s u
  | n+1 => (atoms F s u,Set.range fun p => colour F s (push p u) n)

theorem atomic {u v : I → Point} {t : Cut} {n : ℕ}
    (h : colour F s u n = colour F t v n) : atoms F s u = atoms F t v := by
  cases n with
  | zero => exact h
  | succ n => rw [colour,colour] at h; exact (Prod.mk.inj h).1

theorem extend {u v : I → Point} {t : Cut} {n : ℕ}
    (h : colour F s u (n+1) = colour F t v (n+1)) (p : Point) :
    ∃ q, colour F s (push p u) n = colour F t (push q v) n := by
  rw [colour,colour] at h
  have e := (Prod.mk.inj h).2
  have mem : colour F s (push p u) n ∈ Set.range (fun q => colour F t (push q v) n) :=
    e ▸ Set.mem_range_self p
  exact ⟨mem.choose,mem.choose_spec.symm⟩

end Extensions.Colours
