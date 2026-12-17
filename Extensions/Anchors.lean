import Extensions.Diagrams

/-! A cut is given by the two starting exponents T+s₁ and T+s₂.
The pair z stores the two signed group totals before translating by s.
When a sum at the translated cut is small, regularity forces its original
pair to lie in a fixed finite box. -/
namespace Extensions.Anchors

open Transport Diagrams

abbrev Cut := ℕ × ℕ
abbrev Pair := ℤ × ℤ
abbrev Point := Bool × ℕ

structure Frame where
  K : ℕ
  T : ℕ
  P : ℕ
  m : ℕ
  e : Estimate K T
  kpos : 2 ≤ K
  period : 0 < P
  modulus : 0 < m
  residue : ∀ b : ℕ, b = 2 ∨ b = 3 → ∀ i ≥ T, ∀ h, P ∣ h →
    (b^(i+h)) % m = (b^i) % m

def expand (s : Cut) (z : Pair) : Pair :=
  ((↑(2^s.1 : ℕ) : ℤ)*z.1,(↑(3^s.2 : ℕ) : ℤ)*z.2)

def val (s : Cut) (z : Pair) := (expand s z).1 + (expand s z).2

def amount (z : Pair) := z.1.natAbs + z.2.natAbs

def Agree (x y : ℤ) := (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0)

def Valid (F : Frame) (z : Pair) :=
  ∃ a b, weight a + weight b ≤ F.K ∧ z = (total 2 F.T a,total 3 F.T b)

def unitSize (F : Frame) : ℕ := 2^(2*F.T+2)
def budget (F : Frame) := (F.K+2)*unitSize F
def box (F : Frame) := budget F + 2*budget F*F.e.L (budget F)

def Regular (F : Frame) (s : Cut) :=
  3^(F.T+s.2) < unitSize F * 2^s.1 ∧
  ∀ z, Valid F z → (val s z).natAbs ≤ budget F * 2^s.1 → amount z ≤ box F

def Near (F : Frame) (D : ℕ) (d : Cut) :=
  F.P ∣ d.1 ∧ F.P ∣ d.2 ∧ Accurate F.e.L D (2^d.1) (3^d.2)

def Persistent (F : Frame) (W : Cut → Prop) :=
  ∀ s, W s → ∃ D, ∀ d, Near F D d → W (s+d)

variable {F : Frame} {s d : Cut} {z : Pair} {D E : ℕ}

theorem expand_add (s : Cut) (x y : Pair) :
    expand s (x+y) = expand s x + expand s y := by
  ext <;> simp [expand,mul_add]

theorem val_add (s : Cut) (x y : Pair) : val s (x+y) = val s x + val s y := by
  simp only [val,expand_add,Prod.fst_add,Prod.snd_add]
  ring

theorem val_shift (s d : Cut) (z : Pair) : val s (expand d z) = val (s+d) z := by
  simp [val,expand,pow_add,mul_assoc]

theorem abs_le (F : Frame) (h : Regular F s) (z : Pair) :
    (val s z).natAbs ≤ amount z * (unitSize F * 2^s.1) := by
  have a : 2^s.1 ≤ unitSize F * 2^s.1 :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have b : 3^s.2 ≤ unitSize F * 2^s.1 :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)).trans h.1.le
  refine (Int.natAbs_add_le _ _).trans ?_
  simp only [expand,Int.natAbs_mul,Int.natAbs_natCast,amount]
  rw [Nat.mul_comm (_ + _),Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b)

theorem loss (v : Valid F z) (s : Cut) :
    (expand s z).2.natAbs ≤ (val s z).natAbs * F.e.L (val s z).natAbs := by
  obtain ⟨a,b,w,rfl⟩ := v
  have h := F.e.loss (F.T+s.1) (F.T+s.2) (by omega) (by omega) a b w
  rw [shift,shift] at h
  exact h

theorem Near.down (h : Near F D d) (le : E ≤ D) : Near F E d :=
  ⟨h.1,h.2.1,accurate_down F.e.mono h.2.2 le⟩

theorem copy_sign (h : Near F D d) (v : Valid F z) (b : (val s z).natAbs ≤ D) :
    Agree (val s z) (val (s+d) z) := by
  have a := Diagrams.sign F.e.mono h.2.2 (loss v s) b
  change (0 < val d (expand s z) ↔ _) ∧ (val d (expand s z) = 0 ↔ _) at a
  rw [val_shift,add_comm d s] at a
  exact ⟨a.1.symm,a.2.symm⟩

theorem origin (F : Frame) : Regular F 0 := by
  constructor
  · simp only [Prod.snd_zero,Prod.fst_zero,add_zero,pow_zero,mul_one,unitSize]
    have := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) F.T
    rw [← pow_mul] at this
    exact this.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  intro z v b
  have g := loss v 0
  simp only [val,expand,Prod.fst_zero,Prod.snd_zero,pow_zero,Nat.cast_one,one_mul,mul_one] at g b
  have q := g.trans (Nat.mul_le_mul b (F.e.mono b))
  unfold amount box
  rw [Nat.mul_assoc]
  omega

theorem regular_open (F : Frame) : Persistent F (Regular F) := by
  intro s h
  let a := (unitSize F : ℤ) * (2^s.1 : ℕ)
  let b := -((3^(F.T+s.2) : ℕ) : ℤ)
  let r := 3*(budget F*2^s.1)+1
  refine ⟨r+(a+b).natAbs,fun d near => ⟨?_,?_⟩⟩
  · have v : Valid F (((unitSize F : ℕ) : ℤ),-((3^F.T : ℕ) : ℤ)) := by
      refine ⟨[(1,F.T+2)],[(-1,0)],by simpa [weight] using F.kpos,?_⟩
      simp [total,unitSize,two_mul,add_assoc]
    have sign := copy_sign near (s := s) v
    have form (t : Cut) : val t (↑(unitSize F),-↑(3^F.T : ℕ)) =
        (unitSize F : ℤ) * (2^t.1 : ℕ) - ↑(3^(F.T+t.2) : ℕ) := by
      simp [val,expand,pow_add]; ring
    rw [form,form] at sign
    have l : 0 < a+b := by
      have := h.1
      unfold a b
      rw [← Int.natCast_mul]
      omega
    have p := (sign (by change (a+b).natAbs ≤ _; omega)).1.mp l
    exact_mod_cast sub_pos.mp p
  · intro z v sm
    apply h.2 z v
    have acc := (near.down (Nat.le_add_right r _)).2.2
    have cv := loss v (s+d)
    rw [add_comm s d,← val_shift] at cv sm
    have cc : (expand (d+s) z).2 = (↑(3^d.2 : ℕ) : ℤ)*(expand s z).2 := by
      simp [expand,pow_add,mul_assoc]
    rw [cc] at cv
    have test := Transport.compare (Nat.pow_pos (by decide : 0 < 2) (n := d.1))
      (show 3*(val s z).natAbs ≠ r by unfold r; omega) F.e.mono acc (loss v s) cv
    change (val d (expand s z) = 0 ∨ r*2^d.1 < 3*(val d (expand s z)).natAbs) ↔
      (val s z = 0 ∨ r < 3*(val s z).natAbs) at test
    simp only [Prod.fst_add,Nat.add_comm d.1 s.1,pow_add,← Nat.mul_assoc] at sm
    have step : r*2^d.1 = 3*(budget F*2^s.1*2^d.1)+2^d.1 := by unfold r; ring
    by_contra! no
    rcases test.mpr (Or.inr (by unfold r; omega)) with zero|lt
    · have eq := cv
      rw [zero,Int.natAbs_zero,zero_mul,Int.natAbs_mul,Int.natAbs_natCast] at eq
      have bz := Nat.eq_zero_of_le_zero eq
      have := (Nat.mul_eq_zero.mp bz).resolve_left (Nat.pow_pos (by decide)).ne'
      have e : (expand s z).2 = 0 := Int.natAbs_eq_zero.mp this
      change _ * (expand s z).1 + _ * (expand s z).2 = 0 at zero
      rw [e,mul_zero,add_zero] at zero
      have f := (mul_eq_zero.mp zero).resolve_left (by positivity)
      unfold val at no
      rw [f,e] at no
      simp at no
    · rw [step] at lt
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left 3 sm).trans (Nat.le_add_right _ _))) lt

end Extensions.Anchors
