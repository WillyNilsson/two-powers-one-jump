import Extensions.Diagrams

/-! The standard blocks for 2 and 3. Count good cuts before a bin, so
repetitions occur at offsets measured in whole blocks, even when their
lengths are unbounded. -/
namespace Extensions.Bins

open Transport Diagrams
open scoped Classical

private theorem exists_pow (t : ℕ) : ∃ n : ℕ, 2^t ≤ 3^n :=
  ⟨t,Nat.pow_le_pow_left (by decide) _⟩

/-- First ternary exponent in bin t or later. -/
def tri (t : ℕ) := Nat.find (exists_pow t)

theorem boundary (t n : ℕ) : tri t ≤ n ↔ 2^t ≤ 3^n := by
  refine ⟨fun h => ?_, Nat.find_min' (exists_pow t)⟩
  exact (Nat.find_spec (exists_pow t)).trans (Nat.pow_le_pow_right (by decide) h)

private theorem high {T t : ℕ} (ht : 2*(T+1) ≤ t) : T < tri t := by
  have step : 3^(T+1) ≤ 2^t := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide) ht)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact lt_of_not_ge fun h => (Nat.pow_lt_pow_right (by decide : 1 < 3)
    (Nat.lt_succ_self _)).not_ge (step.trans ((boundary _ _).mp h))

def numerator (K t : ℕ) := (3*(K+2)+1)*2^t
def safe (K R t : ℕ) := Good K (t+R) (tri (t+R)) (numerator K t)

variable {K T P D h l a m R n : ℕ}

theorem start (e : Estimate K T) (a : ℕ) : ∃ R, safe K R a := by
  obtain ⟨u,hu⟩ := first e (numerator K a)
  exact ⟨2*(u+1),hu _ _ (by omega) (high (by omega)).le⟩

private theorem numerator_ok (K t : ℕ) : ¬ 3 ∣ numerator K t := by
  intro h
  have cop := Nat.Coprime.pow_right t (by decide : Nat.Coprime 3 2)
  have := cop.dvd_of_dvd_mul_right h
  omega

private theorem ternary (copy : Copy K T P D h l) (hk : 2 ≤ K) {t i : ℕ}
    (ht : T ≤ t) (hi : T ≤ i) (hd : ((2:ℤ)^t - 3^i).natAbs ≤ D) :
    (2^(t+h) ≤ 3^(i+l) ↔ 2^t ≤ 3^i) := by
  have signs := copy.signs t i ht hi [(1,0)] [(-1,0)] (by simpa [weight] using hk)
    (by simpa [total, sub_eq_add_neg] using hd)
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul,
             neg_mul,← sub_eq_add_neg,sub_pos] at signs
  have h' : (3^(i+l) : ℕ) < 2^(t+h) ↔ 3^i < 2^t := by exact_mod_cast signs.1
  exact not_lt.symm.trans ((not_congr h').trans not_lt)

/-- Transport both boundaries that locate the first ternary power.
The test at the predecessor is needed to rule out extra points. -/
private theorem match_tri {t : ℕ} (hk : 2 ≤ K) (ht : 2*(T+1) ≤ t) :
    ∃ B, ∀ ⦃D h l⦄, B ≤ D → Copy K T P D h l → tri (t+h) = tri t + l := by
  have hu := high ht
  let err (i : ℕ) := ((2:ℤ)^t - 3^i).natAbs
  refine ⟨max (err (tri t)) (err (tri t-1)),?_⟩
  intro D h l hd copy
  have upper := ternary copy hk (by omega : T ≤ t) hu.le (le_max_left _ _ |>.trans hd)
  have lower := ternary copy hk (by omega : T ≤ t) (by omega : T ≤ tri t-1)
    (le_max_right _ _ |>.trans hd)
  rw [← boundary,← boundary] at upper lower
  omega

private theorem finite_bound (m : ℕ) (f : ℕ → ℕ) : ∃ B, ∀ i ≤ m, f i ≤ B := by
  induction m with
  | zero => exact ⟨f 0,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (f (m+1)),?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · exact le_max_right _ _
    · exact (hb i (by omega)).trans (le_max_left _ _)

structure Window (K P R a m h l : ℕ) : Prop where
  period : P ∣ h ∧ P ∣ l
  borders : ∀ i ≤ m, tri (a+i+h) = tri (a+i) + l
  cuts : ∀ i ≤ m, safe K R (a+i+h) ↔ safe K R (a+i)
  signs : ∀ u v, a ≤ u → tri a ≤ v → ∀ x y, weight x + weight y ≤ K →
    (total 2 u x + total 3 v y).natAbs ≤ K * 2^(a+m+1) →
    (0 < total 2 (u+h) x + total 3 (v+l) y ↔ 0 < total 2 u x + total 3 v y) ∧
    (total 2 (u+h) x + total 3 (v+l) y = 0 ↔ total 2 u x + total 3 v y = 0)

theorem window_bound (hk : 2 ≤ K) (ha : 2*(T+1) ≤ a) (P R m : ℕ) :
    ∃ D, ∀ h l, Copy K T P D h l → Window K P R a m h l := by
  choose b ok using fun i : ℕ =>
    match_tri (P := P) hk (by omega : 2*(T+1) ≤ a+i)
  obtain ⟨B,hB⟩ := finite_bound (m+R) (fun i => b i + numerator K (a+i))
  refine ⟨B + K * 2^(a+m+1),?_⟩
  intro h l copy
  have match_all (i) (hi : i ≤ m+R) : tri (a+i+h) = tri (a+i)+l :=
    ok i (by have := hB i hi; omega) copy
  refine ⟨copy.period,fun i hi => match_all i (by omega),?_,?_⟩
  · intro i hi
    have bd := hB i (by omega)
    have hh := match_all (i+R) (by omega)
    rw [← Nat.add_assoc] at hh
    unfold safe
    rw [Nat.add_right_comm (a+i) h R,hh,
        show numerator K (a+i+h) = numerator K (a+i)*2^h by
          unfold numerator; rw [pow_add,Nat.mul_assoc]]
    exact copy.cuts _ _ _ (by omega) (high (by omega)).le (by omega) (numerator_ok _ _)
  · intro u v hu hv x y w sm
    exact copy.signs u v (by omega) ((high ha).le.trans hv) x y w (by omega)

/-- Returns of the actual bin diagram with its good bits. -/
theorem windows (e : Estimate K T) (hk : 2 ≤ K) (hp : 0 < P) (ha : 2*(T+1) ≤ a)
    (R m H : ℕ) : ∃ h l, H < h ∧ 0 < l ∧ Window K P R a m h l := by
  obtain ⟨D,w⟩ := window_bound hk ha P R m
  obtain ⟨h,l,b,c,copy⟩ := copies e hp D H
  exact ⟨h,l,b,c,w h l copy⟩

noncomputable def blocks (K R a : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => blocks K R a h + if safe K R (a+h) then 1 else 0

theorem unbounded (e : Estimate K T) (hk : 2 ≤ K) (ha : 2*(T+1) ≤ a) (startAt : safe K R a)
    (N : ℕ) : ∃ H, ∀ h > H, N ≤ blocks K R a h := by
  have mono : Monotone (blocks K R a) := monotone_nat_of_le_succ (by
    intro h
    rw [blocks]
    omega)
  induction N with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨H,hH⟩ := ih
    obtain ⟨h,l,late,_,w⟩ := windows e hk (by decide : 0 < 1) ha R 0 H
    have hs : safe K R (a+h) := (w.cuts 0 le_rfl).mpr startAt
    refine ⟨h,fun j hj => le_trans ?_ (mono (show h+1 ≤ j from hj))⟩
    rw [blocks, if_pos hs]
    exact Nat.succ_le_succ (hH h late)

/-- Finite observation interface. A transition prefix must be determined
by some finite bin window at a good cut. No bound on the number of bins
per block, and no recurrence hypothesis on the transitions. -/
def Reads (K P R a n : ℕ) (δ : ℕ → ℕ → ℕ) : Prop :=
  ∀ length, ∃ m, ∀ h l, 0 < l → Window K P R a m h l →
    ∀ j < length, ∀ p < n, δ (blocks K R a h+j) p = δ j p

theorem local_read (e : Estimate K T) (hk : 2 ≤ K) (ha : 2*(T+1) ≤ a)
    (startAt : safe K R a) {δ : ℕ → ℕ → ℕ} (read : Reads K P R a n δ) :
    LocalRead K T P n δ := by
  refine ⟨blocks K R a,unbounded e hk ha startAt,?_⟩
  intro length
  obtain ⟨m,hm⟩ := read length
  obtain ⟨D,w⟩ := window_bound hk ha P R m
  exact ⟨D,fun h l hl hc => hm h l hl (w h l hc)⟩

end Extensions.Bins
