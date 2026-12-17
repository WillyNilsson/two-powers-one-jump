import Extensions.Bins

/-! A finite algorithm for a test over the entire high tail. Its only
arithmetic input beyond the tail and weight is a value of the loss bound
at the numerator. The list of candidates is intentionally redundant. -/
namespace Extensions.FiniteCut

open Transport

variable {b u K n B : ℕ}

private theorem pick (l : List (ℤ × ℕ)) (b u r : ℕ) :
    (b : ℤ)^r ∣ total b u l ∨
    ∃ c i w, c ≠ (0:ℤ) ∧ u+i < r ∧ weight l = c.natAbs + weight w ∧
      total b u l = c*(b:ℤ)^(u+i) + total b u w := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨a,j⟩ := p
    have sc : total b u ((a,j)::l) = a*(b:ℤ)^(u+j) + total b u l := by simp [total]
    have wc : weight ((a,j)::l) = a.natAbs + weight l := by simp [weight]
    rw [sc,wc]
    by_cases small : a ≠ 0 ∧ u+j < r
    · exact Or.inr ⟨a,j,l,small.1,small.2,rfl,rfl⟩
    rcases ih with dvd|⟨c,i,w,ne,lt,hw,eq⟩
    · left
      apply dvd_add _ dvd
      by_cases zero : a = 0
      · simp [zero]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : r ≤ u+j)) _
    · refine Or.inr ⟨c,i,(a,j)::w,ne,lt,?_,?_⟩
      · simp [weight] at hw ⊢
        omega
      · simp [total] at eq ⊢
        omega

/-- At each step select one nonzero term with a small exponent. If the
current sum is zero we may discard everything left. -/
def choices (b u K : ℕ) : ℕ → ℕ → List (List (ℤ × ℕ))
  | 0, _ => [[]]
  | n+1, B =>
    let rest := choices b u K n (B + K*b^B.size)
    [] :: (List.range (B.size-u)).flatMap fun i =>
      (List.range (2*K+1)).flatMap fun j =>
        rest.map fun l => ((↑(j:ℕ):ℤ)-K,i)::l

private theorem empty : [] ∈ choices b u K n B := by cases n <;> simp [choices]

theorem represent (hb : 2 ≤ b) (l : List (ℤ × ℕ)) (hw : weight l ≤ n) (hn : n ≤ K)
    (bound : (total b u l).natAbs ≤ B) :
    ∃ w ∈ choices b u K n B, weight w ≤ weight l ∧ total b u w = total b u l := by
  induction n generalizing l B with
  | zero =>
    suffices h : total b u l = 0 from ⟨[],empty,by simp [weight],h.symm⟩
    clear bound
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp [weight] at hw
      have ht := ih (by simp [weight,hw])
      simp [total] at ht ⊢
      simp [ht,hw]
  | succ n ih =>
    rcases pick l b u B.size with dvd|⟨c,i,t,ne,lt,eq,val⟩
    · have zero : total b u l = 0 := by
        by_contra nz
        have h := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr dvd)
        rw [Int.natAbs_pow,Int.natAbs_natCast] at h
        exact (Nat.lt_size_self B).not_ge ((Nat.pow_le_pow_left hb _).trans (h.trans bound))
      exact ⟨[],empty,by simp [weight],zero.symm⟩
    · have pos := Int.natAbs_pos.mpr ne
      have low : (total b u t).natAbs ≤ B + K*b^B.size := by
        have e : total b u t = total b u l - c*(b:ℤ)^(u+i) := by omega
        rw [e]
        refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add bound ?_)
        rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) lt.le)
      obtain ⟨w,mem,le,same⟩ := ih t (by omega) (by omega) low
      refine ⟨(c,i)::w,?_,?_,?_⟩
      · rw [choices]
        apply List.mem_cons_of_mem
        refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
        refine List.mem_flatMap.mpr ⟨(c+K).toNat,List.mem_range.mpr (by omega),?_⟩
        refine List.mem_map.mpr ⟨w,mem,?_⟩
        simp [Int.toNat_of_nonneg (by omega : 0 ≤ c+K)]
      · simp [weight] at le eq ⊢
        omega
      · simp [total] at val same ⊢
        omega

def test (K u v d loss : ℕ) : Bool :=
  (choices 2 u K K (d+d*loss)).all fun a =>
    (choices 3 v K K (d*loss)).all fun b =>
      decide (weight a + weight b ≤ K →
        total 2 u a + total 3 v b = 0 ∨ d < 3*(total 2 u a + total 3 v b).natAbs)

theorem correct {L : ℕ → ℕ} {T v : ℕ} (mono : Monotone L) (loss : Loss K T L)
    (hu : T ≤ u) (hv : T ≤ v) (d : ℕ) :
    test K u v d (L d) = true ↔ Good K u v d := by
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  refine ⟨?_,fun h a _ b _ => h a b⟩
  intro checked a b hw
  by_cases large : d < 3*(total 2 u a + total 3 v b).natAbs
  · exact Or.inr large
  have sm : (total 2 u a + total 3 v b).natAbs ≤ d := by omega
  have hb := (loss u v hu hv a b hw).trans (Nat.mul_le_mul sm (mono sm))
  have ha : (total 2 u a).natAbs ≤ d + d*L d := by
    have m := Int.natAbs_sub_le (total 2 u a + total 3 v b) (total 3 v b)
    rw [add_sub_cancel_right] at m
    exact m.trans (Nat.add_le_add sm hb)
  obtain ⟨x,hx,wx,ex⟩ := represent (by decide : 2 ≤ 2) a (by omega) (le_refl K) ha
  obtain ⟨y,hy,wy,ey⟩ := represent (by decide : 2 ≤ 3) b (by omega) (le_refl K) hb
  simpa only [ex,ey] using checked x hx y hy (by omega)

end Extensions.FiniteCut
