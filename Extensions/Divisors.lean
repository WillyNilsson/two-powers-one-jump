import Extensions.ScheduledCode

/-! No real growth or sign hypotheses. A large common divisor on each
successive tail suffices, even if an unbounded number of terms vanish. -/
namespace Extensions.Divisors

open FixedQuery Intervals Computable

structure Supply (f : ℕ → ℕ) where
  after : ℕ → ℕ
  comp : Computable after
  large : ∀ M, ∃ d > M, ∀ n ≥ after M, d ∣ f n

variable {f : ℕ → ℕ}

private def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peak f n) (f n)

private theorem peak_bound (f : ℕ → ℕ) {j n : ℕ} (hj : j < n) :
    f j ≤ peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact le_max_of_le_left (ih h)
    · exact le_max_right _ _

private theorem peak_comp (hf : Computable f) : Computable (peak f) := by
  let step (_ : ℕ) (p : ℕ × ℕ) := max p.2 (f p.1)
  have hc : Computable₂ step :=
    Primrec.nat_max.to_comp.comp (snd.comp snd) (hf.comp (fst.comp snd))
  apply (Computable.nat_rec Computable.id (const 0) hc).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change max _ (f n) = _
    rw [peak,← ih]
    rfl

private def boundary (s : Supply f) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (boundary s k + 1) (s.after (2^k + k * peak f (boundary s k)))

private theorem boundary_comp (hf : Computable f) (s : Supply f) : Computable (boundary s) := by
  let step (_ : ℕ) (p : ℕ × ℕ) := max (p.2+1) (s.after (2^p.1 + p.1 * peak f p.2))
  have hc : Computable₂ step :=
    Primrec.nat_max.to_comp.comp (succ.comp (snd.comp snd)) (s.comp.comp
      (Primrec.nat_add.to_comp.comp ((Separation.primrec_power 2).to_comp.comp (fst.comp snd))
        (Primrec.nat_mul.to_comp.comp (fst.comp snd) ((peak_comp hf).comp (snd.comp snd)))))
  apply (Computable.nat_rec Computable.id (const 0) hc).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change max (_ + 1) (s.after (2^n + n * peak f _)) = _
    rw [boundary,← ih]
    rfl

def data (f : ℕ → ℕ) (hf : Computable f) : ScheduledData := ⟨f,hf,id⟩

theorem cut (hf : Computable f) (s : Supply f) : (data f hf).Cut := by
  let S : Schedule := ⟨boundary s,boundary_comp hf s,strictMono_nat_of_lt_succ fun i => by
    rw [boundary]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)⟩
  refine ⟨S,?_⟩
  intro ι H i _ hi L G a x ha _ hl hg hne
  change H ≤ i at hi
  let t := boundary s (i+1)
  have low : (∑ j ∈ L, (a j * (data f hf).term (x j)).natAbs) ≤ (i+1) * peak f t := by
    apply le_trans _ (Nat.mul_le_mul_right _ (ha.trans (Nat.le_succ_of_le hi)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [Int.natAbs_mul]
    change _ * (↑(f (x j)) : ℤ).natAbs ≤ _
    rw [Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (peak_bound f (hl j hj))
  obtain ⟨d,hd,dvd⟩ := s.large (2^(i+1) + (i+1) * peak f t)
  have high : (d : ℤ) ∣ ∑ j ∈ G, a j * (data f hf).term (x j) := by
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_right
    change (d : ℤ) ∣ (f (x j) : ℤ)
    have h : boundary s (i+2) ≤ x j := hg j hj
    rw [boundary] at h
    exact Int.ofNat_dvd.mpr (dvd _ (le_of_max_le_right h))
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr high)
  rw [Int.natAbs_natCast] at h
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_succ i)) low) (hd.trans_le h)

/-- The upper bounds are for all formulas in the original numerical coding. -/
def Upper (f : ℕ → ℕ) (hf : Computable f) : Prop :=
  (∀ z, ∃ c, Compiler.Decides c (ScheduledCode.sat (data f hf) z)) ∧
  ∀ O : Set (ℕ →. ℕ), Nat.RecursiveIn O Jump.infOracle →
    Jump.Compiles O (ScheduledCode.sat (data f hf)) ∧
    Nat.RecursiveIn O (ScheduledCode.truth (data f hf))

theorem upper (hf : Computable f) (s : Supply f) : Upper f hf := by
  have hc := cut hf s
  have hi : Nat.RecursiveIn {Jump.infOracle} Jump.infOracle :=
    .oracle _ (Set.mem_singleton _)
  obtain ⟨c,_,ok⟩ := ScheduledCode.upper _ hc hi
  exact ⟨fun z => ⟨c z,ok z⟩,fun O h => ⟨ScheduledCode.upper _ hc h,ScheduledCode.truth_upper _ hc O h⟩⟩

/-- All arities, even with arbitrary computable unary colours on the
index sort. This version refers directly to f, without oracle coding. -/
theorem fixed (hf : Computable f) (s : Supply f) {X A U : Type} [Primcodable X]
    (x₀ : X) (g : U → ℕ → Prop) (hg : ∀ a, ComputablePred (g a))
    (u : X → A → ℕ) (hu : ∀ a, Computable (fun x => u x a))
    (p : Eliminate.Query Unit U A Empty) :
    ComputablePred (fun x => p.sat (fun _ i => (f i : ℤ)) g
      (fun a => (u x a : ℤ)) Empty.elim) :=
  ScheduledFront.fixed_query x₀ (cut hf s) hg hu p

end Extensions.Divisors
