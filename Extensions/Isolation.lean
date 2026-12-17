import Extensions.Density

/-! A rational version of the isolation step in Hieronymi–Schulz,
arXiv:2110.11858, Lemma 2.2. An inward moving margin replaces the
measure argument. The gap between two successive margins covers an
entire earlier interval. -/
namespace Extensions.Isolation

variable {M n v u t : ℕ} {D x : ℚ}

private theorem short (big : D*3^M < 2^n) (hd : 0 < D) (hv : v ≤ M)
    (lo : 2^n < x) (hi : x < 2^n+D) (a : (2:ℚ)^u ≤ x*3^v)
    (b : x*3^v < 2^u+D) (sep : 0 < v ∨ x*3^v = 2^u) : False := by
  have sm : D * 3^v < 2^n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hv) hd.le).trans_lt big
  have le : D < 2^n := lt_of_le_of_lt (le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))) sm
  have p := mul_lt_mul_of_pos_right lo (by positivity : (0:ℚ)<3^v)
  have q := mul_lt_mul_of_pos_right hi (by positivity : (0:ℚ)<3^v)
  have gt : (2:ℚ)^n < 2^u := by
    rcases sep with pos|e
    · have h : (3:ℚ) ≤ 3^v := le_self_pow₀ (by norm_num) (by omega)
      linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ 2^n)]
    · linarith [le_mul_of_one_le_right (by positivity : (0:ℚ) ≤ 2^n)
        (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 3) (n := v))]
  have nu : n ≤ u := le_of_not_gt fun h =>
    gt.not_ge (pow_le_pow_right₀ (by norm_num) h.le)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le nu
  rw [pow_add] at a b
  have top : (2:ℕ)^k < 3^v + 1 := by
    have h : (2:ℚ)^k < 3^v + 1 := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^n)
      linarith
    exact_mod_cast h
  have bot : (3:ℕ)^v < 2^k + 1 := by
    have h : (3:ℚ)^v < 2^k+1 := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 2^n)
      linarith
    exact_mod_cast h
  have eq : (3:ℕ)^v = 2^k := by omega
  rcases sep with pos|e
  · have := Approximation.nonzero k v pos
    simp [Approximation.error,eq] at this
  · have eq' : (3:ℚ)^v = 2^k := by exact_mod_cast eq
    rw [pow_add,← eq'] at e
    exact p.ne e.symm

private def width (D : ℚ) (v : ℕ) := D / 3^v

private theorem scale (hd : 0 < D) (h : v < t) : 3 * width D t ≤ width D v := by
  unfold width
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm 3 D,mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hd.le

private def fits (M : ℕ) (D a b : ℚ) (t : ℕ) :=
  M < t ∧ ∃ s : ℕ, a + 1/3 - 2*width D t < 2^s/3^t ∧ 2^s/3^t - width D t < b - 1/3

/-- Each target interval of length at least one contains a complete
future window of width D after rescaling, with no intermediate visit. -/
theorem isolate (hd : 0 < D) (small : 12*D < 3^M) (big : D*3^M < 2^n)
    {a b : ℚ} (lo : 2^n ≤ a) (hi : b ≤ 2^n+D) (room : a+1 ≤ b) :
    ∃ s t : ℕ, n < s ∧ 0 < t ∧ ∀ x : ℚ, 2^s < x*3^t → x*3^t < 2^s+D →
      a < x ∧ x < b ∧ ∀ v : ℕ, 0 < v → v < t → ∀ u : ℕ,
        ¬(2^u ≤ x*3^v ∧ x*3^v < 2^u+D) := by
  classical
  have ap : 0 < a := lt_of_lt_of_le (by positivity) lo
  have ex : ∃ t, fits M D a b t := by
    obtain ⟨s,t,h,k⟩ := Density.forward (by positivity : 0 < a+1/3)
      (by linarith : a+1/3 < a+2/3)
    have e : (2:ℚ)^s / 3^t * 3^t = 2^s := div_mul_cancel₀ _ (by positivity)
    have late : M < t := by
      by_contra! hle
      exact short big hd hle (by linarith : 2^n < (2:ℚ)^s / 3^t) (by linarith)
        e.ge (by linarith) (.inr e)
    have thin : width D t < 1/12 := by
      apply (div_lt_iff₀ (by positivity : (0:ℚ)<3^t)).mpr
      linarith [pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) late.le]
    exact ⟨t,late,s,by linarith [show 0 < width D t by unfold width; positivity],by linarith [show 0 < width D t by unfold width; positivity]⟩
  let t := Nat.find ex
  obtain ⟨late,s,left,right⟩ : fits M D a b t := Nat.find_spec ex
  have wt : width D t < 1/12 := by
    apply (div_lt_iff₀ (by positivity : (0:ℚ)<3^t)).mpr
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3) late.le]
  have lt : n < s := by
    have h : (2:ℚ)^n < 2^s / 3^t := by linarith
    have := (lt_div_iff₀ (by positivity)).mp h
    by_contra! ge
    exact this.not_ge ((pow_le_pow_right₀ (by norm_num) ge).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
  refine ⟨s,t,lt,by omega,?_⟩
  intro x hx hy
  have l : (2:ℚ)^s/3^t < x := (div_lt_iff₀ (by positivity)).mpr hx
  have r : x < 2^s/3^t + width D t := by
    unfold width
    rw [← add_div]
    exact (lt_div_iff₀ (by positivity)).mpr hy
  refine ⟨by linarith,by linarith,?_⟩
  intro v pos hv u hit
  by_cases early : v ≤ M
  · exact short big hd early (by linarith : 2^n < x) (by linarith)
      hit.1 hit.2 (.inl pos)
  have first : ¬fits M D a b v := Nat.find_min ex hv
  have h₁ : (2:ℚ)^u/3^v ≤ x := (div_le_iff₀ (by positivity)).mpr hit.1
  have h₂ : x < 2^u/3^v + width D v := by
    unfold width
    rw [← add_div]
    exact (lt_div_iff₀ (by positivity)).mpr hit.2
  exact first ⟨by omega,u,by linarith [scale hd hv],by linarith [scale hd hv]⟩

end Extensions.Isolation
