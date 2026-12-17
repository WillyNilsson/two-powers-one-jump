import Extensions.Divisors

/-! Integer linear recurrences, including signed observations. All the
computability needed for the search follows from the recurrence itself. -/
namespace Extensions.Recurrences

open Computable Divisors FixedQuery

variable {r : ℕ} {u : ℕ → ℤ} {c : Fin r → ℤ}

def Equation (c : Fin r → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ n, u (n+r) = ∑ i, c i * u (n+i.val)

/-- The zero sentinel is present at every negative time. -/
def clipped (u : ℕ → ℤ) (n : ℕ) := (u n).toNat

private def digits (x : ℤ) := (x.toNat,(-x).toNat)
private def value (p : ℕ × ℕ) : ℤ := p.1 - (p.2 : ℤ)

private theorem unpack (x : ℤ) : value (digits x) = x := by unfold value digits; omega

private def Encodes {X : Type} [Primcodable X] (g : X → ℤ) :=
  Computable (fun x => digits (g x))

private theorem normalize {X : Type} [Primcodable X] {g : X → ℤ} {a b : X → ℕ}
    (ha : Computable a) (hb : Computable b) (he : ∀ x, g x = (a x : ℤ) - b x) : Encodes g := by
  apply ((Primrec.nat_sub.to_comp.comp ha hb).pair
    (Primrec.nat_sub.to_comp.comp hb ha)).of_eq
  intro x
  rw [he]
  unfold digits
  apply Prod.ext <;> dsimp <;> omega

private theorem lincomb {X : Type} [Primcodable X] (c : Fin r → ℤ) (g : Fin r → X → ℕ × ℕ)
    (hg : ∀ i, Computable (g i)) (s : Finset (Fin r)) :
    Encodes (fun x => ∑ i ∈ s, c i * value (g i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (const (digits 0)).of_eq (by simp)
  | @insert i s hi ih =>
    let a := (digits (c i)).1
    let b := (digits (c i)).2
    have mul := Primrec.nat_mul.to_comp
    have add := Primrec.nat_add.to_comp
    have p := fst.comp (hg i)
    have q := snd.comp (hg i)
    unfold Encodes at ih
    refine normalize (add.comp (add.comp (mul.comp (const a) p) (mul.comp (const b) q)) (fst.comp ih))
      (add.comp (add.comp (mul.comp (const a) q) (mul.comp (const b) p)) (snd.comp ih)) ?_
    intro x
    rw [Finset.sum_insert hi]
    have eq : c i = (a : ℤ) - b := (unpack _).symm
    have tail := unpack (∑ j ∈ s, c j * value (g j x))
    unfold value at tail ⊢
    simp only [Nat.cast_add,Nat.cast_mul]
    rw [eq]
    rw [sub_mul,mul_sub,mul_sub]
    omega

private def history (l : List (ℕ × ℕ)) (k : ℕ) := l[k]?.getD (0,0)

private theorem coded (h : Equation c u) : Encodes u := by
  let init := (List.range r).map (fun i => digits (u i))
  let read (i : Fin r) (l : List (ℕ × ℕ)) := history l (l.length-r+i.val)
  have hc : ∀ i, Computable (read i) := fun i =>
    (list_getElem?.comp Computable.id (Primrec.nat_add.to_comp.comp
      (Primrec.nat_sub.to_comp.comp list_length (const r)) (const i.val))).option_getD (const (0,0))
  let next (l : List (ℕ × ℕ)) :=
    if l.length < r then history init l.length
    else digits (∑ i, c i * value (read i l))
  have hn : Computable next := by
    refine ((Primrec.nat_lt.decide.to_comp.comp list_length (const r)).cond
      ((list_getElem?.comp (const init) list_length).option_getD (const (0,0)))
      (lincomb c read hc Finset.univ)).of_eq ?_
    intro l
    simp [next,history,Bool.cond_decide]
  have build : Computable₂ (fun (_ : ℕ) (n : ℕ) => digits (u n)) := by
    apply Computable.nat_strong_rec _ (g := fun _ l => some (next l))
      (option_some.comp (hn.comp snd))
    intro _ n
    let l := (List.range n).map (fun i => digits (u i))
    change some (next l) = _
    have hl : l.length = n := by simp [l]
    unfold next
    rw [hl]
    by_cases small : n < r
    · simp [small,history,init]
    rw [if_neg small]
    have get (i : Fin r) : value (read i l) = u (n-r+i.val) := by
      have hi : n-r+i.val < n := by omega
      unfold read history
      rw [hl]
      simp [l,hi,unpack]
    simp_rw [get]
    rw [← h, Nat.sub_add_cancel (by omega : r ≤ n)]
  exact build.comp (const 0) Computable.id

theorem clip_comp (h : Equation c u) : Computable (clipped u) :=
  fst.comp (coded h)

private theorem abs_comp (h : Equation c u) : Computable (fun i => (u i).natAbs) := by
  apply (Primrec.nat_add.to_comp.comp (fst.comp (coded h)) (snd.comp (coded h))).of_eq
  intro i
  unfold digits
  omega

/-- A witness only needs one window of length equal to the recurrence order. -/
def Content (r : ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ M : ℕ, ∃ d > M, ∃ k : ℕ, ∀ i : Fin r, (d : ℤ) ∣ u (k+i.val)

theorem propagate (h : Equation c u) {d : ℤ} {k : ℕ}
    (block : ∀ i : Fin r, d ∣ u (k+i.val)) : ∀ n ≥ k, d ∣ u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases early : n-k < r
    · simpa only [Nat.add_sub_of_le hn] using block ⟨n-k,early⟩
    rw [← Nat.sub_add_cancel (show r ≤ n by omega),h]
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (ih (n-r+i.val) (by omega) (by omega)) _

private def check (r : ℕ) (u : ℕ → ℤ) (M p : ℕ) : Prop :=
  M < p.unpair.1 ∧ ∀ i : Fin r, (p.unpair.1 : ℤ) ∣ u (p.unpair.2+i.val)

private theorem check_comp (h : Equation c u) :
    ComputablePred (fun p : ℕ × ℕ => check r u p.1 p.2) := by
  classical
  have conj {P Q : ℕ × ℕ → Prop} (hp : ComputablePred P) (hq : ComputablePred Q) :
      ComputablePred (fun x => P x ∧ Q x) := by
    exact ⟨inferInstance,(Primrec.and.to_comp.comp hp.decide hq.decide).of_eq (by simp)⟩
  have d : Computable (fun p : ℕ × ℕ => p.2.unpair.1) := fst.comp (unpair.comp snd)
  have k : Computable (fun p : ℕ × ℕ => p.2.unpair.2) := snd.comp (unpair.comp snd)
  have test (i : Fin r) : ComputablePred
      (fun p : ℕ × ℕ => (p.2.unpair.1 : ℤ) ∣ u (p.2.unpair.2+i.val)) := by
    have hc := Primrec.nat_mod.to_comp.comp
      ((abs_comp h).comp (Primrec.nat_add.to_comp.comp k (const i.val))) d
    refine (Primrec.eq.decide.to_comp.comp hc (const 0)).computablePred.of_eq ?_
    intro p
    rw [← Nat.dvd_iff_mod_eq_zero,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  have all (s : Finset (Fin r)) : ComputablePred
      (fun p : ℕ × ℕ => ∀ i ∈ s, (p.2.unpair.1 : ℤ) ∣ u (p.2.unpair.2+i.val)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨inferInstance,(const true).of_eq (by simp)⟩
    | @insert i s _ ih => exact (conj (test i) ih).of_eq fun _ => by simp
  exact (conj (Primrec.nat_lt.decide.to_comp.comp fst d).computablePred (all Finset.univ)).of_eq
    fun _ => by simp [check]

/-- Search unboundedly over divisors and windows. There is no supplied
modulus of growth, bound on exceptional indices or factorization algorithm. -/
theorem supply (h : Equation c u) (big : Content r u) : Nonempty (Supply (clipped u)) := by
  classical
  have ex (M) : ∃ p, check r u M p := by
    obtain ⟨d,hd,k,hk⟩ := big M
    exact ⟨Nat.pair d k,by simpa [check] using And.intro hd hk⟩
  have hc := Computable.find (P := check r u) (check_comp h) ex
  refine ⟨⟨_,snd.comp (unpair.comp hc),?_⟩⟩
  intro M
  obtain ⟨hd,hk⟩ := Nat.find_spec (ex M)
  refine ⟨_,hd,fun n hn => ?_⟩
  have hv := propagate h hk n hn
  by_cases pos : 0 ≤ u n
  · apply Int.ofNat_dvd.mp
    rwa [clipped,Int.toNat_of_nonneg pos]
  · simp [clipped,Int.toNat_of_nonpos (le_of_not_ge pos)]

theorem content_upper (h : Equation c u) (big : Content r u) : Upper (clipped u) (clip_comp h) :=
  upper (clip_comp h) (supply h big).some

/-- A simple sufficient condition on the input coefficients. -/
theorem common_factor (h : Equation c u) {b : ℕ} (hb : 2 ≤ b)
    (hc : ∀ i, (b : ℤ) ∣ c i) : Content r u := by
  have tail (m n : ℕ) (hn : m*r ≤ n) : (b : ℤ)^m ∣ u n := by
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul] at hn
      rw [← Nat.sub_add_cancel (show r ≤ n by omega), h, pow_succ']
      apply Finset.dvd_sum
      intro i _
      exact mul_dvd_mul (hc i) (ih (n-r+i.val) (by omega))
  intro M
  refine ⟨b^M,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb M),M*r,fun i => ?_⟩
  rw [Nat.cast_pow]
  exact tail M _ (Nat.le_add_right _ _)

theorem factor_upper (h : Equation c u) {b : ℕ} (hb : 2 ≤ b) (hc : ∀ i, (b : ℤ) ∣ c i) :
    Upper (clipped u) (clip_comp h) :=
  content_upper h (common_factor h hb hc)

end Extensions.Recurrences
