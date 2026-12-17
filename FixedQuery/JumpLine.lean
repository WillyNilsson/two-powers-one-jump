import FixedQuery.Numerical

/-!
# Uniform enumeration of accepted thresholds

A certificate contains the program, the emitted tag and label, and the
entire raw tuple. The program identifies a supported coefficient. This
avoids any need for a computable map from arbitrary coefficients to the
syntax of the two systems.
-/

namespace FixedQuery.Jump

open Nat.Partrec (Code)
open Computable
open Interface (coefficient coefficient_computable)

variable {B n m : ℕ} (M : Numerical.Realization B n m)

private abbrev Certificate (n m : ℕ) := Code × (Bool × ℕ) × Raw.Event n m

private def checkLine (p : ℕ × ℕ) (c : Certificate n m) : Bool :=
  decide (p.1 = coefficient B c.1) &&
    (M.test (c.1, c.2.1) c.2.2 && decide (p.2 ≤ (M.system c.1).anchor c.2.2))

private theorem checkLine_computable : Computable₂ (checkLine M) := by
  apply Computable₂.mk
  have hc : Computable (fun x : (ℕ × ℕ) × Certificate n m => x.2.1) := fst.comp snd
  have hv : Computable (fun x : (ℕ × ℕ) × Certificate n m => x.2.2.1) :=
    fst.comp (snd.comp snd)
  have hr : Computable (fun x : (ℕ × ℕ) × Certificate n m => x.2.2.2) :=
    snd.comp (snd.comp snd)
  exact Primrec.and.to_comp.comp
    (Primrec.eq.decide.to_comp.comp (fst.comp fst) ((coefficient_computable B).comp hc))
    (Primrec.and.to_comp.comp (M.test_comp.comp (hc.pair hv) hr)
      (Primrec.nat_le.decide.to_comp.comp (snd.comp fst) (M.anchor_comp.comp hc hr)))

private theorem checkLine_iff (z i : ℕ) :
    Compiler.Line (M.F z) i ↔ ∃ c, checkLine M (z,i) c = true := by
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨p, rfl⟩ := M.supported z x hx
    rw [← M.at_power] at hx hi
    have ht := (M.spec p ((M.system p).tag x, M.label p x) x).mpr ⟨hx, rfl⟩
    exact ⟨(p, ((M.system p).tag x, M.label p x), x), by simp [checkLine, ht, hi]⟩
  · rintro ⟨⟨p,v,x⟩, h⟩
    simp only [checkLine, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, ht, hi⟩ := h
    rw [← M.at_power]
    exact ⟨x, ((M.spec p v x).mp ht).1, hi⟩

private theorem number_test {α : Type} [Primcodable α] (f : ℕ × ℕ → α → Bool)
    (hf : Computable₂ f) :
    ∃ T : ℕ × ℕ → ℕ → Bool, Computable₂ T ∧
      ∀ p, (∃ x, f p x = true) ↔ ∃ w, T p w = true := by
  let T (p : ℕ × ℕ) (w : ℕ) :=
    ((Encodable.decode (α := α) w).map (f p)).getD false
  refine ⟨T, ?_, fun p => ?_⟩
  · have hc : Computable (fun q : (ℕ × ℕ) × ℕ =>
        (Encodable.decode (α := α) q.2).map (f q.1)) :=
      (Computable.map_decode_iff (f := f)).mpr hf
    exact hc.option_getD (const false)
  · constructor
    · rintro ⟨c, hc⟩
      exact ⟨Encodable.encode c, by simp [T, hc]⟩
    · rintro ⟨w, hw⟩
      cases hd : Encodable.decode (α := α) w with
      | none => simp [T, hd] at hw
      | some c => exact ⟨c, by simpa [T, hd] using hw⟩

/-- A single total Boolean test enumerates the line for all coefficients.
Malformed certificates are rejected. -/
theorem line_ce :
    ∃ T : ℕ × ℕ → ℕ → Bool, Computable₂ T ∧
      ∀ z i, Compiler.Line (M.F z) i ↔ ∃ w, T (z,i) w = true := by
  obtain ⟨T, hc, he⟩ := number_test (checkLine M) (checkLine_computable M)
  exact ⟨T, hc, fun z i => (checkLine_iff M z i).trans (he (z,i))⟩

theorem line_down (z i j : ℕ) (h : i ≤ j) :
    Compiler.Line (M.F z) j → Compiler.Line (M.F z) i :=
  fun ⟨x, hx, hj⟩ => ⟨x, hx, h.trans hj⟩

end FixedQuery.Jump
