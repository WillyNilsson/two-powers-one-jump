import FixedQuery.Separation
import FixedQuery.SuffixWord
import FixedQuery.EliminateSyntax

/-!
Turning index quantifiers into point quantifiers. One extra variable is
forced to lie in the initial block. It carries the input-dependent part
of a comparison, including the case of no sequence terms. The stage is
chosen only after taking a maximum over the entire formula.
-/
namespace FixedQuery.Front
open Local Separation Eliminate
variable {X A I V U : Type} [Primcodable X] {B : ℕ}

def seq (B : ℕ) (_ : Unit) (n : ℕ) : ℤ := ↑(n * B^n)

def Good (b : X) (x : X) (s : ℕ) (ρ : V → Local.Point) :=
  ∀ j, (ρ j).index ∈ (dyadic b).cells (x,s) (ρ j).block

def Translates (b : X) (f : X → (V → Local.Point) → Prop) (o : V) : Prop :=
  ∃ (l : X → ℕ) (p : Formula (dyadic b) V), Computable l ∧ p.Effective ∧
    ∀ x s, l x ≤ s → ∀ ρ, Good b x s ρ → (ρ o).block = 0 →
      (p.sat (x,s) ρ ↔ f x ρ)

private theorem unary (b : X) (o i : V) {g : ℕ → Prop} (hg : ComputablePred g) :
    Translates b (fun _ ρ => g (ρ i).index) o := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hg
  let a : Atom (dyadic b) V := {
    vars := [i]
    used := ⟨i, by simp⟩
    rad := 0
    height := 0
    test := fun _ ρ => f (ρ i).index
    depends := fun _ _ _ h => by rw [h i (by simp)]
    narrow := by
      intro _ ρ _ j hj k hk
      simp only [List.mem_singleton] at hj hk
      simp [hj,hk,Near]
    stable := fun _ _ _ _ h => congrArg f (h i (by simp)).2.2.2 }
  exact ⟨fun _ => 0,.atom a,Computable.const 0,fun _ h => hf.comp (h i).2,
    fun _ _ _ _ _ _ => Iff.rfl⟩

private theorem next (b : X) (o : V) {g : X → ℕ → (V → Local.Point) → Prop}
    (h : Translates b (fun x ρ => g x (ρ none).index (ρ ∘ some)) (some o)) :
    Translates b (fun x ρ => ∃ n, g x n ρ) o := by
  obtain ⟨l,p,hl,hp,e⟩ := h
  refine ⟨l,.ex p,hl,hp,?_⟩
  intro x s hs ρ hr ho
  have eq (k n : ℕ) (hm : n ∈ (dyadic b).cells (x,s) k) :=
    e x s hs (Local.push ⟨k,n⟩ ρ) (by rintro (_|j); exact hm; exact hr j) ho
  unfold Formula.sat ExistsPoint
  constructor
  · rintro ⟨k,n,hm,hw⟩
    exact ⟨n,(eq k n hm).mp hw⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := cells_cover b (x,s) n
    exact ⟨k,n,hk,(eq k n hk).mpr hn⟩

variable {g : U → ℕ → Prop} {u : X → A → ℕ}

def Represents (B : ℕ) (g : U → ℕ → Prop) (u : X → A → ℕ) (b : X)
    (p : Form Unit U A I) : Prop :=
  ∀ {V : Type} (o : V) (j : I → V), Translates b
    (fun x ρ => p.sat (seq B) g (fun a => (u x a : ℤ)) (fun i => (ρ (j i)).index)) o

/-- Only the atomic cases require new arithmetic. -/
theorem lift_atoms (b : X) (hg : ∀ a, ComputablePred (g a))
    (hpos : ∀ {J : Type} (t : Term Unit A J), Represents B g u b (.pos t))
    (hdvd : ∀ {J : Type} (d : ℕ) (hd : 0 < d) (t : Term Unit A J),
      Represents B g u b (.dvd d hd t)) (p : Form Unit U A I) : Represents B g u b p := by
  induction p with
  | pos t => exact hpos t
  | dvd d hd t => exact hdvd d hd t
  | test a i => exact fun o j => unary b o (j i) (hg a)
  | neg p ih =>
    intro V o j
    obtain ⟨l,q,hl,hq,e⟩ := ih o j
    exact ⟨l,.neg q,hl,hq,fun x s h ρ hr ho => not_congr (e x s h ρ hr ho)⟩
  | conj p r ih jh =>
    intro V o j
    obtain ⟨l,q,hl,hq,e⟩ := ih o j
    obtain ⟨m,w,hm,hw,e'⟩ := jh o j
    refine ⟨fun x => max (l x) (m x),.conj q w,
      Primrec.nat_max.to_comp.comp hl hm,⟨hq,hw⟩,?_⟩
    intro x s h ρ hr ho
    exact and_congr (e x s (le_of_max_le_left h) ρ hr ho)
      (e' x s (le_of_max_le_right h) ρ hr ho)
  | @ex J p ih =>
    intro V o j
    apply next (g := fun x n ρ => p.sat (seq B) g (fun a => (u x a : ℤ))
      (Eliminate.push n (fun i => (ρ (j i)).index))) b o
    have e (ρ : Option V → Local.Point) :
        Eliminate.push (ρ none).index (fun i => ((ρ ∘ some) (j i)).index) =
        fun i => (ρ (Option.map j i)).index := by funext i; cases i <;> rfl
    simp_rw [e]
    exact ih (some o) (Option.map j)

private def zeroBlock (b : X) : Formula (dyadic b) (Option Empty) :=
  .word (.neg (.ex (.neg (.le (some none) none))))

omit [Primcodable X] in
private theorem zero_iff (b : X) (i : X × ℕ) (ρ : Option Empty → Local.Point) :
    (zeroBlock b).sat i ρ ↔ (ρ none).block = 0 := by
  change (¬∃ k : ℕ, ¬ (ρ none).block ≤ k) ↔ _
  exact ⟨fun h => Nat.eq_zero_of_le_zero (by by_contra hn; exact h ⟨0,hn⟩),
    fun h ⟨k,hk⟩ => hk (h ▸ Nat.zero_le _)⟩

theorem decide_form (b : X) {p : Form Unit U A Empty}
    (h : Represents B g u b p) :
    ComputablePred (fun x => p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim) := by
  obtain ⟨l,q,hl,hq,e⟩ := h (V := Option Empty) none Empty.elim
  have he : (zeroBlock b).Effective := trivial
  apply Suffix.point (.ex (.conj (zeroBlock b) q)) ⟨he,hq⟩ (dyadic_cells b) Computable.snd
    (choose := fun x => (x,l x)) (Computable.id.pair hl)
  intro x
  have eq (n) (hn : n ∈ (dyadic b).cells (x,l x) 0) :
      q.sat (x,l x) (Local.push ⟨0,n⟩ Empty.elim) ↔
      p.sat (seq B) g (fun a => (u x a : ℤ)) Empty.elim := by
    refine (e x (l x) le_rfl _ ?_ rfl).trans ?_
    · rintro (_|a)
      · exact hn
      · exact nomatch a
    · exact Iff.of_eq (congrArg (fun ν => p.sat (seq B) g (fun a => (u x a : ℤ)) ν)
        (funext fun a => nomatch a))
  constructor
  · intro hx
    have h0 := cells_zero b (x,l x)
    exact ⟨0,0,h0,(zero_iff b _ _).mpr rfl,(eq 0 h0).mpr hx⟩
  · rintro ⟨k,n,hn,hk,hx⟩
    have h0 : k = 0 := (zero_iff b _ _).mp hk
    subst k
    exact (eq n hn).mp hx

end FixedQuery.Front
