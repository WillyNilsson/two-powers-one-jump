import FixedQuery.Runs

/-! Prefix images of a deterministic machine reading a recurrent word.
The state bound may depend on the machine. Only the states below it matter. -/

namespace Extensions.Returns

open FixedQuery.Runs Finset

def Repeats (D : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ L N, ∃ d ≥ N, ∀ k < L, ∀ p < n, D (d+k) p = D k p

def Closed (D : ℕ → ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k, ∀ p < n, D k p < n

def path (D : ℕ → ℕ → ℕ) (p t : ℕ) := run D (0,p) t

def front (D : ℕ → ℕ → ℕ) (n t : ℕ) :=
  (range n).image (fun p => path D p t)

def Stable (D : ℕ → ℕ → ℕ) (n t : ℕ) : Prop :=
  ∀ u, (front D n t).card ≤ (front D n u).card

variable {D : ℕ → ℕ → ℕ} {n t : ℕ}

theorem bounded (hc : Closed D n) {p : ℕ} (hp : p < n) (i k : ℕ) :
    run D (i,p) k < n := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    by_cases h : i ≤ k
    · rw [run_next _ _ _ h]
      exact hc k _ ih
    · rw [run_before _ _ _ (by show k+1 ≤ i; omega)]
      exact hp

private theorem restart (D : ℕ → ℕ → ℕ) (p t u : ℕ) (h : t ≤ u) :
    run D (t, path D p t) u = path D p u := by
  exact (Meet.later (δ := D) (p := (t,path D p t)) (r := (0,p)) (t := t)
    ⟨le_rfl, Nat.zero_le _, run_before _ _ _ le_rfl⟩ u h).2.2

private theorem copy (hc : Closed D n) {d L : ℕ}
    (h : ∀ k < L, ∀ p < n, D (d+k) p = D k p) {p : ℕ} (hp : p < n)
    (k : ℕ) (hk : k ≤ L) :
    run D (d,p) (d+k) = path D p k := by
  induction k with
  | zero => exact run_before _ _ _ le_rfl
  | succ k ih =>
    unfold path at *
    rw [← Nat.add_assoc, run_next _ _ _ (Nat.le_add_right d k),
      run_next _ (0,p) k (Nat.zero_le _), ih (by omega)]
    exact h k hk _ (bounded hc hp 0 k)

theorem minimum (D : ℕ → ℕ → ℕ) (n : ℕ) : ∃ t, Stable D n t := by
  classical
  let P (k : ℕ) := ∃ i, (front D n i).card = k
  have hex : ∃ k, P k := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec hex
  exact ⟨t,fun u => ht.trans_le (Nat.find_min' hex ⟨u,rfl⟩)⟩

private theorem advance (D : ℕ → ℕ → ℕ) (n : ℕ) {t u : ℕ} (h : t ≤ u) :
    (front D n t).image (fun x => run D (t,x) u) = front D n u := by
  simp only [front, image_image, Function.comp_def, restart D _ t u h]

theorem later (hs : Stable D n t) {u : ℕ} (hu : t ≤ u) : Stable D n u := by
  intro v
  rw [← advance D n hu]
  exact card_image_le.trans (hs v)

/-- All legal starts merge with time-zero runs, even if a candidate table
has incorrect verdicts. The same time works for all states at a given cut. -/
theorem synchronize (hc : Closed D n) (hr : Repeats D n) (i : ℕ) :
    ∃ u ≥ i, ∀ p < n, ∃ a < n, run D (i,p) u = path D a u := by
  obtain ⟨t,hs⟩ := minimum D n
  obtain ⟨d,hd,h⟩ := hr t i
  have sub : front D n (d+t) ⊆ front D n t := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hp' : path D p d < n := bounded hc (mem_range.mp hp) 0 d
    refine mem_image.mpr ⟨path D p d, mem_range.mpr hp', ?_⟩
    rw [← copy hc h hp' t le_rfl]
    exact restart D p d _ (Nat.le_add_right _ _)
  have eq := eq_of_subset_of_card_le sub (hs (d+t))
  refine ⟨d+t,by omega,fun p hp => ?_⟩
  have hm : run D (i,p) (d+t) ∈ front D n (d+t) := by
    rw [eq]
    have hpd := bounded hc hp i d
    refine mem_image.mpr ⟨_,mem_range.mpr hpd,?_⟩
    rw [← copy hc h hpd t le_rfl]
    exact (Meet.later (δ := D) (p := (d,run D (i,p) d)) (r := (i,p)) (t := d)
      ⟨le_rfl,hd,run_before _ _ _ le_rfl⟩ _ (Nat.le_add_right d t)).2.2
  obtain ⟨a,ha,e⟩ := mem_image.mp hm
  exact ⟨a,mem_range.mp ha,e.symm⟩

/-- After minimum rank, a single visit is an infinite visit. The proof
counts states which eventually avoid q. A sufficiently long return maps
them injectively to states which never visit q from the chosen cut on. -/
theorem visit (hc : Closed D n) (hr : Repeats D n) (hs : Stable D n t)
    {p : ℕ} (hp : p < n) : recurrent (path D p) (path D p t) := by
  classical
  let q := path D p t
  let Bad (a : ℕ) := ¬recurrent (path D a) q
  have stop (a : ℕ) : ∃ b, Bad a → ∀ k ≥ b, path D a k ≠ q := by
    by_cases h : Bad a
    · unfold Bad recurrent at h
      push Not at h
      exact ⟨_,fun _ => Classical.choose_spec h⟩
    · exact ⟨0,fun hb => (h hb).elim⟩
  have first (a : ℕ) : ∃ b, (∃ k ≥ t, path D a k = q) → t ≤ b ∧ path D a b = q := by
    by_cases h : ∃ k ≥ t, path D a k = q
    · exact ⟨_,fun _ => Classical.choose_spec h⟩
    · exact ⟨t,fun he => (h he).elim⟩
  choose b hb using stop
  choose w hw using first
  let L := t + (range n).sup w
  obtain ⟨d,hd,h⟩ := hr L ((range n).sup b)
  let f (x : ℕ) := run D (t,x) (d+t)
  have inj : Set.InjOn f (↑(front D n t) : Set ℕ) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    unfold f
    rw [advance D n (Nat.le_add_left _ _)]
    exact hs _
  let B := ((range n).filter Bad).image (fun a => path D a t)
  have bs : B ⊆ front D n t := image_mono _ (filter_subset _ _)
  have send (x : ℕ) (hx : x ∈ B) : f x ∈ B ∧ f x ≠ q := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,bad⟩ := mem_filter.mp ha
    let y := path D a d
    have hy : y ∈ range n := mem_range.mpr (bounded hc (mem_range.mp ha) 0 d)
    have matchRun (k : ℕ) (hk : k ≤ L) : path D a (d+k) = path D y k :=
      (restart D a d _ (Nat.le_add_right _ _)).symm.trans (copy hc h (mem_range.mp hy) k hk)
    have avoid : ¬∃ k ≥ t, path D y k = q := by
      intro hit
      have hw' : w y ≤ L := (le_sup (f := w) hy).trans (Nat.le_add_left _ _)
      exact hb a bad (d+w y) (((le_sup (f := b) ha).trans hd).trans
        (Nat.le_add_right _ _)) ((matchRun _ hw').trans (hw y hit).2)
    have by' : Bad y := fun recurs => avoid (recurs t)
    change run D (t,path D a t) (d+t) ∈ B ∧ run D (t,path D a t) (d+t) ≠ q
    rw [restart D a t _ (Nat.le_add_left _ _), matchRun t (Nat.le_add_right _ _)]
    exact ⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by'⟩,rfl⟩,fun e => avoid ⟨t,le_rfl,e⟩⟩
  have eq : B.image f = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun x hx => (send x hx).1)
    (card_image_of_injOn (inj.mono (show (↑B : Set ℕ) ⊆ ↑(front D n t) from bs))).ge
  by_contra fail
  have mem : q ∈ B := mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hp,fail⟩,rfl⟩
  rw [← eq] at mem
  obtain ⟨x,hx,e⟩ := mem_image.mp mem
  exact (send x hx).2 e

/-- Only prefix ranks and finite visits enter the two existential tests. -/
theorem recurrent_iff (hc : Closed D n) (hr : Repeats D n) (hs : Stable D n t)
    {p : ℕ} (hp : p < n) (q : ℕ) :
    recurrent (path D p) q ↔
      ∃ u, (front D n u).card ≤ (front D n t).card ∧ path D p u = q := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := h t
    exact ⟨u,later hs hu t,e⟩
  · rintro ⟨u,hu,rfl⟩
    exact visit hc hr (fun v => hu.trans (hs v)) hp

end Extensions.Returns
