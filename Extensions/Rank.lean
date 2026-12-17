import Extensions.Returns
import Extensions.Batch

/-! A uniform nonadaptive list of ordinary halting questions, even when
the state count and transition program vary with the input formula. -/
namespace Extensions.Rank

open FixedQuery Jump Runs Computable Returns Batch
open scoped Classical

private theorem distinct_comp : Primrec (fun l : List ℕ => l.toFinset.card) := by
  let step (_ : List ℕ) (u : ℕ × List ℕ × ℕ) :=
    cond (decide (u.2.1.idxOf u.1 = u.2.1.length)) (u.2.2+1) u.2.2
  have hc : Primrec₂ step := by
    open Primrec in
      have l : Primrec (fun u : List ℕ × ℕ × List ℕ × ℕ => u.2.2.1) :=
        fst.comp (snd.comp snd)
      have a : Primrec (fun u : List ℕ × ℕ × List ℕ × ℕ => u.2.2.2) :=
        snd.comp (snd.comp snd)
      exact (Primrec.eq.decide.comp (list_idxOf.comp (fst.comp snd) l)
        (list_length.comp l)).cond (succ.comp a) a
  apply (Primrec.list_rec Primrec.id (Primrec.const 0) hc).of_eq
  intro l
  suffices ∀ r : List ℕ, List.recOn (motive := fun _ => ℕ) r 0
      (fun a s i => step l (a,s,i)) = r.toFinset.card from this l
  intro r
  induction r with
  | nil => simp
  | cons a r ih =>
    change step l (a,r,_) = _
    unfold List.recOn at ih
    rw [ih]
    by_cases h : a ∈ r
    · simp [step,List.idxOf_eq_length_iff,h,Finset.insert_eq_of_mem]
    · simp [step,List.idxOf_eq_length_iff,h,Finset.card_insert_of_notMem]

variable {D : ℕ × ℕ → ℕ → ℕ} {N : ℕ → ℕ}
abbrev machineAt (D : ℕ × ℕ → ℕ → ℕ) (z : ℕ) (t : ℕ) := D (z,t)

private theorem card_comp (hD : Computable₂ D) (hn : Computable N) :
    Computable₂ fun z t => (front (machineAt D z) (N z) t).card := by
  let f (u : ℕ × ℕ) (p : ℕ) := path (machineAt D u.1) p u.2
  have hf : Computable₂ f :=
    run_family hD (fst.comp fst) ((const 0).pair snd) (snd.comp fst)
  apply Computable₂.mk
  apply (distinct_comp.to_comp.comp (tab_comp (hn.comp fst) hf)).of_eq
  rintro ⟨z,t⟩
  apply congrArg Finset.card
  ext q
  simp [tab,front,f]

/-- At each proposed rank r, slot (r,0,0) asks if it is attainable.
Slot (r,p+1,q) asks for a visit to q from p at rank at most r. -/
def test (D : ℕ × ℕ → ℕ → ℕ) (N : ℕ → ℕ) (v : ℕ × ℕ) (t : ℕ) : Bool :=
  let u := v.2.unpair
  let w := u.2.unpair
  decide ((front (machineAt D v.1) (N v.1) t).card ≤ u.1) &&
    (decide (w.1 = 0) || decide (path (machineAt D v.1) w.1.pred t = w.2))

theorem test_comp (hD : Computable₂ D) (hn : Computable N) : Computable₂ (test D N) := by
  apply Computable₂.mk
  have u : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.2.unpair) := unpair.comp (snd.comp fst)
  have w := unpair.comp (snd.comp u)
  have sim := run_family hD (fst.comp fst) ((const 0).pair (Computable.pred.comp (fst.comp w))) snd
  exact Primrec.and.to_comp.comp
    (Primrec.nat_le.decide.to_comp.comp ((card_comp hD hn).comp (fst.comp fst) snd) (fst.comp u))
    (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp (fst.comp w) (const 0))
      (Primrec.eq.decide.to_comp.comp sim (snd.comp w)))

def slot (r p q : ℕ) := Nat.pair r (Nat.pair p q)
def size (n : ℕ) := slot (n+1) (n+1) (n+1)

private theorem fits {r p q n : ℕ} (hr : r ≤ n) (hp : p ≤ n) (hq : q ≤ n) :
    slot r p q < size n :=
  (Nat.pair_lt_pair_left _ (Nat.lt_succ_of_le hr)).trans (Nat.pair_lt_pair_right _
    ((Nat.pair_lt_pair_left _ (Nat.lt_succ_of_le hp)).trans
      (Nat.pair_lt_pair_right _ (Nat.lt_succ_of_le hq))))

def readBit (l : List Bool) (r p q : ℕ) := l[slot r p q]?.getD false
def select (n : ℕ) (l : List Bool) :=
  (tab (n+1) (fun r => readBit l r 0 0)).idxOf true

def row (n : ℕ) (l : List Bool) (p : ℕ) : List Bool :=
  tab n (fun q => readBit l (select n l) (p+1) q)

variable {X : Type} [Primcodable X]

private theorem slot_comp {r p q : X → ℕ} (hr : Computable r) (hp : Computable p)
    (hq : Computable q) : Computable (fun x => slot (r x) (p x) (q x)) :=
  Primrec₂.natPair.to_comp.comp hr (Primrec₂.natPair.to_comp.comp hp hq)

theorem size_comp : Computable size := slot_comp succ succ succ

private theorem read_comp {l : X → List Bool} {r p q : X → ℕ}
    (hl : Computable l) (hr : Computable r) (hp : Computable p) (hq : Computable q) :
    Computable (fun x => readBit (l x) (r x) (p x) (q x)) :=
  (list_getElem?.comp hl (slot_comp hr hp hq)).option_getD (const false)

theorem row_comp {n p : X → ℕ} {l : X → List Bool}
    (hn : Computable n) (hl : Computable l) (hp : Computable p) :
    Computable fun x => row (n x) (l x) (p x) := by
  have hc : Computable (fun x => select (n x) (l x)) :=
    Primrec.list_idxOf.to_comp.comp (const true)
      (tab_comp (f := fun x r => readBit (l x) r 0 0) (succ.comp hn)
        (read_comp (hl.comp fst) snd (const 0) (const 0)))
  exact tab_comp hn (read_comp (hl.comp fst) (hc.comp fst) (succ.comp (hp.comp fst)) snd)

private theorem select_eq (f : ℕ → Bool) {n m : ℕ} (hm : m ≤ n)
    (h : ∀ i ≤ n, f i = true ↔ m ≤ i) : (tab (n+1) f).idxOf true = m := by
  induction n, hm using Nat.le_induction with
  | base =>
    have hn : true ∉ tab m f := by
      intro hx
      obtain ⟨i,hi,e⟩ := List.mem_map.mp hx
      exact (List.mem_range.mp hi).not_ge ((h i (List.mem_range.mp hi).le).mp e)
    unfold tab at hn
    simp only [tab,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [List.idxOf_append_of_notMem hn, (h m le_rfl).mpr le_rfl]
    simp
  | succ k hmk ih =>
    have hx : true ∈ tab (k+1) f :=
      List.mem_map.mpr ⟨m,List.mem_range.mpr (by omega),(h m (by omega)).mpr le_rfl⟩
    unfold tab at hx
    rw [tab,List.range_succ,List.map_append,List.idxOf_append_of_mem hx]
    exact ih fun i hi => h i (by omega)

/-- The returned list is exactly the characteristic vector of recurrent
states, simultaneously for every legal reference run. -/
theorem batch (hD : Computable₂ D) (hn : Computable N)
    (hc : ∀ z, Closed (machineAt D z) (N z)) (hr : ∀ z, Repeats (machineAt D z) (N z)) :
    ∃ ask : ℕ × ℕ → ℕ, Computable ask ∧ ∀ z, ∀ p < N z,
      row (N z) (Batch.replies ask z (size (N z))) p =
        tab (N z) (fun q => decide (recurrent (path (machineAt D z) p) q)) := by
  obtain ⟨ask,ha,ok⟩ := questions (test_comp hD hn)
  refine ⟨ask,ha,fun z p hp => ?_⟩
  let n := N z
  let δ := machineAt D z
  let l := Batch.replies ask z (size n)
  have bit (r a b : ℕ) (h₁ : r ≤ n) (h₂ : a ≤ n) (h₃ : b ≤ n) :
      readBit l r a b = true ↔ ∃ u, (front δ n u).card ≤ r ∧
        (a = 0 ∨ path δ a.pred u = b) := by
    unfold readBit l Batch.replies
    rw [tab_get _ (fits h₁ h₂ h₃),Option.getD_some,decide_eq_true_iff,ok]
    simp [slot,test,δ,n]
  obtain ⟨t,hs⟩ := minimum δ n
  let m := (front δ n t).card
  have hm : m ≤ n := Finset.card_image_le.trans (Finset.card_range n).le
  have sel : select n l = m := by
    apply select_eq _ hm
    intro i hi
    rw [bit i 0 0 hi (Nat.zero_le _) (Nat.zero_le _)]
    exact ⟨fun ⟨u,hu,_⟩ => (hs u).trans hu, fun h => ⟨t,h,Or.inl rfl⟩⟩
  change tab n (fun q => readBit l (select n l) (p+1) q) = _
  rw [sel]
  apply List.map_congr_left
  intro q hq
  rw [Bool.eq_iff_iff,decide_eq_true_iff,bit m (p+1) q hm hp (List.mem_range.mp hq).le,
    recurrent_iff (hc z) (hr z) hs hp q]
  simp [δ,n,m]

end Extensions.Rank
