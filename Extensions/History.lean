import Extensions.Trace

/-! Exact correspondence between finite certificate windows and halting.
Malformed windows are allowed. The local rules force an actual computation
from the chosen first mark up to the chosen last mark. -/
namespace Extensions.History

open OAI.SingleFold Counter Words Pooling Trace

variable {Q J : Type} [Fintype Q] [Fintype J] {b c N : ℕ} {y : ℕ → ℕ}

private theorem through (h : ∀ i < N, Words.next b c (y i) (y (i+1)))
    (i j : ℕ) (e : i+j ≤ N) : advance b c (y i) j (y (i+j)) := by
  induction j generalizing i with
  | zero => rw [advance,add_zero]
  | succ j ih =>
    rw [advance]
    refine ⟨_,h i (by omega),?_⟩
    rw [show i+j.succ = i+1+j by omega]
    exact ih _ (by omega)

private theorem covers (h : ∀ i < N, Words.next b c (y i) (y (i+1)))
    {k z : ℕ} (hk : k ≤ N) (lo : y 0 ≤ z) (hi : z < y k) (hm : mark b c z) :
    ∃ i < k, y i = z := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases lt_trichotomy z (y k) with l|e|g
    · obtain ⟨i,lt,a⟩ := ih (by omega) l
      exact ⟨i,by omega,a⟩
    · exact ⟨k,by omega,e.symm⟩
    · exact ((h k hk).2.2 z g hi hm).elim

private theorem ordered (h : ∀ i < N, Words.next b c (y i) (y (i+1)))
    {i j : ℕ} (le : i ≤ j) (hj : j ≤ N) : y i ≤ y j := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  have a := through h i (j-i) (by omega)
  rw [Nat.add_sub_of_le le] at a
  exact (advance_pos a (by omega)).le

/-- Column zero delimits a row. All other columns carry strictly
positive exponents relative to the same base. -/
noncomputable def stream (a : ℕ → Cfg Q J) (i : ℕ) : ℕ :=
  let v := a (i / width J)
  let r := i % width J
  if r = 0 then 0 else
    if h : r-2 < Fintype.card J ∧ 2 ≤ r then
      v.value ((Fintype.equivFin J).symm ⟨r-2,h.1⟩) + 1
    else idx v.state + 1

private theorem split (J : Type) [Fintype J] (t : ℕ) {j : ℕ} (h : j < width J) :
    (t*width J+j)/width J = t ∧ (t*width J+j)%width J = j := by
  have pos : 0 < width J := by unfold width; omega
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt h,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

private theorem marker (a : ℕ → Cfg Q J) (i : ℕ) :
    stream a i = 0 ↔ i % width J = 0 := by
  unfold stream
  dsimp only
  split_ifs <;> simp_all

private theorem output (a : ℕ → Cfg Q J) (t : ℕ) :
    stream a (t*width J+1) = idx (a t).state+1 := by
  have h := split J t (show 1 < width J by unfold width; omega)
  simp [stream,h.1,h.2]

private theorem register (a : ℕ → Cfg Q J) (t : ℕ) (j : J) :
    stream a (t*width J+(idx j+2)) = (a t).value j + 1 := by
  have hj : idx j < Fintype.card J := (Fintype.equivFin J j).isLt
  have h := split J t (show idx j+2 < width J by unfold width; omega)
  simp only [stream,h.1,h.2]
  simp [hj]
  simp [idx]

theorem write (a : ℕ → Cfg Q J) (T : ℕ) :
    ∃ (b c : ℕ) (y : ℕ → ℕ), power 2 b ∧ power 2 c ∧
      (∀ t ≤ T, token b c (y t) b ∧ row b c (y t) (a t)) ∧
      (∀ t < T, advance b c (y t) (width J) (y (t+1)) ∧ y (t+1) ≤ y T) ∧
      ∀ z, y 0 ≤ z → z < y T → token b c z b → ∃ t < T, y t = z := by
  let W := width J
  have pos : 0 < W := by unfold W width; omega
  let L := T*W+W
  obtain ⟨k,R,x,hit,order⟩ := realize L (stream a)
  let b := 2^k
  let c := 2^(k+R)
  have hc : power 2 c := ⟨_,rfl⟩
  have seen (t) (ht : t ≤ T) (j) (hj : j < W) :
      cell b c (x (t*W)) j (b * 2^(stream a (t*W+j))) := by
    have le : t*W+j ≤ L := Nat.add_le_add (Nat.mul_le_mul_right _ ht) hj.le
    refine ⟨_,through order _ _ le,?_⟩
    simpa only [pow_add,b,c] using hit _ le
  refine ⟨b,c,fun t => x (t*W),⟨_,rfl⟩,hc,?_,?_,?_⟩
  · intro t ht
    have base := hit (t*W) ((Nat.mul_le_mul_right W ht).trans (Nat.le_add_right _ _))
    rw [(marker a _).mpr (Nat.mul_mod_left _ _),add_zero] at base
    refine ⟨base,?_,fun j => ?_⟩
    · have h := seen t ht 1 (by unfold W width; omega)
      rw [output] at h
      exact h
    · have h := seen t ht (idx j+2) (by
        have hj : idx j < Fintype.card J := (Fintype.equivFin J j).isLt
        unfold W width
        omega)
      rw [register] at h
      exact h
  · intro t ht
    have bound := Nat.mul_le_mul_right W ht
    refine ⟨?_,ordered order bound (Nat.le_add_right _ _)⟩
    change advance b c (x (t*W)) W (x ((t+1)*W))
    rw [Nat.succ_mul]
    exact through order _ _ (by rw [← Nat.succ_mul]; exact bound.trans (Nat.le_add_right _ _))
  · intro z lo hi tok
    change x (0*W) ≤ z at lo
    rw [Nat.zero_mul] at lo
    obtain ⟨i,lt,rfl⟩ := covers order (Nat.le_add_right (T*W) W) lo hi ⟨_,tok⟩
    have eq := unique hc (hit i (by unfold L; omega)) tok
    have h : k + stream a i = k := Nat.pow_right_injective (by decide : 2 ≤ 2) eq
    have md := (marker a i).mp (by omega)
    have div : i / W * W = i := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero md)
    exact ⟨i/W,(Nat.div_lt_iff_lt_mul pos).mpr lt,congrArg x div⟩

variable [DecidableEq J]

def valid (M : Machine Q J) (d : J → ℕ) (b c first last : ℕ) :=
  power 2 b ∧ power 2 c ∧ first ≤ last ∧ token b c first b ∧
  row b c first (⟨M.start,d⟩ : Cfg Q J) ∧ state b c last M.halt ∧
  ∀ y, first ≤ y → y < last → token b c y b →
    ∃ z, z ≤ last ∧ advance b c y (width J) z ∧ token b c z b ∧ transition M b c y z

variable [DecidableEq Q]

theorem certificate (M : Machine Q J) (d : J → ℕ) :
    (∃ b c first last, valid M d b c first last) ↔ Halts M d := by
  rw [halts_iff_exists]
  constructor
  · rintro ⟨b,c,f,l,hb,hc,le,tok,init,finish,steps⟩
    have pos : 0 < b := by obtain ⟨k,rfl⟩ := hb; positivity
    suffices go : ∀ m y t, l-y ≤ m → f ≤ y → y ≤ l → token b c y b →
        row b c y (run M d t) → ∃ T, (run M d T).state = M.halt from
      go l f 0 (by omega) le_rfl le tok init
    intro m
    induction m with
    | zero =>
      intro y t diff _ yl _ here
      obtain rfl : y=l := by omega
      exact ⟨t,state_unique pos hc here.1 finish⟩
    | succ m ih =>
      intro y t diff fy yl markerY here
      rcases yl.eq_or_lt with rfl|lt
      · exact ⟨t,state_unique pos hc here.1 finish⟩
      obtain ⟨z,zl,jump,markerZ,move⟩ := steps y fy lt markerY
      have yz := advance_pos jump (by unfold width; omega)
      apply ih z (t+1) (by omega) (by omega) zl markerZ
      rw [run_succ]
      exact (transition_iff M pos hc here).mp move
  · rintro ⟨T,halt⟩
    obtain ⟨b,c,y,hb,hc,rows,jumps,all⟩ := write (run M d) T
    have pos : 0 < b := by obtain ⟨k,rfl⟩ := hb; positivity
    have bound : y 0 ≤ y T := by
      cases T with
      | zero => exact le_rfl
      | succ t =>
        exact (advance_pos (jumps 0 (by omega)).1 (by unfold width; omega)).le.trans
          (jumps 0 (by omega)).2
    refine ⟨b,c,y 0,y T,hb,hc,bound,(rows 0 (by omega)).1,(rows 0 (by omega)).2,
      halt ▸ (rows T le_rfl).2.1,?_⟩
    intro z lo hi marked
    obtain ⟨t,lt,rfl⟩ := all z lo hi marked
    refine ⟨y (t+1),(jumps t lt).2,(jumps t lt).1,(rows (t+1) lt).1,?_⟩
    apply (transition_iff M pos hc (rows t lt.le).2).mpr
    rw [← run_succ]
    exact (rows (t+1) lt).2

end Extensions.History
