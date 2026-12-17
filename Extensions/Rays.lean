import Extensions.Terms
import Mathlib.Data.Nat.Prime.Defs

/-! Recover the prime bases from a finite union of unlabelled affine
geometric progressions. A repeated branch in a long packet determines
both the base and the additive offset. Use the largest prime-free part
of a coefficient to exclude false multipliers. -/
namespace Extensions.Rays
open FixedQuery Substitution Pooling Formula Terms Clock

structure Ray where
  p : ℕ
  a : ℕ
  c : ℕ
  r : ℕ
  prime : p.Prime
  pos : 0 < a
  stride : 0 < r

variable {I : Type} [Fintype I]

def Ray.term (u : Ray) (n : ℕ) := u.a*u.p^(u.r*n)+u.c

def seen (f : I → Ray) (x : ℕ) := ∃ i n, x = (f i).term n

def sig (f : I → Ray) := single (seen f)

private theorem strip (p x : ℕ) (hp : p.Prime) (hx : 0 < x) :
    ∃ d k, x = d*p^k ∧ p.Coprime d := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : p ∣ x
    · obtain ⟨y,rfl⟩ := h
      have hy := Nat.pos_of_mul_pos_left hx
      obtain ⟨d,k,e,g⟩ := ih y (by nlinarith [hp.one_lt]) hy
      exact ⟨d,k+1,by rw [e,pow_succ]; ring,g⟩
    · exact ⟨x,0,by simp,hp.coprime_iff_not_dvd.mpr h⟩

private theorem biggest (f : I → Ray) (i : I) :
    ∃ j d, (f j).p = (f i).p ∧ d ∣ (f j).a ∧ (f j).p.Coprime d ∧
      ∀ k, (f k).p = (f j).p → ∀ e, e ∣ (f k).a → (f j).p.Coprime e → e ≤ d := by
  let S := {n : ℕ | ∃ j, (f j).p = (f i).p ∧ n ∣ (f j).a ∧ (f j).p.Coprime n}
  obtain ⟨N,hN⟩ := (Set.finite_range (fun j => (f j).a)).bddAbove
  have fin : S.Finite := by
    refine (Set.finite_Iic N).subset ?_
    rintro n ⟨j,_,e,_⟩
    exact (Nat.le_of_dvd (f j).pos e).trans (hN (Set.mem_range_self j))
  obtain ⟨d,⟨j,q,a,c⟩,max⟩ := fin.exists_maximal ⟨1,i,rfl,one_dvd _,Nat.coprime_one_right _⟩
  refine ⟨j,d,q,a,c,fun k h e he hc => ?_⟩
  exact (le_total e d).elim id (max (show e ∈ S from ⟨k,h.trans q,he,h ▸ hc⟩))

private theorem recover {u v : Ray} {x d k n : ℕ} (hx : 0 < x)
    (dvd : d ∣ u.a) (cop : u.p.Coprime d)
    (max : ∀ e, e ∣ v.a → u.p.Coprime e → e ≤ d) (same : v.p = u.p)
    (e : x*(u.a*u.p^k) = v.a*v.p^n) : power u.p x := by
  obtain ⟨b,t,eq,hb⟩ := strip _ _ u.prime hx
  have dg : d*b ∣ v.a := by
    apply ((cop.mul_right hb).symm.pow_right n).dvd_of_dvd_mul_right
    rw [← same,← e,eq]
    obtain ⟨w,hw⟩ := dvd
    exact ⟨u.p^t*w*u.p^k,by rw [hw]; ring⟩
  have g := max _ dg (cop.mul_right hb)
  have pd := Nat.pos_of_dvd_of_pos dvd u.pos
  have := Nat.le_of_mul_le_mul_left (show d*b ≤ d*1 by simpa) pd
  have l : 0 < b := Nat.pos_of_mul_pos_right (eq ▸ hx : 0 < b*u.p^t)
  exact ⟨t,by rw [eq,show b = 1 by omega,one_mul]⟩

private theorem equal_ratio {D q r c e : ℕ} (big : q*c+e < D) (big' : q*e+c < D)
    (h : r*D+c+q*e = q*D+q*c+e) : r = q := by
  rcases lt_trichotomy r q with l|l|l
  · have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this
    omega
  · exact l
  · have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this
    omega

private theorem repeat_hit {u v : Ray} {x k t n m : ℕ} (hx : 0 < x) (ht : 0 < t)
    (first : x*(u.a*u.p^k)+u.c = v.term n)
    (last : x*(u.a*u.p^(k+t))+u.c = v.term m)
    (bound : (u.p^t+2)*(u.c+v.c+1) < u.p^k) :
    v.p = u.p ∧ x*(u.a*u.p^k) = v.a*v.p^(v.r*n) := by
  let D := v.a*v.p^(v.r*n)
  let A := x*(u.a*u.p^k)
  let q := u.p^t
  have large : 1 < q := Nat.pow_lt_pow_right u.prime.one_lt ht
  have lo : u.p^k ≤ A := (Nat.le_mul_of_pos_left _ u.pos).trans (Nat.le_mul_of_pos_left _ hx)
  change A+u.c = D+v.c at first
  rw [pow_add,← Nat.mul_assoc u.a,← Nat.mul_assoc x (u.a*u.p^k)] at last
  change A*q+u.c = v.a*v.p^(v.r*m)+v.c at last
  have lt : n < m := by
    by_contra! h
    have le : v.a*v.p^(v.r*m) ≤ D := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right v.prime.pos (Nat.mul_le_mul_left _ h))
    have ap : 0 < A := lt_of_lt_of_le (Nat.pow_pos u.prime.pos) lo
    nlinarith
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_lt lt
  have eq : v.r*m = v.r*n+(v.r*(l+1)) := by rw [e]; ring
  let r := v.p^(v.r*(l+1))
  have g : v.a*v.p^(v.r*m) = r*D := by rw [eq,pow_add]; unfold r D; ring
  rw [g] at last
  have ratio : r = q := by
    change (q+2)*(u.c+v.c+1) < _ at bound
    apply equal_ratio (D := D) (c := v.c) (e := u.c)
    · linarith only [lo,first,bound,Nat.zero_le q,Nat.zero_le u.c,Nat.zero_le v.c,Nat.zero_le (q*u.c),Nat.zero_le (q*v.c)]
    · linarith only [lo,first,bound,Nat.zero_le q,Nat.zero_le u.c,Nat.zero_le v.c,Nat.zero_le (q*u.c),Nat.zero_le (q*v.c)]
    · linarith only [last,congrArg (q * ·) first]
  have same : v.p = u.p := by
    by_contra h
    have co : v.p.Coprime u.p := v.prime.coprime_iff_not_dvd.mpr fun d =>
      h ((Nat.dvd_prime u.prime).mp d |>.resolve_left v.prime.ne_one)
    have dvd : v.p ∣ q := ratio ▸ (dvd_pow_self _ (Nat.mul_pos v.stride (Nat.succ_pos l)).ne')
    exact v.prime.ne_one ((co.pow_right t).eq_one_of_dvd dvd)
  rw [ratio] at last
  refine ⟨same,?_⟩
  change A = D
  rcases lt_trichotomy A D with h|h|h
  · nlinarith only [first,last,h,large]
  · exact h
  · nlinarith only [first,last,h,large]

def test (f : I → Ray) (u : Ray) (M x : ℕ) :=
  0 < x ∧ ∃ e : Fin u.r, ∀ k : Fin (Fintype.card I + 1),
    seen f (x * (u.a * u.p^(e.val + u.r*(M+k.val))) + u.c)

private theorem full_test (f : I → Ray) (j : I) (M : ℕ) (x : ℕ)
    (h : power (f j).p x) : test f (f j) M x := by
  let u := f j
  obtain ⟨n,rfl⟩ := h
  let e := (u.r - n%u.r)%u.r
  obtain ⟨a,ha⟩ : ∃ a, n+e = u.r*a := by
    have d := Nat.mod_add_div n u.r
    by_cases q : n % u.r = 0
    · exact ⟨n/u.r,by simp [e,q]; omega⟩
    · refine ⟨n/u.r+1,?_⟩
      have l := Nat.mod_lt n u.stride
      unfold e
      rw [Nat.mod_eq_of_lt (by omega : u.r-n%u.r < u.r),Nat.mul_succ]
      omega
  refine ⟨Nat.pow_pos u.prime.pos,⟨e,Nat.mod_lt _ u.stride⟩,fun k =>
    ⟨j,a+(M+k.val),?_⟩⟩
  change u.p^n*(u.a*u.p^(e+u.r*(M+k.val)))+u.c = u.a*u.p^(u.r*(a+(M+k.val)))+u.c
  rw [Nat.mul_add u.r a,← ha,add_assoc n e,pow_add u.p n]
  ring

theorem read (f : I → Ray) (i : I) : ∃ j M, ∀ x, test f (f j) M x ↔ power (f i).p x := by
  obtain ⟨j,d,same,dvd,co,max⟩ := biggest f i
  let u := f j
  obtain ⟨b,hb⟩ := (Set.finite_range (fun j => (f j).c)).bddAbove
  let N := Fintype.card I
  let M := (u.p^(u.r*N)+2)*(u.c+b+1)
  refine ⟨j,M,fun x => ?_⟩
  rw [← same]
  refine ⟨?_,full_test f j M x⟩
  rintro ⟨hx,e,h⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice h
  obtain ⟨k,l,neq,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  obtain ⟨k,l,hkl,eq⟩ : ∃ k l, k < l ∧ g k = g l := by
    rcases lt_or_gt_of_ne neq with a|a
    · exact ⟨k,l,a,hit⟩
    · exact ⟨l,k,a,hit.symm⟩
  obtain ⟨n,first⟩ := hg k
  obtain ⟨m,last⟩ := hg l
  let t := u.r*(l.val-k.val)
  let r := e.val+u.r*(M+k.val)
  have kl : k.val < l.val := hkl
  have tpos : 0 < t := Nat.mul_pos u.stride (by omega)
  have iden : e.val+u.r*(M+l.val) = r+t := by
    unfold r t
    rw [add_assoc,← Nat.mul_add,add_assoc,Nat.add_sub_of_le kl.le]
  have first' : x*(u.a*u.p^r)+u.c = (f (g k)).term n := first
  change x*(u.a*u.p^(e.val+u.r*(M+l.val)))+u.c = (f (g l)).term m at last
  rw [iden,← eq] at last
  have big : (u.p^t+2)*(u.c+(f (g k)).c+1) < u.p^r := by
    have lo : M ≤ r := (Nat.le_add_right M k.val).trans
      ((Nat.le_mul_of_pos_left _ u.stride).trans (Nat.le_add_left _ _))
    apply lt_of_le_of_lt _ (lo.trans_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left u.prime.two_le r)))
    have c : (f (g k)).c ≤ b := hb (Set.mem_range_self _)
    have lN : l.val ≤ N := Nat.le_of_lt_succ l.isLt
    unfold M t
    gcongr; exact u.prime.pos; omega
  obtain ⟨q,a⟩ := repeat_hit hx tpos first' last big
  exact recover hx dvd co (max _ q) q a

theorem finite_or {J X : Type} [Fintype J] {S : Signature} {E : X → ℕ} {R : ℕ → X → J → Prop}
    (h : ∀ i, Form S E (fun z x => R z x i)) : Form S E (fun z x => ∃ i, R z x i) :=
  (Form.finite (R := fun z x i => ¬ R z x i) (fun i => (h i).not)).not.change (by simp)

theorem defines (f : I → Ray) (i : I) : Defines (sig f) (power (f i).p) := by
  obtain ⟨j,M,e⟩ := read f i
  apply close
  suffices q : Form (sig f) id (fun _ x => test f (f j) M (Tarski.lookup x 0)) from
    q.change (fun _ _ => e _)
  unfold test
  apply Form.and ((num _ _ 0).lt (arg _ atTop))
  apply finite_or
  intro t
  apply Form.finite
  intro k
  exact (((arg (sig f) atTop).scale _).add (num _ _ (f j).c)).member 3 (Or.inl rfl)

theorem expose (f : I → Ray) (h : ∃ i, (f i).p = 2) (g : ∃ i, (f i).p = 3) :
    Translates two (sig f) := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,d⟩ := g
  exact pair_tr (e ▸ defines f i) (d ▸ defines f j)

private theorem multiple (u : Ray) (t : ℕ) :
    ∃ z, u.p^(u.r*t) = z*(u.p^u.r-1)+1 := by
  let d := u.p^u.r-1
  have pos := Nat.pow_pos u.prime.pos (n := u.r)
  have e : u.p^u.r = d+1 := by unfold d; omega
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z*d+z+1,?_⟩
    rw [Nat.mul_succ,pow_add,h]
    change (z*d+1)*u.p^u.r = (z*d+z+1)*d+1
    rw [e]; ring

theorem stride (u : Ray) (y : ℕ) :
    (power u.p y ∧ ∃ z, y = z*(u.p^u.r-1)+1) ↔ ∃ n, y = u.p^(u.r*n) := by
  constructor
  · rintro ⟨⟨k,rfl⟩,z,hz⟩
    let d := u.p^u.r-1
    let e := k%u.r
    let n := k/u.r
    obtain ⟨w,hw⟩ := multiple u n
    have eq : u.p^k = u.p^e*(w*d+1) := by
      change _ = _ * (w*(u.p^u.r-1)+1)
      rw [← hw,← pow_add,Nat.mod_add_div]
    have low : u.p^e < u.p^u.r := Nat.pow_lt_pow_right u.prime.one_lt (Nat.mod_lt _ u.stride)
    have pos := Nat.pow_pos u.prime.pos (n := e)
    have dv : d ∣ u.p^e-1 := by
      have g : z*d = (u.p^e*w)*d + (u.p^e-1) := by
        change u.p^k = z*d+1 at hz
        rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at eq
        omega
      exact (Nat.dvd_add_right (dvd_mul_left d (u.p^e*w))).mp (g ▸ dvd_mul_left d z)
    have one : u.p^e = 1 := by
      by_contra bad
      have := Nat.le_of_dvd (by omega : 0 < u.p^e-1) dv
      unfold d at this; omega
    exact ⟨n,by rw [eq,one,one_mul]; exact hw.symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨⟨_,rfl⟩,multiple u n⟩

private theorem branch (u : Ray) (a : u.p = 2 ∨ u.p = 3) :
    Form two id (fun _ x => ∃ n, Tarski.lookup x 0 = u.term n) := by
  have test : Form two (push id) (fun _ y => power u.p y.2) := by
    rcases a with h|h
    · rw [h]; exact top.bin
    · rw [h]; exact top.ternary
  have q : Form two id (fun _ x => ∃ y, (power u.p y ∧ ∃ z, y = z*(u.p^u.r-1)+1) ∧
      Tarski.lookup x 0 = y*u.a+u.c) := by
    apply Form.ex
    apply Form.and _ (((arg two top).scale u.a).add (num _ _ u.c) |>.eqVar atTop.up)
    apply test.and
    apply Form.ex
    exact (((arg two top).scale (u.p^u.r-1)).add (num _ _ 1)).eqVar top.up
  apply q.change
  intro _ x
  simp only [stride,Ray.term]
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,by rw [h,Nat.mul_comm]⟩
  · rintro ⟨n,h⟩
    exact ⟨_,⟨n,rfl⟩,by rw [h,Nat.mul_comm]⟩

theorem write (f : I → Ray) (bases : ∀ i, (f i).p = 2 ∨ (f i).p = 3) :
    Translates (sig f) two := by
  apply single_tr
  apply close
  exact finite_or (R := fun _ x i => ∃ n, Tarski.lookup x 0 = (f i).term n)
    (fun i => branch (f i) (bases i))

theorem same_degree (f : I → Ray) (bases : ∀ i, (f i).p = 2 ∨ (f i).p = 3)
    (h : ∃ i, (f i).p = 2) (g : ∃ i, (f i).p = 3) (O : Set (ℕ →. ℕ)) :
    (Nat.RecursiveIn O (truth (sig f)) ↔ Nat.RecursiveIn O (truth two)) ∧
    (Jump.Compiles O (holds (sig f)) ↔ Jump.Compiles O (holds two)) :=
  ⟨⟨(expose f h g).decide,(write f bases).decide⟩,
   ⟨(expose f h g).compiler,(write f bases).compiler⟩⟩

end Extensions.Rays
