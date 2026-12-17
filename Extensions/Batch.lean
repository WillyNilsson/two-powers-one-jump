import FixedQuery.JumpHalting

/-! A truth table uses a computable bound, a computable family of ordinary
halting questions and an ordinary total postprocessor on arbitrary replies. -/
namespace Extensions.Batch

open FixedQuery Jump Runs Computable Encodable
open scoped Classical

variable {X Y : Type} [Primcodable X] [Primcodable Y]

def tab (n : ℕ) (f : ℕ → Y) : List Y := (List.range n).map f

theorem tab_comp {n : X → ℕ} {f : X → ℕ → Y} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => tab (n x) (f x)) := by
  let step (x : X) (p : ℕ × List Y) := p.2 ++ [f x p.1]
  have hs : Computable₂ step :=
    list_concat.comp (snd.comp snd) (hf.comp fst (fst.comp snd))
  apply (Computable.nat_rec hn (const []) hs).of_eq
  intro x
  unfold tab
  induction n x with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,← ih]
    rfl

omit [Primcodable Y] in
theorem tab_get (f : ℕ → Y) {k n : ℕ} (h : k < n) :
    (tab n f)[k]? = some (f k) := by
  simp [tab,h]

noncomputable def replies (ask : ℕ × ℕ → ℕ) (x n : ℕ) : List Bool :=
  tab n (fun i => decide (halts (ask (x,i))))

/-- One halting question for each existential row, uniformly in both indices. -/
theorem questions {test : ℕ × ℕ → ℕ → Bool} (ht : Computable₂ test) :
    ∃ ask : ℕ × ℕ → ℕ, Computable ask ∧
      ∀ p, halts (ask p) ↔ ∃ k, test p k = true := by
  obtain ⟨g,hg,h⟩ := specialize_domain (f := fun x i => witness test (x,i))
    (witness_partrec ht)
  refine ⟨fun p => Nat.pair (encode (g p.1)) p.2,
    Primrec₂.natPair.to_comp.comp (Computable.encode.comp (hg.comp fst)) snd,?_⟩
  rintro ⟨x,i⟩
  simpa [halts,machine] using (h x i).trans (witness_dom test (x,i))

variable {O : Set (ℕ →. ℕ)}

private theorem liftC {f : ℕ → ℕ} (h : Computable f) :
    Nat.RecursiveIn O (fun x => Part.some (f x)) := RecursiveIn.iff_nat.mp h.computableIn

private theorem combine {f g : ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun x => Part.some (f x)))
    (hg : Nat.RecursiveIn O (fun x => Part.some (g x))) (hh : Computable₂ h) :
    Nat.RecursiveIn O (fun x => Part.some (h (f x) (g x))) := by
  have hc : Computable (fun x : ℕ => h x.unpair.1 x.unpair.2) :=
    hh.comp (fst.comp unpair) (snd.comp unpair)
  exact ((liftC hc).comp (hf.pair hg)).of_eq fun x => by simp [Seq.seq]

/-- A batch is an actual relative computation in the existing numbering.
The induction accumulates the encoded answer list in the original order. -/
theorem collect {ask : ℕ × ℕ → ℕ} (ha : Computable ask)
    {size : ℕ → ℕ} (hs : Computable size) (ho : Nat.RecursiveIn O haltOracle) :
    Nat.RecursiveIn O (fun x => Part.some (encode (replies ask x (size x)))) := by
  let append (u v : ℕ) := encode (((decode (α := List Bool) u).getD []) ++ [decide (v = 0)])
  have ac : Computable₂ append := by
    apply Computable₂.mk
    exact Computable.encode.comp (list_concat.comp
      ((Computable.decode.comp fst).option_getD (const []))
      (Primrec.eq.decide.to_comp.comp snd (const 0)))
  let arg (p : ℕ) := (p.unpair.1,p.unpair.2.unpair.1)
  have hc : Computable (fun p => ask (arg p)) :=
    ha.comp ((fst.comp unpair).pair (fst.comp (unpair.comp (snd.comp unpair))))
  have bit : Nat.RecursiveIn O (fun p => Part.some (if halts (ask (arg p)) then 0 else 1)) :=
    (ho.comp (liftC hc)).of_eq fun p => by simp [haltOracle]
  have prior : Computable (fun p : ℕ => p.unpair.2.unpair.2) :=
    snd.comp (unpair.comp (snd.comp unpair))
  have step := combine (liftC prior) bit ac
  have init : Nat.RecursiveIn O (fun _ => Part.some (encode ([] : List Bool))) := liftC (const _)
  have key := liftC (O := O) (Primrec₂.natPair.to_comp.comp Computable.id hs)
  apply ((init.prec step).comp key).of_eq
  intro x
  simp only [Bind.bind,Part.bind_some,Nat.unpair_pair,id_eq,arg]
  induction size x with
  | zero => rfl
  | succ i ih =>
    simp only [ih,Part.bind_some,append,encodek,
      Option.getD_some,replies,tab,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    by_cases h : halts (ask (x,i)) <;> simp [h]

theorem evaluate {ask : ℕ × ℕ → ℕ} (ha : Computable ask)
    {size : ℕ → ℕ} (hs : Computable size) (ho : Nat.RecursiveIn O haltOracle)
    {post : ℕ × List Bool → ℕ} (hp : Computable post) :
    Nat.RecursiveIn O (fun x => Part.some (post (x,replies ask x (size x)))) := by
  have hc : Computable₂ (fun x y : ℕ => post (x,(decode (α := List Bool) y).getD [])) :=
    hp.comp (fst.pair ((Computable.decode.comp snd).option_getD (const [])))
  apply (combine (liftC Computable.id) (collect ha hs ho) hc).of_eq
  intro x
  simp

end Extensions.Batch
