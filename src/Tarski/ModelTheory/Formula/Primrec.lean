/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.Formula.Basic
public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.List

/-!
# Structural recursion on terms and formulas is primitive recursive

`Tarski.Term.fold` and `Tarski.Formula.fold` are the functions defined by structural recursion on
terms and formulas. If the cases depend primitive recursively on a parameter, so does the fold
(`Tarski.Term.primrec_fold`, `Tarski.Formula.primrec_fold`). The constructors, the derived
connectives, the order atom `le`, `varBound`, the quantifier prefixes `allN` and `exN` (uniformly
in the number of quantifiers) and the universal closure are primitive recursive.

The proof follows Mathlib's `Nat.Partrec.Code.primrec_recOn'`: the fold at the term or formula
coded by `n` is computed by strong recursion on `n` (`Primrec.nat_strong_rec`), from its values at
the codes `0, …, n - 1`, since the codes of the arguments of a constructor are smaller than its
own code (`Tarski.Term.decode`, `Tarski.Formula.decode`).
-/

@[expose] public section

namespace Tarski

/-! ### Reading the values at smaller codes -/

/-- The codes `(n / k).unpair.1` and `(n / k).unpair.2` of the arguments of a constructor are
smaller than `n`. -/
private theorem unpair_div_lt {n k : ℕ} (hn : 0 < n) (hk : 1 < k) :
    (n / k).unpair.1 < n ∧ (n / k).unpair.2 < n := by
  have h : n / k < n := Nat.div_lt_self hn hk
  exact ⟨(Nat.unpair_left_le _).trans_lt h, (Nat.unpair_right_le _).trans_lt h⟩

/-- The entry of a table of values at a position. -/
private theorem getElem?_map_range {σ : Type*} (f : ℕ → σ) {n m : ℕ} (h : m < n) :
    ((List.range n).map f)[m]? = some (f m) := by
  simp [h]

namespace Term

/-- Structural recursion on terms: the cases receive the values of the fold on the arguments. -/
def fold {σ : Type*} (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ) : Term → σ
  | var n => fv n
  | const c => fc c
  | add s t => fa (s.fold fv fc fa fm) (t.fold fv fc fa fm)
  | mul s t => fm (s.fold fv fc fa fm) (t.fold fv fc fa fm)

theorem primrec_var : Primrec var :=
  Primrec.encode_iff.1 <| (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).of_eq fun _ => rfl

theorem primrec_const : Primrec const :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode) (Primrec.const 1)).of_eq fun _ => rfl

theorem primrec₂_add : Primrec₂ add :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 2)).of_eq fun _ => rfl

theorem primrec₂_mul : Primrec₂ mul :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 3)).of_eq fun _ => rfl

/-! ### Structural recursion on codes -/

/-- One step of the strong recursion that computes `fold` on codes: from the list `l` of the
values of the fold at the codes `0, …, n - 1`, where `n = l.length`, the value at the code `n`. -/
private def foldStep {σ : Type*} (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ) (l : List σ) :
    Option σ :=
  if l.length % 4 = 0 then some (fv (l.length / 4))
  else if l.length % 4 = 1 then some (fc (Equiv.intEquivNat.symm (l.length / 4)))
  else (l.lookupPair (l.length / 4)).map fun s =>
    if l.length % 4 = 2 then fa s.1 s.2 else fm s.1 s.2

private theorem foldStep_range_map {σ : Type*} (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ)
    (n : ℕ) :
    foldStep fv fc fa fm ((List.range n).map fun k => (decode k).fold fv fc fa fm) =
      some ((decode n).fold fv fc fa fm) := by
  have hlen : ((List.range n).map fun k => (decode k).fold fv fc fa fm).length = n := by
    simp
  unfold foldStep
  rw [hlen]
  split_ifs with h0 h1 h2
  · rw [decode_of_mod_four_eq_zero h0]
    rfl
  · rw [decode_of_mod_four_eq_one h1]
    rfl
  · obtain ⟨h₁, h₂⟩ := unpair_div_lt (n := n) (k := 4) (by omega) (by decide)
    rw [List.lookupPair_map_range _ h₁ h₂, Option.map_some, decode_of_mod_four_eq_two h2]
    rfl
  · obtain ⟨h₁, h₂⟩ := unpair_div_lt (n := n) (k := 4) (by omega) (by decide)
    rw [List.lookupPair_map_range _ h₁ h₂, Option.map_some,
      decode_of_mod_four_eq_three (n := n) (by omega)]
    rfl

private theorem primrec_foldStep {α σ : Type*} [Primcodable α] [Primcodable σ] {fv : α → ℕ → σ}
    {fc : α → ℤ → σ} {fa fm : α → σ → σ → σ} (hv : Primrec₂ fv) (hc : Primrec₂ fc)
    (ha : Primrec₂ fun a (s : σ × σ) => fa a s.1 s.2)
    (hm : Primrec₂ fun a (s : σ × σ) => fm a s.1 s.2) :
    Primrec₂ fun a l => foldStep (fv a) (fc a) (fa a) (fm a) l := by
  have hlen : Primrec fun p : α × List σ => p.2.length := Primrec.list_length.comp Primrec.snd
  have hm4 : Primrec fun p : α × List σ => p.2.length % 4 :=
    Primrec.nat_mod.comp hlen (Primrec.const 4)
  have hd4 : Primrec fun p : α × List σ => p.2.length / 4 :=
    Primrec.nat_div.comp hlen (Primrec.const 4)
  have hpred (r : ℕ) : PrimrecPred fun p : α × List σ => p.2.length % 4 = r :=
    Primrec.eq.comp hm4 (Primrec.const r)
  have hvar : Primrec fun p : α × List σ => some (fv p.1 (p.2.length / 4)) :=
    Primrec.option_some.comp (hv.comp Primrec.fst hd4)
  have hconst : Primrec fun p : α × List σ =>
      some (fc p.1 (Equiv.intEquivNat.symm (p.2.length / 4))) :=
    Primrec.option_some.comp (hc.comp Primrec.fst ((Primrec.ofNat ℤ).comp hd4))
  have hcase : Primrec₂ fun (p : α × List σ) (s : σ × σ) =>
      if p.2.length % 4 = 2 then fa p.1 s.1 s.2 else fm p.1 s.1 s.2 :=
    Primrec.ite ((hpred 2).comp Primrec.fst) (ha.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (hm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hpair : Primrec fun p : α × List σ => (p.2.lookupPair (p.2.length / 4)).map fun s =>
      if p.2.length % 4 = 2 then fa p.1 s.1 s.2 else fm p.1 s.1 s.2 :=
    Primrec.option_map (Primrec.list_lookupPair.comp Primrec.snd hd4) hcase
  exact Primrec.ite (hpred 0) hvar (Primrec.ite (hpred 1) hconst hpair)

/-- **Structural recursion on terms is primitive recursive.** -/
theorem primrec_fold {α σ : Type*} [Primcodable α] [Primcodable σ] {fv : α → ℕ → σ}
    {fc : α → ℤ → σ} {fa fm : α → σ → σ → σ} (hv : Primrec₂ fv) (hc : Primrec₂ fc)
    (ha : Primrec₂ fun a (s : σ × σ) => fa a s.1 s.2)
    (hm : Primrec₂ fun a (s : σ × σ) => fm a s.1 s.2) :
    Primrec₂ fun a (t : Term) => t.fold (fv a) (fc a) (fa a) (fm a) := by
  have h : Primrec₂ fun a n => (decode n).fold (fv a) (fc a) (fa a) (fm a) :=
    Primrec.nat_strong_rec _ (primrec_foldStep hv hc ha hm) fun a n =>
      foldStep_range_map (fv a) (fc a) (fa a) (fm a) n
  refine (h.comp₂ Primrec₂.left (Primrec.encode.comp₂ Primrec₂.right)).of_eq fun a t => ?_
  change (decode t.encode).fold (fv a) (fc a) (fa a) (fm a) = t.fold (fv a) (fc a) (fa a) (fm a)
  rw [decode_encode]

theorem primrec_neg : Primrec neg :=
  (primrec₂_mul.comp (Primrec.const (const (-1))) Primrec.id).of_eq fun _ => rfl

theorem primrec₂_sub : Primrec₂ sub :=
  Primrec₂.mk (primrec₂_add.comp Primrec.fst (primrec_neg.comp Primrec.snd))

/-- The fold computing `varBound` agrees with `varBound`. -/
private theorem varBound_eq_fold (t : Term) :
    t.fold (fun i => i + 1) (fun _ => 0) max max = t.varBound := by
  induction t with
  | var n => rfl
  | const c => rfl
  | add s t hs ht => simp only [fold, varBound, hs, ht]
  | mul s t hs ht => simp only [fold, varBound, hs, ht]

theorem primrec_varBound : Primrec varBound := by
  have hv : Primrec₂ fun (_ : Unit) (i : ℕ) => i + 1 :=
    Primrec₂.mk (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
  have hc : Primrec₂ fun (_ : Unit) (_ : ℤ) => (0 : ℕ) := Primrec₂.const 0
  have hmx : Primrec₂ fun (_ : Unit) (s : ℕ × ℕ) => max s.1 s.2 :=
    Primrec₂.mk (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have h := primrec_fold (α := Unit) (σ := ℕ) (fv := fun _ i => i + 1)
    (fc := fun _ _ => 0) (fa := fun _ a b => max a b) (fm := fun _ a b => max a b)
    hv hc hmx hmx
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun t => varBound_eq_fold t

/-- The value of a term is a fold: the fold with the arithmetic of `ℤ` computes `Term.eval`. -/
private theorem eval_eq_fold (env : ℕ → ℤ) (t : Term) :
    t.fold (fun i => env i) (fun c => c) (fun a b => a + b) (fun a b => a * b) = t.eval env := by
  induction t with
  | var n => rfl
  | const c => rfl
  | add s t hs ht => simp only [fold, eval, hs, ht]
  | mul s t hs ht => simp only [fold, eval, hs, ht]

/-- Evaluation at an environment with integer values given by a primitive recursive function. -/
theorem primrec_eval {env : ℕ → ℤ} (h : Primrec env) : Primrec fun t : Term => t.eval env := by
  have hv : Primrec₂ fun (_ : Unit) (i : ℕ) => env i := Primrec₂.mk (h.comp Primrec.snd)
  have hc : Primrec₂ fun (_ : Unit) (c : ℤ) => c := Primrec₂.mk Primrec.snd
  have ha : Primrec₂ fun (_ : Unit) (s : ℤ × ℤ) => s.1 + s.2 :=
    Primrec₂.mk (Primrec.int_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hm : Primrec₂ fun (_ : Unit) (s : ℤ × ℤ) => s.1 * s.2 :=
    Primrec₂.mk (Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have h' := primrec_fold (α := Unit) (σ := ℤ) (fv := fun _ i => env i)
    (fc := fun _ c => c) (fa := fun _ a b => a + b) (fm := fun _ a b => a * b) hv hc ha hm
  exact Primrec.of_eq (h'.comp (Primrec.const ()) Primrec.id)
    fun t => eval_eq_fold env t

end Term

namespace Formula

/-- Structural recursion on formulas: the cases of atoms receive their term, the other cases the
values of the fold on the arguments. -/
def fold {σ : Type*} (fe fp : Term → σ) (fn : σ → σ) (fa : σ → σ → σ) (fx : σ → σ) :
    Formula → σ
  | eqZero t => fe t
  | pos t => fp t
  | not φ => fn (φ.fold fe fp fn fa fx)
  | and φ ψ => fa (φ.fold fe fp fn fa fx) (ψ.fold fe fp fn fa fx)
  | ex φ => fx (φ.fold fe fp fn fa fx)

theorem primrec_eqZero : Primrec eqZero :=
  Primrec.encode_iff.1 <| (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode).of_eq
    fun _ => rfl

theorem primrec_pos : Primrec pos :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode) (Primrec.const 1)).of_eq fun _ => rfl

theorem primrec_not : Primrec not :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode) (Primrec.const 2)).of_eq fun _ => rfl

theorem primrec₂_and : Primrec₂ and :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 3)).of_eq fun _ => rfl

theorem primrec_ex : Primrec ex :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode) (Primrec.const 4)).of_eq fun _ => rfl

/-- One step of the strong recursion that computes `fold` on codes: from the list `l` of the
values of the fold at the codes `0, …, n - 1`, where `n = l.length`, the value at the code `n`. -/
private def foldStep {σ : Type*} (fe fp : Term → σ) (fn : σ → σ) (fa : σ → σ → σ) (fx : σ → σ)
    (l : List σ) : Option σ :=
  if l.length % 5 = 0 then some (fe (Term.decode (l.length / 5)))
  else if l.length % 5 = 1 then some (fp (Term.decode (l.length / 5)))
  else if l.length % 5 = 2 then (l[l.length / 5]?).map fn
  else if l.length % 5 = 3 then (l.lookupPair (l.length / 5)).map fun s => fa s.1 s.2
  else (l[l.length / 5]?).map fx

private theorem foldStep_range_map {σ : Type*} (fe fp : Term → σ) (fn : σ → σ)
    (fa : σ → σ → σ) (fx : σ → σ) (n : ℕ) :
    foldStep fe fp fn fa fx ((List.range n).map fun k => (Formula.decode k).fold fe fp fn fa fx) =
      some ((Formula.decode n).fold fe fp fn fa fx) := by
  have hlen : ((List.range n).map fun k => (Formula.decode k).fold fe fp fn fa fx).length = n := by
    simp
  unfold foldStep
  rw [hlen]
  split_ifs with h0 h1 h2 h3
  · rw [decode_of_mod_five_eq_zero h0]
    rfl
  · rw [decode_of_mod_five_eq_one h1]
    rfl
  · rw [getElem?_map_range _ (Nat.div_lt_self (n := n) (by omega) (by decide)), Option.map_some,
      decode_of_mod_five_eq_two h2]
    rfl
  · obtain ⟨h₁, h₂⟩ := unpair_div_lt (n := n) (k := 5) (by omega) (by decide)
    rw [List.lookupPair_map_range _ h₁ h₂, Option.map_some, decode_of_mod_five_eq_three h3]
    rfl
  · rw [getElem?_map_range _ (Nat.div_lt_self (n := n) (by omega) (by decide)), Option.map_some,
      decode_of_mod_five_eq_four (n := n) (by omega)]
    rfl

private theorem primrec_foldStep {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fe fp : α → Term → σ} {fn : α → σ → σ} {fa : α → σ → σ → σ} {fx : α → σ → σ} (he : Primrec₂ fe)
    (hp : Primrec₂ fp) (hn : Primrec₂ fn) (ha : Primrec₂ fun a (s : σ × σ) => fa a s.1 s.2)
    (hx : Primrec₂ fx) :
    Primrec₂ fun a l => foldStep (fe a) (fp a) (fn a) (fa a) (fx a) l := by
  have hlen : Primrec fun p : α × List σ => p.2.length := Primrec.list_length.comp Primrec.snd
  have hm5 : Primrec fun p : α × List σ => p.2.length % 5 :=
    Primrec.nat_mod.comp hlen (Primrec.const 5)
  have hd5 : Primrec fun p : α × List σ => p.2.length / 5 :=
    Primrec.nat_div.comp hlen (Primrec.const 5)
  have hpred (r : ℕ) : PrimrecPred fun p : α × List σ => p.2.length % 5 = r :=
    Primrec.eq.comp hm5 (Primrec.const r)
  have hterm : Primrec fun p : α × List σ => Term.decode (p.2.length / 5) :=
    ((Primrec.ofNat Term).comp hd5).of_eq fun _ => rfl
  have hA : Primrec fun p : α × List σ => some (fe p.1 (Term.decode (p.2.length / 5))) :=
    Primrec.option_some.comp (he.comp Primrec.fst hterm)
  have hB : Primrec fun p : α × List σ => some (fp p.1 (Term.decode (p.2.length / 5))) :=
    Primrec.option_some.comp (hp.comp Primrec.fst hterm)
  have hC : Primrec fun p : α × List σ => (p.2[p.2.length / 5]?).map (fn p.1) :=
    Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hd5)
      (hn.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hD : Primrec fun p : α × List σ => (p.2.lookupPair (p.2.length / 5)).map fun s =>
      fa p.1 s.1 s.2 :=
    Primrec.option_map (Primrec.list_lookupPair.comp Primrec.snd hd5)
      (ha.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hE : Primrec fun p : α × List σ => (p.2[p.2.length / 5]?).map (fx p.1) :=
    Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hd5)
      (hx.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact Primrec.ite (hpred 0) hA
    (Primrec.ite (hpred 1) hB (Primrec.ite (hpred 2) hC (Primrec.ite (hpred 3) hD hE)))

/-- **Structural recursion on formulas is primitive recursive.** -/
theorem primrec_fold {α σ : Type*} [Primcodable α] [Primcodable σ] {fe fp : α → Term → σ}
    {fn : α → σ → σ} {fa : α → σ → σ → σ} {fx : α → σ → σ} (he : Primrec₂ fe)
    (hp : Primrec₂ fp) (hn : Primrec₂ fn) (ha : Primrec₂ fun a (s : σ × σ) => fa a s.1 s.2)
    (hx : Primrec₂ fx) :
    Primrec₂ fun a (φ : Formula) => φ.fold (fe a) (fp a) (fn a) (fa a) (fx a) := by
  have h : Primrec₂ fun a n => (Formula.decode n).fold (fe a) (fp a) (fn a) (fa a) (fx a) :=
    Primrec.nat_strong_rec _ (primrec_foldStep he hp hn ha hx) fun a n =>
      foldStep_range_map (fe a) (fp a) (fn a) (fa a) (fx a) n
  refine (h.comp₂ Primrec₂.left (Primrec.encode.comp₂ Primrec₂.right)).of_eq fun a φ => ?_
  change (decode φ.encode).fold (fe a) (fp a) (fn a) (fa a) (fx a) =
    φ.fold (fe a) (fp a) (fn a) (fa a) (fx a)
  rw [decode_encode]

theorem primrec₂_or : Primrec₂ or :=
  primrec_not.comp₂ (primrec₂_and.comp₂ (primrec_not.comp₂ Primrec₂.left)
    (primrec_not.comp₂ Primrec₂.right))

theorem primrec_all : Primrec all :=
  (primrec_not.comp (primrec_ex.comp primrec_not)).of_eq fun _ => rfl

theorem primrec_conj : Primrec conj := by
  have hh : Primrec₂ fun (_ : List Formula) (p : Formula × Formula) => and p.1 p.2 :=
    Primrec₂.mk (primrec₂_and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const top) hh).of_eq fun l => rfl

theorem primrec_disj : Primrec disj := by
  have hh : Primrec₂ fun (_ : List Formula) (p : Formula × Formula) => or p.1 p.2 :=
    Primrec₂.mk (primrec₂_or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const bot) hh).of_eq fun l => rfl

/-- The bound on the free variables is a fold: `ex` lowers the bound by one. -/
private theorem varBound_eq_fold (φ : Formula) :
    φ.varBound = φ.fold (fun t => t.varBound) (fun t => t.varBound) id max (fun n => n - 1) := by
  induction φ with
  | eqZero t => rfl
  | pos t => rfl
  | not φ ih => simp only [varBound, Formula.fold, ih, id]
  | and φ ψ ihφ ihψ => simp only [varBound, Formula.fold, ihφ, ihψ]
  | ex φ ih => simp only [varBound, Formula.fold, ih]

theorem primrec_varBound : Primrec varBound := by
  have he : Primrec₂ fun (_ : Unit) (t : Term) => t.varBound :=
    Primrec₂.mk (Term.primrec_varBound.comp Primrec.snd)
  have hn : Primrec₂ fun (_ : Unit) (n : ℕ) => n := Primrec₂.mk Primrec.snd
  have ha : Primrec₂ fun (_ : Unit) (s : ℕ × ℕ) => max s.1 s.2 :=
    Primrec₂.mk (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hx : Primrec₂ fun (_ : Unit) (n : ℕ) => n - 1 :=
    Primrec₂.mk (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
  have h := primrec_fold (α := Unit) (σ := ℕ) (fe := fun _ t => t.varBound)
    (fp := fun _ t => t.varBound) (fn := fun _ n => n) (fa := fun _ a b => max a b)
    (fx := fun _ n => n - 1) he he hn ha hx
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun φ => (varBound_eq_fold φ).symm

/-- `allN n φ` is the `n`-fold iterate of `all`. -/
private theorem allN_eq_iterate (n : ℕ) (φ : Formula) : allN n φ = all^[n] φ := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => rw [allN, ih, Function.iterate_succ_apply]

/-- `allN n φ` is primitive recursive in the number `n` of quantifiers and in `φ`. -/
theorem primrec₂_allN : Primrec₂ allN :=
  (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_all.comp Primrec.snd).to₂).of_eq
    fun p => (allN_eq_iterate p.1 p.2).symm

/-- `exN n φ` is primitive recursive in the number `n` of quantifiers and in `φ`. -/
theorem primrec₂_exN : Primrec₂ exN :=
  primrec_not.comp₂ (primrec₂_allN.comp₂ Primrec₂.left (primrec_not.comp₂ Primrec₂.right))

theorem primrec_closure : Primrec closure :=
  primrec₂_allN.comp primrec_varBound Primrec.id

theorem primrec₂_le : Primrec₂ le :=
  primrec_not.comp₂ (primrec_pos.comp₂ Term.primrec₂_sub)

end Formula

end Tarski
