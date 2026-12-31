/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Computability.PolyExpr
public import Mathlib.Computability.Primrec.List

/-!
# Structural recursion on polynomial expressions is primitive recursive

`Mrdp.PolyExpr.fold fv fc fa fm` is the function defined on polynomial expressions by structural
recursion with the cases `fv` (variables), `fc` (constants), `fa` (sums) and `fm` (products),
applied to the values on the two summands or factors. `Mrdp.PolyExpr.primrec_fold`: if the cases
depend primitive recursively on a parameter, so does the fold. This is the analogue for
`PolyExpr` of `Nat.Partrec.Code.primrec_recOn` in Mathlib; it makes syntactic transformations of
polynomial expressions primitive recursive: here substitution (`Mrdp.PolyExpr.primrec_subst`) and
a bound on the variable indices (`Mrdp.PolyExpr.varBound`, `Mrdp.PolyExpr.primrec_varBound`).

The proof follows Mathlib's `Nat.Partrec.Code.primrec_recOn'`: the fold on the expression coded by
`n` is computed by strong recursion on `n` (`Primrec.nat_strong_rec`), from the list of its values
at the codes `0, …, n - 1` (`PolyExpr.foldStep`), since the codes of the two arguments of a sum or
a product are smaller than its own code.
-/

@[expose] public section

namespace Mrdp

namespace PolyExpr

/-- Structural recursion on polynomial expressions: the cases receive the values of the fold on
the two summands or factors. -/
def fold {σ : Type*} (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ) : PolyExpr → σ
  | var i => fv i
  | const c => fc c
  | add p q => fa (p.fold fv fc fa fm) (q.fold fv fc fa fm)
  | mul p q => fm (p.fold fv fc fa fm) (q.fold fv fc fa fm)

section fold

variable {σ : Type*} (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ)

/-- `fold` on a variable. -/
@[simp] theorem fold_var (i : ℕ) : (var i).fold fv fc fa fm = fv i := rfl

/-- `fold` on a constant. -/
@[simp] theorem fold_const (c : ℤ) : (const c).fold fv fc fa fm = fc c := rfl

/-- `fold` on a sum. -/
@[simp] theorem fold_add (p q : PolyExpr) :
    (add p q).fold fv fc fa fm = fa (p.fold fv fc fa fm) (q.fold fv fc fa fm) := rfl

/-- `fold` on a product. -/
@[simp] theorem fold_mul (p q : PolyExpr) :
    (mul p q).fold fv fc fa fm = fm (p.fold fv fc fa fm) (q.fold fv fc fa fm) := rfl

end fold

/-! ### One step of the strong recursion -/

section step

variable {σ : Type*}

/-- The two entries of a list at the positions `m.unpair.1` and `m.unpair.2`, if both exist. -/
def lookupPair (l : List σ) (m : ℕ) : Option (σ × σ) :=
  l[m.unpair.1]?.bind fun s₁ => l[m.unpair.2]?.map fun s₂ => (s₁, s₂)

/-- `lookupPair` reads the two entries indexed by `Nat.unpair m` from a table of values. -/
theorem lookupPair_range_map (f : ℕ → σ) {n m : ℕ} (h₁ : m.unpair.1 < n)
    (h₂ : m.unpair.2 < n) :
    lookupPair ((List.range n).map f) m = some (f m.unpair.1, f m.unpair.2) := by
  unfold lookupPair
  rw [List.getElem?_map, List.getElem?_range h₁, List.getElem?_map, List.getElem?_range h₂]
  rfl

/-- One step of the strong recursion that computes `fold` on codes: from the list `l` of the
values of the fold at the codes `0, …, n - 1`, where `n = l.length`, the value at the code `n`. -/
def foldStep (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ) (l : List σ) : Option σ :=
  if l.length % 4 = 0 then some (fv (l.length / 4))
  else if l.length % 4 = 1 then some (fc (Denumerable.ofNat ℤ (l.length / 4)))
  else (lookupPair l (l.length / 4)).map fun s =>
    if l.length % 4 = 2 then fa s.1 s.2 else fm s.1 s.2

/-- One step of the course-of-values computation of `fold`: from the values at all codes below `n`,
`foldStep` computes the value at `n`. -/
theorem foldStep_range_map (fv : ℕ → σ) (fc : ℤ → σ) (fa fm : σ → σ → σ) (n : ℕ) :
    foldStep fv fc fa fm ((List.range n).map fun k => (ofNatExpr k).fold fv fc fa fm) =
      some ((ofNatExpr n).fold fv fc fa fm) := by
  have hlen : ((List.range n).map fun k => (ofNatExpr k).fold fv fc fa fm).length = n := by
    simp
  unfold foldStep
  rw [hlen]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [ite_eq_left h, ofNatExpr_of_mod_four_eq_zero h, fold_var]
  · rw [ite_eq_right (by omega), ite_eq_left h, ofNatExpr_of_mod_four_eq_one h, fold_const]
    rfl
  · obtain ⟨h₁, h₂⟩ := unpair_div_four_lt (n := n) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), lookupPair_range_map _ h₁ h₂,
      Option.map_some, ite_eq_left h, ofNatExpr_of_mod_four_eq_two h, fold_add]
  · obtain ⟨h₁, h₂⟩ := unpair_div_four_lt (n := n) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), lookupPair_range_map _ h₁ h₂,
      Option.map_some, ite_eq_right (by omega), ofNatExpr_of_mod_four_eq_three h, fold_mul]

/-- `lookupPair` is primitive recursive. -/
theorem primrec₂_lookupPair [Primcodable σ] :
    Primrec₂ (lookupPair : List σ → ℕ → Option (σ × σ)) := by
  have h1 : Primrec fun p : List σ × ℕ => p.1[p.2.unpair.1]? :=
    Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have h2 : Primrec₂ fun (p : List σ × ℕ) (s₁ : σ) =>
      p.1[p.2.unpair.2]?.map fun s₂ => (s₁, s₂) :=
    Primrec.option_map
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  exact (Primrec.option_bind h1 h2).to₂

/-- `foldStep` is primitive recursive in its parameters. -/
theorem primrec_foldStep {α : Type*} [Primcodable α] [Primcodable σ] {fv : α → ℕ → σ}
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
      some (fc p.1 (Denumerable.ofNat ℤ (p.2.length / 4))) :=
    Primrec.option_some.comp (hc.comp Primrec.fst ((Primrec.ofNat ℤ).comp hd4))
  have hcase : Primrec₂ fun (p : α × List σ) (s : σ × σ) =>
      if p.2.length % 4 = 2 then fa p.1 s.1 s.2 else fm p.1 s.1 s.2 :=
    Primrec.ite ((hpred 2).comp Primrec.fst) (ha.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (hm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hpair : Primrec fun p : α × List σ => (lookupPair p.2 (p.2.length / 4)).map fun s =>
      if p.2.length % 4 = 2 then fa p.1 s.1 s.2 else fm p.1 s.1 s.2 :=
    Primrec.option_map (primrec₂_lookupPair.comp Primrec.snd hd4) hcase
  exact Primrec.ite (hpred 0) hvar (Primrec.ite (hpred 1) hconst hpair)

end step

/-- **Structural recursion on polynomial expressions is primitive recursive**: a fold whose cases
depend primitive recursively on a parameter `a` depends primitive recursively on `a` and on the
expression. -/
theorem primrec_fold {α σ : Type*} [Primcodable α] [Primcodable σ] {fv : α → ℕ → σ}
    {fc : α → ℤ → σ} {fa fm : α → σ → σ → σ} (hv : Primrec₂ fv) (hc : Primrec₂ fc)
    (ha : Primrec₂ fun a (s : σ × σ) => fa a s.1 s.2)
    (hm : Primrec₂ fun a (s : σ × σ) => fm a s.1 s.2) :
    Primrec₂ fun a (p : PolyExpr) => p.fold (fv a) (fc a) (fa a) (fm a) := by
  have h : Primrec₂ fun a n => (ofNatExpr n).fold (fv a) (fc a) (fa a) (fm a) :=
    Primrec.nat_strong_rec _ (primrec_foldStep hv hc ha hm) fun a n =>
      foldStep_range_map (fv a) (fc a) (fa a) (fm a) n
  exact (h.comp₂ Primrec₂.left (Primrec.encode.comp₂ Primrec₂.right)).of_eq fun a p => by
    rw [encode_eq_encodeExpr, ofNatExpr_encodeExpr]

/-- Substitution is a fold. -/
theorem subst_eq_fold {σ : ℕ → PolyExpr} (p : PolyExpr) :
    subst σ p = p.fold σ const add mul := by
  induction p with
  | var i => rfl
  | const c => rfl
  | add p q hp hq => simp [subst, hp, hq]
  | mul p q hp hq => simp [subst, hp, hq]

/-- Substitution of a primitive recursive family of expressions is primitive recursive. -/
theorem primrec_subst {σ : ℕ → PolyExpr} (hσ : Primrec σ) : Primrec (subst σ) := by
  have hv : Primrec₂ fun (_ : Unit) (i : ℕ) => σ i := Primrec₂.mk (hσ.comp Primrec.snd)
  have hc : Primrec₂ fun (_ : Unit) (c : ℤ) => const c :=
    Primrec₂.mk (primrec_const.comp Primrec.snd)
  have ha : Primrec₂ fun (_ : Unit) (s : PolyExpr × PolyExpr) => add s.1 s.2 :=
    Primrec₂.mk
      (primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have hm : Primrec₂ fun (_ : Unit) (s : PolyExpr × PolyExpr) => mul s.1 s.2 :=
    Primrec₂.mk
      (primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have h := primrec_fold (α := Unit) (σ := PolyExpr) (fv := fun _ i => σ i)
    (fc := fun _ c => const c) (fa := fun _ a b => add a b) (fm := fun _ a b => mul a b)
    hv hc ha hm
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun p => (subst_eq_fold p).symm

/-- A bound on the variable indices: every variable of `p` is below `p.varBound`. -/
def varBound : PolyExpr → ℕ :=
  fold (· + 1) (fun _ => 0) max max

/-- Every variable of `p` is below `p.varBound`. -/
theorem vars_subset_range_varBound (p : PolyExpr) : p.vars ⊆ Finset.range p.varBound := by
  induction p with
  | var i => simp [vars, varBound]
  | const c => simp [vars]
  | add p q hp hq =>
    simp only [vars, varBound, fold_add] at hp hq ⊢
    exact Finset.union_subset (hp.trans (Finset.range_subset_range.2 (le_max_left _ _)))
      (hq.trans (Finset.range_subset_range.2 (le_max_right _ _)))
  | mul p q hp hq =>
    simp only [vars, varBound, fold_mul] at hp hq ⊢
    exact Finset.union_subset (hp.trans (Finset.range_subset_range.2 (le_max_left _ _)))
      (hq.trans (Finset.range_subset_range.2 (le_max_right _ _)))

/-- `varBound` is primitive recursive. -/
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
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun p => rfl

end PolyExpr

end Mrdp
