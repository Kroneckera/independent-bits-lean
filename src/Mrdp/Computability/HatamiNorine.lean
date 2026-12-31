/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Computability.PolyExprRec
public import Mrdp.NumberTheory.Dioph.Hilbert10Uniform
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hatami–Norine, Lemma 5.1

Whether a polynomial with integer coefficients takes a negative value at some point with
coordinates in `{1 - 1/n : n ≥ 1} = {0, 1/2, 2/3, …}` is undecidable
(`Mrdp.PolyExpr.hatamiNorine_lemma51`, for instances `(k, p)` with `k ≥ 6` and `p` in the
variables `x 0, …, x (k - 1)`; `Mrdp.PolyExpr.not_computablePred_exists_neg` without `k`).

The proof many-one reduces Hilbert's tenth problem for natural solutions
(`Mrdp.PolyExpr.not_computablePred_exists_nat_root`) to it, by a primitive recursive map
`Mrdp.PolyExpr.toLemma51`. For `q` in the variables `y`, put `y = n - 1` with `n ≥ 1` and
`r (n) = q (n - 1) ^ 2 - 1`, which is negative exactly when `q (n - 1) = 0`, since `q (n - 1)` is
an integer. With `x = 1 - 1/n`, that is `n = 1 / (1 - x)`, the polynomial
`p (x) = (∏_{j < k} (1 - x j)) ^ d * r (1 / (1 - x))` has integer coefficients for `d` at least
the degree of `r` (`Mrdp.PolyExpr.clear`, built by structural recursion), and has the sign of
`r (n)`, since `∏ (1 - x j) = ∏ 1 / n j > 0`.

The source clears denominators in the same way, with `d = deg q`, but starts from the
undecidability of `q ≥ 0` on all positive integers; here this step is the passage from `q` to `r`,
since `r ≥ 0` everywhere exactly when `q` has no root in natural numbers.

Since being an instance is decidable (`Mrdp.PolyExpr.computablePred_lemma51Instance`), no
computable function answers the question correctly on all instances
(`Mrdp.PolyExpr.hatamiNorine_lemma51_on_instances`); the instances with a negative answer are not
even computably enumerable (`Mrdp.PolyExpr.not_rePred_lemma51_no`).

H. Hatami, S. Norine, *Undecidability of linear inequalities in graph homomorphism densities*,
J. Amer. Math. Soc. 24 (2011), Lemma 5.1 and its proof, p. 11 of arXiv:1005.2382v3.
-/

@[expose] public section

open Finset

namespace Mrdp

namespace PolyExpr

/-! ### Syntactic constructions -/

/-- The expression `1 - x j`. -/
def oneSub (j : ℕ) : PolyExpr :=
  add (const 1) (mul (const (-1)) (var j))

/-- The expression `∏ j < k, j ≠ i, (1 - x j)`; for `i ≥ k`, the full product
`∏ j < k, (1 - x j)`. -/
def prodOneSubExcept : ℕ → ℕ → PolyExpr
  | 0, _ => const 1
  | k + 1, i => if k = i then prodOneSubExcept k i else mul (prodOneSubExcept k i) (oneSub k)

/-- Clearing denominators: `(clear k p).1` evaluates to
`(∏ j < k, (1 - x j)) ^ (clear k p).2 * p (fun j => 1 / (1 - x j))`
(`eval_clear`), and `(clear k p).2` bounds the degree of `p`. -/
def clear (k : ℕ) : PolyExpr → PolyExpr × ℕ :=
  fold (fun i => (prodOneSubExcept k i, 1)) (fun c => (const c, 0))
    (fun a b => (add (mul a.1 ((prodOneSubExcept k k).pow (max a.2 b.2 - a.2)))
      (mul b.1 ((prodOneSubExcept k k).pow (max a.2 b.2 - b.2))), max a.2 b.2))
    (fun a b => (mul a.1 b.1, a.2 + b.2))

/-- `clear` on a variable. -/
@[simp] theorem clear_var (k i : ℕ) : clear k (var i) = (prodOneSubExcept k i, 1) := rfl

/-- `clear` on a constant. -/
@[simp] theorem clear_const (k : ℕ) (c : ℤ) : clear k (const c) = (const c, 0) := rfl

/-- `clear` on a sum. -/
@[simp] theorem clear_add (k : ℕ) (p q : PolyExpr) :
    clear k (add p q) =
      (add (mul (clear k p).1
          ((prodOneSubExcept k k).pow (max (clear k p).2 (clear k q).2 - (clear k p).2)))
        (mul (clear k q).1
          ((prodOneSubExcept k k).pow (max (clear k p).2 (clear k q).2 - (clear k q).2))),
        max (clear k p).2 (clear k q).2) := rfl

/-- `clear` on a product. -/
@[simp] theorem clear_mul (k : ℕ) (p q : PolyExpr) :
    clear k (mul p q) = (mul (clear k p).1 (clear k q).1, (clear k p).2 + (clear k q).2) := rfl

/-- For `q` in the variables `y`, the expression `q (n - 1) ^ 2 - 1` in the variables `n`. -/
def sqShiftSubOne (q : PolyExpr) : PolyExpr :=
  add (mul (q.subst fun i => add (var i) (const (-1))) (q.subst fun i => add (var i) (const (-1))))
    (const (-1))

/-- The reduction of Hilbert's tenth problem for natural solutions to Lemma 5.1. -/
def toLemma51 (q : PolyExpr) : ℕ × PolyExpr :=
  (max 6 q.varBound, (clear (max 6 q.varBound) q.sqShiftSubOne).1)

/-! ### Values -/

section eval

variable {R : Type*} [CommRing R]

/-- `prodOneSubExcept k i` evaluates to `∏ j ∈ (range k).erase i, (1 - x j)`. -/
theorem eval_prodOneSubExcept (k i : ℕ) (x : ℕ → R) :
    (prodOneSubExcept k i).eval x = ∏ j ∈ (range k).erase i, (1 - x j) := by
  induction k with
  | zero => simp [prodOneSubExcept]
  | succ k ih =>
    rw [prodOneSubExcept]
    split_ifs with h
    · subst h
      rw [ih, range_add_one, erase_insert_eq_erase, erase_eq_of_notMem (by simp)]
    · rw [eval_mul, ih, range_add_one, erase_insert_of_ne h, prod_insert (by simp)]
      simp [oneSub, sub_eq_add_neg, mul_comm]

/-- At `n`, `q.sqShiftSubOne` evaluates to `q(n - 1) ^ 2 - 1`, with `n - 1` taken coordinatewise. -/
theorem eval_sqShiftSubOne (q : PolyExpr) (n : ℕ → R) :
    q.sqShiftSubOne.eval n = (q.eval fun i => n i - 1) ^ 2 - 1 := by
  simp only [sqShiftSubOne, eval_add, eval_mul, eval_const, eval_subst, eval_var]
  push_cast
  ring_nf

end eval

/-- The value of the cleared expression, over a field, at a point with no coordinate `1` below
`k`. -/
theorem eval_clear {F : Type*} [Field F] {k : ℕ} {p : PolyExpr} (hp : p.vars ⊆ range k)
    {x : ℕ → F} (hx : ∀ j < k, x j ≠ 1) :
    (clear k p).1.eval x =
      (∏ j ∈ range k, (1 - x j)) ^ (clear k p).2 * p.eval fun j => 1 / (1 - x j) := by
  induction p with
  | var i =>
    have hi : i ∈ range k := hp (by simp [vars])
    have hne : 1 - x i ≠ 0 := sub_ne_zero.mpr (hx i (mem_range.mp hi)).symm
    simp only [clear_var, eval_prodOneSubExcept, pow_one, eval_var]
    rw [← mul_prod_erase (range k) (fun j => 1 - x j) hi]
    field_simp
  | const c => simp only [clear_const, eval_const, pow_zero, one_mul]
  | add p q ihp ihq =>
    obtain ⟨hp', hq'⟩ := union_subset_iff.mp hp
    have hW : (prodOneSubExcept k k).eval x = ∏ j ∈ range k, (1 - x j) := by
      rw [eval_prodOneSubExcept, erase_eq_of_notMem notMem_range_self]
    simp only [clear_add, eval_add, eval_mul, eval_pow, hW, ihp hp', ihq hq']
    set W := ∏ j ∈ range k, (1 - x j)
    set da := (clear k p).2
    set db := (clear k q).2
    have e1 : W ^ da * W ^ (max da db - da) = W ^ max da db := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left da db)]
    have e2 : W ^ db * W ^ (max da db - db) = W ^ max da db := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right da db)]
    linear_combination (p.eval fun j => 1 / (1 - x j)) * e1
      + (q.eval fun j => 1 / (1 - x j)) * e2
  | mul p q ihp ihq =>
    obtain ⟨hp', hq'⟩ := union_subset_iff.mp hp
    simp only [clear_mul, eval_mul, ihp hp', ihq hq', pow_add]
    ring

/-! ### Variables -/

/-- The variables of `prodOneSubExcept k i` are below `k`. -/
theorem vars_prodOneSubExcept_subset (k i : ℕ) : (prodOneSubExcept k i).vars ⊆ range k := by
  induction k with
  | zero => simp [prodOneSubExcept, vars]
  | succ k ih =>
    rw [prodOneSubExcept]
    split_ifs
    · exact ih.trans (range_subset_range.2 (Nat.le_succ k))
    · simp only [vars, oneSub]
      refine union_subset (ih.trans (range_subset_range.2 (Nat.le_succ k))) ?_
      simp

/-- The variables of `(clear k p).1` are below `k`. -/
theorem vars_clear_subset (k : ℕ) (p : PolyExpr) : (clear k p).1.vars ⊆ range k := by
  induction p with
  | var i => exact vars_prodOneSubExcept_subset k i
  | const c => simp [vars]
  | add p q hp hq =>
    simp only [clear_add, vars]
    refine union_subset (union_subset hp ?_) (union_subset hq ?_) <;>
      exact (vars_pow_subset _ _).trans (vars_prodOneSubExcept_subset k k)
  | mul p q hp hq => exact union_subset hp hq

/-- The shift `X i ↦ X i - 1` does not change the variables. -/
theorem vars_subst_shift (q : PolyExpr) :
    (q.subst fun i => add (var i) (const (-1))).vars = q.vars := by
  induction q with
  | var i => simp [subst, vars]
  | const c => rfl
  | add p q hp hq => simp only [subst, vars, hp, hq]
  | mul p q hp hq => simp only [subst, vars, hp, hq]

/-- `q.sqShiftSubOne` has no variables other than those of `q`. -/
theorem vars_sqShiftSubOne (q : PolyExpr) : q.sqShiftSubOne.vars ⊆ q.vars := by
  simp only [sqShiftSubOne, vars, vars_subst_shift, union_self, union_empty, subset_rfl]

/-! ### Computability -/

/-- `prodOneSubExcept` as a `Nat.rec`, the form used to show it is primitive recursive. -/
theorem prodOneSubExcept_eq_rec (k i : ℕ) :
    prodOneSubExcept k i = k.rec (motive := fun _ => PolyExpr) (const 1)
      (fun n IH => if n = i then IH else mul IH (oneSub n)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prodOneSubExcept, ih]

/-- `oneSub j` depends primitive recursively on `j`. -/
theorem primrec_oneSub : Primrec oneSub :=
  (primrec₂_add.comp (Primrec.const (const 1))
    (primrec₂_mul.comp (Primrec.const (const (-1))) primrec_var)).of_eq fun _ => rfl

/-- `prodOneSubExcept` is primitive recursive. -/
theorem primrec₂_prodOneSubExcept : Primrec₂ prodOneSubExcept := by
  have hstep : Primrec₂ fun (x : ℕ × ℕ) (s : ℕ × PolyExpr) =>
      if s.1 = x.2 then s.2 else mul s.2 (oneSub s.1) :=
    Primrec₂.mk (Primrec.ite (c := fun p : (ℕ × ℕ) × (ℕ × PolyExpr) => p.2.1 = p.1.2)
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
      (primrec₂_mul.comp (Primrec.snd.comp Primrec.snd)
        (primrec_oneSub.comp (Primrec.fst.comp Primrec.snd))))
  have h2 := Primrec.nat_rec' (f := fun x : ℕ × ℕ => x.1) (g := fun _ => const 1)
    (h := fun x s => if s.1 = x.2 then s.2 else mul s.2 (oneSub s.1)) Primrec.fst
    (Primrec.const _) hstep
  exact Primrec₂.mk (h2.of_eq fun x => (prodOneSubExcept_eq_rec x.1 x.2).symm)

/-- `clear` is primitive recursive. -/
theorem primrec₂_clear : Primrec₂ clear := by
  have hv : Primrec₂ fun (k i : ℕ) => (prodOneSubExcept k i, 1) :=
    Primrec₂.mk (Primrec.pair primrec₂_prodOneSubExcept (Primrec.const 1))
  have hc : Primrec₂ fun (_ : ℕ) (c : ℤ) => (const c, (0 : ℕ)) :=
    Primrec₂.mk (Primrec.pair (primrec_const.comp Primrec.snd) (Primrec.const 0))
  have hP : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      prodOneSubExcept x.1 x.1 :=
    primrec₂_prodOneSubExcept.comp Primrec.fst Primrec.fst
  have hM : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      max x.2.1.2 x.2.2.2 :=
    Primrec.nat_max.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA1 : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) => x.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hB1 : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hA2 : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) => x.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hB2 : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hpa : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      (prodOneSubExcept x.1 x.1).pow (max x.2.1.2 x.2.2.2 - x.2.1.2) :=
    primrec₂_pow.comp hP (Primrec.nat_sub.comp hM hA2)
  have hpb : Primrec fun x : ℕ × ((PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      (prodOneSubExcept x.1 x.1).pow (max x.2.1.2 x.2.2.2 - x.2.2.2) :=
    primrec₂_pow.comp hP (Primrec.nat_sub.comp hM hB2)
  have ha : Primrec₂ fun (k : ℕ) (s : (PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      (add (mul s.1.1 ((prodOneSubExcept k k).pow (max s.1.2 s.2.2 - s.1.2)))
        (mul s.2.1 ((prodOneSubExcept k k).pow (max s.1.2 s.2.2 - s.2.2))),
        max s.1.2 s.2.2) :=
    Primrec₂.mk (Primrec.pair (primrec₂_add.comp (primrec₂_mul.comp hA1 hpa)
      (primrec₂_mul.comp hB1 hpb)) hM)
  have hm : Primrec₂ fun (_ : ℕ) (s : (PolyExpr × ℕ) × (PolyExpr × ℕ)) =>
      (mul s.1.1 s.2.1, s.1.2 + s.2.2) :=
    Primrec₂.mk (Primrec.pair (primrec₂_mul.comp hA1 hB1) (Primrec.nat_add.comp hA2 hB2))
  have h := primrec_fold (α := ℕ) (σ := PolyExpr × ℕ)
    (fv := fun k i => (prodOneSubExcept k i, 1)) (fc := fun _ c => (const c, 0))
    (fa := fun k a b => (add (mul a.1 ((prodOneSubExcept k k).pow (max a.2 b.2 - a.2)))
      (mul b.1 ((prodOneSubExcept k k).pow (max a.2 b.2 - b.2))), max a.2 b.2))
    (fm := fun _ a b => (mul a.1 b.1, a.2 + b.2)) hv hc ha hm
  exact h.of_eq fun k p => rfl

/-- `toLemma51` is primitive recursive. -/
theorem primrec_toLemma51 : Primrec toLemma51 := by
  have hK : Primrec fun q : PolyExpr => max 6 q.varBound :=
    Primrec.nat_max.comp (Primrec.const 6) primrec_varBound
  have hσ : Primrec fun i : ℕ => add (var i) (const (-1)) :=
    primrec₂_add.comp primrec_var (Primrec.const (const (-1)))
  have hs := primrec_subst hσ
  have hsq : Primrec sqShiftSubOne :=
    (primrec₂_add.comp (primrec₂_mul.comp hs hs) (Primrec.const (const (-1)))).of_eq
      fun _ => rfl
  have hcl : Primrec fun q : PolyExpr => clear (max 6 q.varBound) q.sqShiftSubOne :=
    primrec₂_clear.comp hK hsq
  exact (Primrec.pair hK (Primrec.fst.comp hcl)).of_eq fun _ => rfl

/-! ### The reduction -/

/-- The question of Lemma 5.1 on a pair `(k, p)`, with the instance conditions: the predicate of
`Mrdp.HatamiNorineLemma51`. -/
def Lemma51Question (e : ℕ × PolyExpr) : Prop :=
  6 ≤ e.1 ∧ e.2.vars ⊆ range e.1 ∧
    ∃ x : ℕ → ℚ, (∀ i, ∃ n : ℕ, 0 < n ∧ x i = 1 - 1 / n) ∧ e.2.eval x < 0

/-- `toLemma51 q` is an instance of Lemma 5.1. -/
theorem toLemma51_instance (q : PolyExpr) :
    6 ≤ (toLemma51 q).1 ∧ (toLemma51 q).2.vars ⊆ range (toLemma51 q).1 :=
  ⟨le_max_left _ _, vars_clear_subset _ _⟩

/-- The variables of `q.sqShiftSubOne` are below the number of variables of `toLemma51 q`. -/
theorem vars_sqShiftSubOne_subset_range (q : PolyExpr) :
    q.sqShiftSubOne.vars ⊆ range (max 6 q.varBound) :=
  (vars_sqShiftSubOne q).trans ((vars_subset_range_varBound q).trans
    (range_subset_range.2 (le_max_right _ _)))

/-- The value of the reduced polynomial at a point with no coordinate `1` below
`max 6 q.varBound`. -/
theorem toLemma51_eval (q : PolyExpr) {x : ℕ → ℚ} (hx : ∀ j < max 6 q.varBound, x j ≠ 1) :
    (toLemma51 q).2.eval x = (∏ j ∈ range (max 6 q.varBound), (1 - x j)) ^
      (clear (max 6 q.varBound) q.sqShiftSubOne).2 *
      q.sqShiftSubOne.eval fun j => 1 / (1 - x j) :=
  eval_clear (vars_sqShiftSubOne_subset_range q) hx

/-- Solutions of `q = 0` in natural numbers give points of `{1 - 1/n}ᵏ` where the reduced
polynomial is negative. -/
theorem exists_neg_of_exists_nat_root (q : PolyExpr)
    (h : ∃ y : ℕ → ℕ, (q.eval fun i => (y i : ℤ)) = 0) :
    ∃ x : ℕ → ℚ, (∀ i, ∃ n : ℕ, 0 < n ∧ x i = 1 - 1 / n) ∧ (toLemma51 q).2.eval x < 0 := by
  obtain ⟨y, hy⟩ := h
  have hpos : ∀ j, (0 : ℚ) < ((y j + 1 : ℕ) : ℚ) := fun j => by positivity
  have hd : ∀ j, 1 - (1 - 1 / ((y j + 1 : ℕ) : ℚ)) = 1 / ((y j + 1 : ℕ) : ℚ) :=
    fun j => sub_sub_cancel _ _
  have hne : ∀ j, 1 - 1 / ((y j + 1 : ℕ) : ℚ) ≠ 1 := by
    intro j h1
    have h2 : 0 < 1 / ((y j + 1 : ℕ) : ℚ) := one_div_pos.2 (hpos j)
    linarith
  have hW : 0 < ∏ j ∈ range (max 6 q.varBound), (1 - (1 - 1 / ((y j + 1 : ℕ) : ℚ))) := by
    apply Finset.prod_pos
    intro j _
    rw [hd j]
    exact one_div_pos.2 (hpos j)
  have hf : ∀ j, 1 / (1 - (1 - 1 / ((y j + 1 : ℕ) : ℚ))) - 1 = ((y j : ℕ) : ℚ) := by
    intro j
    rw [hd j, one_div_one_div]
    push_cast
    ring
  have key : q.sqShiftSubOne.eval (fun j => 1 / (1 - (1 - 1 / ((y j + 1 : ℕ) : ℚ)))) = -1 := by
    rw [eval_sqShiftSubOne]
    simp only [hf]
    rw [eval_natCast_eq, hy]
    simp
  refine ⟨fun i => 1 - 1 / ((y i + 1 : ℕ) : ℚ), fun i => ⟨y i + 1, Nat.succ_pos _, rfl⟩, ?_⟩
  rw [toLemma51_eval q (fun j _ => hne j), key]
  have := pow_pos hW (clear (max 6 q.varBound) q.sqShiftSubOne).2
  linarith

/-- Points of `{1 - 1/n}ᵏ` where the reduced polynomial is negative give solutions of `q = 0` in
natural numbers. -/
theorem exists_nat_root_of_exists_neg (q : PolyExpr)
    (h : ∃ x : ℕ → ℚ, (∀ i, ∃ n : ℕ, 0 < n ∧ x i = 1 - 1 / n) ∧ (toLemma51 q).2.eval x < 0) :
    ∃ y : ℕ → ℕ, (q.eval fun i => (y i : ℤ)) = 0 := by
  obtain ⟨x, hx, hneg⟩ := h
  choose n hn hxn using hx
  have hpos : ∀ j, 0 < 1 - x j := fun j => by
    rw [hxn j, sub_sub_cancel]
    have : (0 : ℚ) < (n j : ℚ) := by exact_mod_cast hn j
    exact one_div_pos.2 this
  have hne : ∀ j < max 6 q.varBound, x j ≠ 1 := fun j _ h1 => by
    have := hpos j
    rw [h1, sub_self] at this
    exact lt_irrefl _ this
  have hW : 0 < ∏ j ∈ range (max 6 q.varBound), (1 - x j) :=
    Finset.prod_pos fun j _ => hpos j
  rw [toLemma51_eval q hne] at hneg
  have hf : ∀ j, 1 / (1 - x j) = (n j : ℚ) := fun j => by
    rw [hxn j, sub_sub_cancel, one_div_one_div]
  have hg : ∀ j, 1 / (1 - x j) - 1 = ((n j - 1 : ℕ) : ℚ) := by
    intro j
    rw [hf j, Nat.cast_sub (show 1 ≤ n j from hn j), Nat.cast_one]
  rw [eval_sqShiftSubOne] at hneg
  simp only [hg] at hneg
  rw [eval_natCast_eq] at hneg
  set z : ℤ := q.eval fun i => ((n i - 1 : ℕ) : ℤ)
  have hWd : 0 < (∏ j ∈ range (max 6 q.varBound), (1 - x j)) ^
      (clear (max 6 q.varBound) q.sqShiftSubOne).2 := pow_pos hW _
  have h2 : (z : ℚ) ^ 2 - 1 < 0 := by
    by_contra hc
    have := mul_nonneg hWd.le (not_lt.mp hc)
    linarith
  have h3 : z ^ 2 < 1 := by exact_mod_cast (by linarith : (z : ℚ) ^ 2 < 1)
  have h4 : -1 < z ∧ z < 1 := by constructor <;> nlinarith
  have hz : z = 0 := by omega
  exact ⟨fun i => n i - 1, hz⟩

/-- The reduction is correct. -/
theorem lemma51Question_toLemma51 (q : PolyExpr) :
    Lemma51Question (toLemma51 q) ↔ ∃ y : ℕ → ℕ, (q.eval fun i => (y i : ℤ)) = 0 :=
  ⟨fun h => exists_nat_root_of_exists_neg q h.2.2,
    fun h => ⟨(toLemma51_instance q).1, (toLemma51_instance q).2,
      exists_neg_of_exists_nat_root q h⟩⟩

/-- **Hatami–Norine, Lemma 5.1**: whether an integer polynomial in `k ≥ 6` variables takes a
negative value on `{1 - 1/n : n ≥ 1}ᵏ` is undecidable. -/
theorem hatamiNorine_lemma51 : ¬ComputablePred Lemma51Question := fun h =>
  not_computablePred_exists_nat_root (ComputablePred.computable_of_manyOneReducible
    ⟨toLemma51, primrec_toLemma51.to_comp, fun q => (lemma51Question_toLemma51 q).symm⟩ h)

/-- Lemma 5.1 without the number of variables: whether an integer polynomial takes a negative
value at some point with all coordinates in `{1 - 1/n : n ≥ 1}` is undecidable. -/
theorem not_computablePred_exists_neg :
    ¬ComputablePred fun p : PolyExpr =>
      ∃ x : ℕ → ℚ, (∀ i, ∃ n : ℕ, 0 < n ∧ x i = 1 - 1 / n) ∧ p.eval x < 0 := fun h =>
  not_computablePred_exists_nat_root (ComputablePred.computable_of_manyOneReducible
    ⟨fun q => (toLemma51 q).2, (Primrec.snd.comp primrec_toLemma51).to_comp,
      fun q => ⟨exists_neg_of_exists_nat_root q, exists_nat_root_of_exists_neg q⟩⟩ h)

/-! ### The problem on its instances -/

/-- The variables of `p` are below `k` if and only if `p.varBound ≤ k`. -/
theorem vars_subset_range_iff_varBound_le (p : PolyExpr) (k : ℕ) :
    p.vars ⊆ range k ↔ p.varBound ≤ k := by
  refine ⟨fun h => ?_, fun h => (vars_subset_range_varBound p).trans
    (Finset.range_subset_range.2 h)⟩
  induction p with
  | var i =>
    have hi : i ∈ range k := h (by simp [vars])
    simp only [varBound, fold_var]
    simp only [Finset.mem_range] at hi
    omega
  | const c => simp [varBound]
  | add p q hp hq =>
    have h' : p.vars ⊆ range k ∧ q.vars ⊆ range k := by simpa [vars] using h
    simp only [varBound, fold_add]
    exact max_le (hp h'.1) (hq h'.2)
  | mul p q hp hq =>
    have h' : p.vars ⊆ range k ∧ q.vars ⊆ range k := by simpa [vars] using h
    simp only [varBound, fold_mul]
    exact max_le (hp h'.1) (hq h'.2)

/-- Being an instance of Lemma 5.1 is decidable. -/
theorem computablePred_lemma51Instance :
    ComputablePred fun e : ℕ × PolyExpr => 6 ≤ e.1 ∧ e.2.vars ⊆ range e.1 := by
  have h : (fun e : ℕ × PolyExpr => 6 ≤ e.1 ∧ e.2.vars ⊆ range e.1) =
      fun e => 6 ≤ e.1 ∧ e.2.varBound ≤ e.1 :=
    funext fun e => propext (and_congr_right fun _ => vars_subset_range_iff_varBound_le _ _)
  rw [h]
  exact PrimrecPred.computablePred (PrimrecPred.and
    (PrimrecRel.comp Primrec.nat_le (Primrec.const 6) Primrec.fst)
    (PrimrecRel.comp Primrec.nat_le (primrec_varBound.comp Primrec.snd) Primrec.fst))

/-- **Hatami–Norine, Lemma 5.1, on its instances**: no computable function answers the question of
Lemma 5.1 correctly on every instance (whatever it answers elsewhere). -/
theorem hatamiNorine_lemma51_on_instances :
    ¬∃ f : ℕ × PolyExpr → Bool, Computable f ∧
      ∀ e : ℕ × PolyExpr, 6 ≤ e.1 → e.2.vars ⊆ range e.1 → (f e = true ↔ Lemma51Question e) := by
  rintro ⟨f, hf, hcorr⟩
  have key : ∀ e : ℕ × PolyExpr, Lemma51Question e ↔
      ((6 ≤ e.1 ∧ e.2.vars ⊆ range e.1) ∧ f e = true) := fun e => by
    constructor
    · intro hq
      exact ⟨⟨hq.1, hq.2.1⟩, (hcorr e hq.1 hq.2.1).2 hq⟩
    · rintro ⟨⟨h1, h2⟩, hfe⟩
      exact (hcorr e h1 h2).1 hfe
  have hI := computablePred_lemma51Instance
  have hg : Computable fun e : ℕ × PolyExpr =>
      decide (6 ≤ e.1 ∧ e.2.vars ⊆ range e.1) && f e :=
    Primrec.and.to_comp.comp hI.decide hf
  have hQ : ComputablePred Lemma51Question :=
    ComputablePred.computable_iff.2 ⟨_, hg, funext fun e => propext (by
      simp only [key e, Bool.and_eq_true, decide_eq_true_eq])⟩
  exact hatamiNorine_lemma51 hQ

/-- The instances of Lemma 5.1 with a negative answer do not form a computably enumerable set. -/
theorem not_rePred_lemma51_no :
    ¬REPred fun e : ℕ × PolyExpr => 6 ≤ e.1 ∧ e.2.vars ⊆ range e.1 ∧ ¬Lemma51Question e := by
  intro h
  refine not_rePred_not_exists_nat_root ((h.comp primrec_toLemma51.to_comp).of_eq fun q => ?_)
  rw [lemma51Question_toLemma51]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨(toLemma51_instance q).1, (toLemma51_instance q).2, h'⟩⟩

end PolyExpr

end Mrdp
