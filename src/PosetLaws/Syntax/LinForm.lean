/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import Mathlib.Computability.RE

/-!
# Arithmetic of integer linear forms given as syntax

`LinForm σ` is a list of terms `(a, c)`, each standing for `c * x a`. Sums are concatenations of
lists. This file contains

* integer multiples (`LinForm.smul`) and products of two forms (`LinForm.mul`, a polynomial), with
  their values;
* the value at a multiple of a point (`LinForm.eval_smul_right`), at integers
  (`LinForm.eval_intCast`), and its continuity (`LinForm.continuous_eval`);
* the same for the quadratic form `oneNegSquare e` of a pair `e = (L, Z)`: it is homogeneous of
  degree two (`oneNegSquare_smul`), has integer values at integers (`oneNegSquare_intCast`), is
  continuous (`continuous_oneNegSquare`), and it is the value of the polynomial
  `oneNegSquarePoly e` (`eval_oneNegSquarePoly`).

All operations are primitive recursive.
-/

@[expose] public section

namespace PosetLaws

variable {σ R : Type*} [CommRing R]

namespace LinForm

/-! ### Values -/

/-- The value of a sum. -/
@[simp]
theorem eval_append (L L' : LinForm σ) (x : σ → R) : eval (L ++ L') x = L.eval x + L'.eval x := by
  simp [eval]

/-- The value of a form whose terms share the coefficient `c`. -/
theorem eval_map_const {α : Type*} (x : σ → R) (g : α → σ) (c : ℤ) (l : List α) :
    eval (l.map fun y => (g y, c)) x = c * (l.map fun y => x (g y)).sum := by
  simp [eval, Function.comp_def, List.sum_map_mul_left]

/-- The multiple `c * L`. -/
def smul (c : ℤ) (L : LinForm σ) : LinForm σ :=
  L.map fun t => (t.1, c * t.2)

/-- The value of a multiple. -/
@[simp]
theorem eval_smul (c : ℤ) (L : LinForm σ) (x : σ → R) : (L.smul c).eval x = c * L.eval x := by
  simp [smul, eval, Function.comp_def, mul_assoc, List.sum_map_mul_left]

/-- The value at a multiple of a point. -/
theorem eval_smul_right (L : LinForm σ) (c : R) (x : σ → R) : L.eval (c • x) = c * L.eval x := by
  simp [eval, mul_left_comm, List.sum_map_mul_left]

/-- The value at integers is an integer. -/
theorem eval_intCast (L : LinForm σ) (z : σ → ℤ) :
    L.eval (fun a => (z a : R)) = (L.eval z : ℤ) := by
  simp [eval, Function.comp_def]

/-- A form with nonnegative coefficients is nonnegative at a nonnegative point. -/
theorem eval_nonneg {L : LinForm σ} (hL : ∀ t ∈ L, 0 ≤ t.2) {x : σ → ℝ} (hx : ∀ a, 0 ≤ x a) :
    0 ≤ L.eval x :=
  List.sum_nonneg <| List.forall_mem_map.2 fun t ht =>
    mul_nonneg (Int.cast_nonneg (hL t ht)) (hx _)

/-- The value is continuous in the arguments. -/
theorem continuous_eval [TopologicalSpace R] [IsTopologicalRing R] (L : LinForm σ) :
    Continuous fun x : σ → R => L.eval x :=
  continuous_list_sum L fun _ _ => continuous_const.mul (continuous_apply _)

/-! ### Products -/

/-- The product of two linear forms, as a polynomial. -/
def mul (L L' : LinForm σ) : PolyList σ :=
  L.flatMap fun t => L'.map fun t' => (t.2 * t'.2, [t.1, t'.1])

/-- The product of two linear forms has the product of the values. -/
@[simp]
theorem eval_mul (L L' : LinForm σ) (x : σ → R) : (L.mul L').eval x = L.eval x * L'.eval x := by
  rw [mul, PolyList.eval_flatMap, eval, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [PolyList.eval, eval, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t' _ => ?_)
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.cast_mul]
  ring

/-! ### Computability -/

section Primrec

variable [Primcodable σ]

/-- Multiplying the coefficients of a form by an integer is primitive recursive. -/
theorem primrec₂_smul : Primrec₂ (smul : ℤ → LinForm σ → LinForm σ) := by
  change Primrec fun x : ℤ × LinForm σ => x.2.map fun t => (t.1, x.1 * t.2)
  primrec

/-- The product of two linear forms is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ (mul : LinForm σ → LinForm σ → PolyList σ) := by
  change Primrec fun x : LinForm σ × LinForm σ =>
    x.1.flatMap fun t => x.2.map fun t' => (t.2 * t'.2, [t.1, t'.1])
  primrec

/-- It is decidable whether the coefficients of a form are nonnegative. -/
theorem primrecPred_forall_nonneg : PrimrecPred fun L : LinForm σ => ∀ t ∈ L, 0 ≤ t.2 :=
  (Primrec.int_le.comp (Primrec.const 0) Primrec.snd).forall_mem_list

end Primrec

end LinForm

/-! ### The quadratic form of a pair -/

/-- The quadratic form of a pair is homogeneous of degree two. -/
theorem oneNegSquare_smul (e : List (LinForm σ) × LinForm σ) (c : R) (x : σ → R) :
    oneNegSquare e (c • x) = c ^ 2 * oneNegSquare e x := by
  simp [oneNegSquare, LinForm.eval_smul_right, mul_pow, List.sum_map_mul_left, mul_sub]

/-- The value of the quadratic form of a pair at integers is an integer. -/
theorem oneNegSquare_intCast (e : List (LinForm σ) × LinForm σ) (z : σ → ℤ) :
    oneNegSquare e (fun a => (z a : R)) = (oneNegSquare e z : ℤ) := by
  simp [oneNegSquare, LinForm.eval_intCast, Function.comp_def]

/-- The quadratic form of a pair is continuous. -/
theorem continuous_oneNegSquare [TopologicalSpace R] [IsTopologicalRing R]
    (e : List (LinForm σ) × LinForm σ) : Continuous fun x : σ → R => oneNegSquare e x :=
  (continuous_list_sum e.1 fun L _ => L.continuous_eval.pow 2).sub (e.2.continuous_eval.pow 2)

/-- The quadratic form `∑ⱼ Lⱼ² - Z²` of a pair `(L, Z)`, as a polynomial. -/
def oneNegSquarePoly (e : List (LinForm σ) × LinForm σ) : PolyList σ :=
  (e.1.flatMap fun L => L.mul L) ++ e.2.mul (e.2.smul (-1))

/-- The polynomial `oneNegSquarePoly e` has the value `oneNegSquare e`. -/
theorem eval_oneNegSquarePoly (e : List (LinForm σ) × LinForm σ) (x : σ → R) :
    (oneNegSquarePoly e).eval x = oneNegSquare e x := by
  simp only [oneNegSquarePoly, PolyList.eval_append, PolyList.eval_flatMap, LinForm.eval_mul,
    LinForm.eval_smul, oneNegSquare_def, Int.cast_neg, Int.cast_one, ← sq]
  ring

/-- The polynomial `oneNegSquarePoly e` is homogeneous of degree two. -/
theorem isHomogeneous_oneNegSquarePoly (e : List (LinForm σ) × LinForm σ) :
    (oneNegSquarePoly e).IsHomogeneous 2 := by
  have h (L L' : LinForm σ) : (L.mul L').IsHomogeneous 2 :=
    .flatMap fun t _ => List.forall_mem_map.2 fun t' _ => rfl
  exact .append (.flatMap fun L _ => h L L) (h _ _)

/-- The polynomial of the quadratic form of a pair is primitive recursive in the pair. -/
theorem primrec_oneNegSquarePoly [Primcodable σ] : Primrec (oneNegSquarePoly (σ := σ)) :=
  Primrec.list_append.comp
    (Primrec.list_flatMap Primrec.fst (LinForm.primrec₂_mul.comp Primrec.snd Primrec.snd))
    (LinForm.primrec₂_mul.comp Primrec.snd
      (LinForm.primrec₂_smul.comp (Primrec.const (-1)) Primrec.snd))

/-- It is decidable whether the form `Z` of a pair `(L, Z)` has nonnegative coefficients. -/
theorem computablePred_snd_nonneg [Primcodable σ] :
    ComputablePred fun e : List (LinForm σ) × LinForm σ => ∀ t ∈ e.2, 0 ≤ t.2 :=
  (LinForm.primrecPred_forall_nonneg.comp Primrec.snd).computablePred

end PosetLaws
