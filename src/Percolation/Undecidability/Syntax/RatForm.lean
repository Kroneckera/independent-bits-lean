/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import Percolation.Tools.Algebra.BigOperators

/-!
# Rational expressions given as syntax

Outline: `GUIDE.md` §10.15.

`RatForm V` is a formal fraction `num / den` of two integer polynomials in the variables `V`, with
the operations `0`, `1`, `+`, `-`, `*`, `⁻¹`, `/`, `^`, rational constants `RatForm.const`,
variables `RatForm.var`, and sums and products of lists. Its value `r.eval μ` is the quotient of
the values, and `r.Defined μ` says that the denominator does not vanish at `μ`.

**No divisor is lost.** Fractions are never cancelled, and the inverse of `N / M` is `M² / (N M)`.
Hence an expression is defined exactly when *all* divisors that occur in it, at every depth, are
nonzero: `RatForm.defined_add`, `defined_mul`, `defined_inv`, `defined_pow`, `defined_list_sum` and
`defined_list_prod` are equivalences, and `simp` turns `r.Defined μ` into the list of these
conditions. The values of products, inverses, quotients and powers are given by `simp` without
hypotheses; the value of a sum needs that both summands are defined.

The degree, the variables that occur, and primitive recursiveness are in
`Percolation.Undecidability.Syntax.RatForm.Complexity`.
-/

@[expose] public section

open PosetLaws

namespace Percolation

/-- A rational expression in the variables `V`, given as syntax: a formal fraction of two integer
polynomials. -/
@[ext]
structure RatForm (V : Type*) where
  /-- The numerator. -/
  num : PolyList V
  /-- The denominator. -/
  den : PolyList V

namespace RatForm

variable {V : Type*}

/-! ### Operations -/

/-- The rational constant `c`. -/
def const (c : ℚ) : RatForm V :=
  ⟨.const c.num, .const c.den⟩

/-- The variable `v`. -/
def var (v : V) : RatForm V :=
  ⟨.var v, .const 1⟩

instance : Zero (RatForm V) := ⟨const 0⟩

instance : One (RatForm V) := ⟨const 1⟩

instance : Inhabited (RatForm V) := ⟨0⟩

instance : Add (RatForm V) := ⟨fun a b => ⟨a.num.mul b.den ++ b.num.mul a.den, a.den.mul b.den⟩⟩

instance : Neg (RatForm V) := ⟨fun a => ⟨a.num.smul (-1), a.den⟩⟩

instance : Sub (RatForm V) := ⟨fun a b => a + -b⟩

instance : Mul (RatForm V) := ⟨fun a b => ⟨a.num.mul b.num, a.den.mul b.den⟩⟩

/-- The inverse of `N / M` is `M² / (N M)`: the condition `M ≠ 0` is kept. -/
instance : Inv (RatForm V) := ⟨fun a => ⟨a.den.mul a.den, a.num.mul a.den⟩⟩

instance : Div (RatForm V) := ⟨fun a b => a * b⁻¹⟩

instance : Pow (RatForm V) ℕ := ⟨fun a n => ⟨a.num.pow n, a.den.pow n⟩⟩

/-- Unfolding of `0`. -/
theorem zero_def : (0 : RatForm V) = const 0 :=
  rfl

/-- Unfolding of `1`. -/
theorem one_def : (1 : RatForm V) = const 1 :=
  rfl

/-- Unfolding of a sum. -/
theorem add_def (a b : RatForm V) :
    a + b = ⟨a.num.mul b.den ++ b.num.mul a.den, a.den.mul b.den⟩ :=
  rfl

/-- Unfolding of an opposite. -/
theorem neg_def (a : RatForm V) : -a = ⟨a.num.smul (-1), a.den⟩ :=
  rfl

/-- Unfolding of a difference. -/
theorem sub_def (a b : RatForm V) : a - b = a + -b :=
  rfl

/-- Unfolding of a product. -/
theorem mul_def (a b : RatForm V) : a * b = ⟨a.num.mul b.num, a.den.mul b.den⟩ :=
  rfl

/-- Unfolding of an inverse. -/
theorem inv_def (a : RatForm V) : a⁻¹ = ⟨a.den.mul a.den, a.num.mul a.den⟩ :=
  rfl

/-- Unfolding of a quotient. -/
theorem div_def (a b : RatForm V) : a / b = a * b⁻¹ :=
  rfl

/-- Unfolding of a power. -/
theorem pow_def (a : RatForm V) (n : ℕ) : a ^ n = ⟨a.num.pow n, a.den.pow n⟩ :=
  rfl

/-! ### Values and domains -/

section Eval

/-- The value of a rational expression at `μ`: the quotient of the values of the numerator and the
denominator. -/
noncomputable def eval (a : RatForm V) (μ : V → ℝ) : ℝ :=
  a.num.eval μ / a.den.eval μ

/-- The rational expression `a` is defined at `μ`: no divisor in it vanishes. -/
def Defined (a : RatForm V) (μ : V → ℝ) : Prop :=
  a.den.eval μ ≠ 0

variable {μ : V → ℝ} {a b : RatForm V}

/-- Unfolding of `RatForm.eval`. -/
theorem eval_def (a : RatForm V) (μ : V → ℝ) : a.eval μ = a.num.eval μ / a.den.eval μ :=
  rfl

/-- Unfolding of `RatForm.Defined`. -/
theorem defined_iff : a.Defined μ ↔ a.den.eval μ ≠ 0 :=
  Iff.rfl

/-- The value of a constant. -/
@[simp]
theorem eval_const (c : ℚ) : (const c).eval μ = c := by
  simp [eval, const, ← Rat.cast_def]

/-- A constant is defined everywhere. -/
@[simp]
theorem defined_const (c : ℚ) : (const c).Defined μ := by
  simp [Defined, const]

/-- The value of a variable. -/
@[simp]
theorem eval_var (v : V) : (var v).eval μ = μ v := by
  simp [eval, var]

/-- A variable is defined everywhere. -/
@[simp]
theorem defined_var (v : V) : (var v).Defined μ := by
  simp [Defined, var]

/-- The value of `0`. -/
@[simp]
theorem eval_zero : (0 : RatForm V).eval μ = 0 := by
  simp [zero_def]

/-- The constant `0` is defined everywhere. -/
@[simp]
theorem defined_zero : (0 : RatForm V).Defined μ :=
  defined_const 0

/-- The value of `1`. -/
@[simp]
theorem eval_one : (1 : RatForm V).eval μ = 1 := by
  simp [one_def]

/-- The constant `1` is defined everywhere. -/
@[simp]
theorem defined_one : (1 : RatForm V).Defined μ :=
  defined_const 1

/-- The value of an opposite. -/
@[simp]
theorem eval_neg : (-a).eval μ = -a.eval μ := by
  simp [eval, neg_def, neg_div]

/-- The condition for an opposite to be defined. -/
@[simp]
theorem defined_neg : (-a).Defined μ ↔ a.Defined μ :=
  Iff.rfl

/-- The value of a sum of two defined expressions. -/
@[simp]
theorem eval_add (ha : a.Defined μ) (hb : b.Defined μ) : (a + b).eval μ = a.eval μ + b.eval μ := by
  simp only [eval, add_def, PolyList.eval_append, PolyList.eval_mul]
  rw [div_add_div _ _ ha hb, mul_comm (b.num.eval μ)]

/-- The condition for a sum to be defined. -/
@[simp]
theorem defined_add : (a + b).Defined μ ↔ a.Defined μ ∧ b.Defined μ := by
  simp [Defined, add_def]

/-- The value of a difference of two defined expressions. -/
@[simp]
theorem eval_sub (ha : a.Defined μ) (hb : b.Defined μ) : (a - b).eval μ = a.eval μ - b.eval μ := by
  rw [sub_def, eval_add ha (defined_neg.2 hb), eval_neg, sub_eq_add_neg]

/-- The condition for a difference to be defined. -/
@[simp]
theorem defined_sub : (a - b).Defined μ ↔ a.Defined μ ∧ b.Defined μ := by
  rw [sub_def, defined_add, defined_neg]

/-- The value of a product. -/
@[simp]
theorem eval_mul : (a * b).eval μ = a.eval μ * b.eval μ := by
  simp [eval, mul_def, div_mul_div_comm]

/-- The condition for a product to be defined. -/
@[simp]
theorem defined_mul : (a * b).Defined μ ↔ a.Defined μ ∧ b.Defined μ := by
  simp [Defined, mul_def]

/-- The value of an inverse. -/
@[simp]
theorem eval_inv : a⁻¹.eval μ = (a.eval μ)⁻¹ := by
  simp only [eval, inv_def, PolyList.eval_mul, inv_div]
  rcases eq_or_ne (a.den.eval μ) 0 with h | h
  · simp [h]
  · exact mul_div_mul_right _ _ h

/-- An inverse is defined if the expression is defined and nonzero. -/
@[simp]
theorem defined_inv : a⁻¹.Defined μ ↔ a.Defined μ ∧ a.eval μ ≠ 0 := by
  simp only [Defined, inv_def, PolyList.eval_mul, eval, ne_eq, mul_eq_zero, div_eq_zero_iff]
  tauto

/-- The value of a quotient. -/
@[simp]
theorem eval_div : (a / b).eval μ = a.eval μ / b.eval μ := by
  rw [div_def, eval_mul, eval_inv, div_eq_mul_inv]

/-- The condition for a quotient to be defined. -/
@[simp]
theorem defined_div : (a / b).Defined μ ↔ a.Defined μ ∧ b.Defined μ ∧ b.eval μ ≠ 0 := by
  rw [div_def, defined_mul, defined_inv]

/-- The value of a power. -/
@[simp]
theorem eval_pow (n : ℕ) : (a ^ n).eval μ = a.eval μ ^ n := by
  simp [eval, pow_def, div_pow]

/-- A positive power is defined if the base is defined. -/
theorem defined_pow {n : ℕ} (hn : n ≠ 0) : (a ^ n).Defined μ ↔ a.Defined μ := by
  simp [Defined, pow_def, hn]

/-- A positive power is defined if the base is defined. -/
@[simp]
theorem defined_pow_succ (n : ℕ) : (a ^ (n + 1)).Defined μ ↔ a.Defined μ :=
  defined_pow n.succ_ne_zero

/-- A power of a defined expression is defined. -/
theorem Defined.pow (h : a.Defined μ) (n : ℕ) : (a ^ n).Defined μ := by
  simpa [Defined, pow_def] using pow_ne_zero n h

/-- The condition for the sum of a list to be defined. -/
@[simp]
theorem defined_list_sum {l : List (RatForm V)} : l.sum.Defined μ ↔ ∀ a ∈ l, a.Defined μ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The condition for the product of a list to be defined. -/
@[simp]
theorem defined_list_prod {l : List (RatForm V)} : l.prod.Defined μ ↔ ∀ a ∈ l, a.Defined μ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The value of a sum of a list of defined expressions. -/
theorem eval_list_sum {l : List (RatForm V)} (h : ∀ a ∈ l, a.Defined μ) :
    l.sum.eval μ = (l.map fun a => a.eval μ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons, eval_add h.1 (defined_list_sum.2 h.2), ih h.2, List.map_cons, List.sum_cons]

/-- The value of the product of a list. -/
@[simp]
theorem eval_list_prod {l : List (RatForm V)} :
    l.prod.eval μ = (l.map fun a => a.eval μ).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The value of a sum over a range of defined expressions. -/
theorem eval_sum_range {n : ℕ} {f : ℕ → RatForm V} (h : ∀ i < n, (f i).Defined μ) :
    ((List.range n).map f).sum.eval μ = ∑ i ∈ Finset.range n, (f i).eval μ := by
  rw [eval_list_sum (by simpa using h), List.map_map, ← List.sum_map_range]
  rfl

/-- The value of a product over a range. -/
theorem eval_prod_range (n : ℕ) (f : ℕ → RatForm V) :
    ((List.range n).map f).prod.eval μ = ∏ i ∈ Finset.range n, (f i).eval μ := by
  rw [eval_list_prod, List.map_map, ← List.prod_map_range]
  rfl

end Eval

end RatForm

end Percolation
