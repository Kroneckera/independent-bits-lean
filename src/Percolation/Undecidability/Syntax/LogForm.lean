/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Undecidability.Syntax.RatForm

/-!
# Linear combinations of logarithms as syntax

Outline: `GUIDE.md` §10.15.

`LogForm V` is a formal linear combination `E = ∑ᵢ qᵢ ln aᵢ` with rational coefficients `qᵢ` and
rational expressions `aᵢ`; it has the operations `+`, `-`, `q • E` and the terms `LogForm.log a`.
Its value `E.eval μ` is linear without any hypotheses. `E.Defined μ` says that all `aᵢ` are defined
and positive.

The power `e^{k E} = ∏ᵢ aᵢ ^ (k qᵢ)` with `k = E.clearing`, a common denominator of the `qᵢ`, is a
rational expression, `LogForm.exp E` (`eval_exp`). It is defined only if all `aᵢ` are nonzero, also
those with a positive or a zero exponent (`defined_exp`), so the arguments of the logarithms need no
separate conditions.

The degree, the variables that occur, and primitive recursiveness are in
`Percolation.Undecidability.Syntax.LogForm.Complexity`.
-/

@[expose] public section

namespace Percolation

namespace RatForm

variable {V : Type*} {a : RatForm V} {μ : V → ℝ}

/-- The power `a ^ z` with an integer exponent. It is defined only if `a` is nonzero, also for
`z ≥ 0`. -/
def zpow (a : RatForm V) (z : ℤ) : RatForm V :=
  a ^ (z.toNat + 1) * a⁻¹ ^ ((-z).toNat + 1)

/-- A power with an integer exponent is defined if the base is defined and nonzero. -/
@[simp]
theorem defined_zpow (z : ℤ) : (a.zpow z).Defined μ ↔ a.Defined μ ∧ a.eval μ ≠ 0 := by
  simp only [zpow, defined_mul, defined_pow_succ, defined_inv]
  tauto

/-- The value of a power with an integer exponent. -/
theorem eval_zpow (h : a.eval μ ≠ 0) (z : ℤ) : (a.zpow z).eval μ = a.eval μ ^ z := by
  rw [zpow, eval_mul, eval_pow, eval_pow, eval_inv, ← zpow_natCast, ← zpow_natCast, inv_zpow',
    ← zpow_add₀ h]
  congr 1
  push_cast
  omega

end RatForm

/-- A formal linear combination `∑ᵢ qᵢ ln aᵢ` of logarithms of rational expressions with rational
coefficients. -/
@[ext]
structure LogForm (V : Type*) where
  /-- The pairs `(qᵢ, aᵢ)` of a coefficient and the argument of the logarithm. -/
  terms : List (ℚ × RatForm V)

namespace LogForm

variable {V : Type*}

/-! ### Operations -/

/-- The logarithm of the rational expression `a`. -/
def log (a : RatForm V) : LogForm V :=
  ⟨[(1, a)]⟩

instance : Zero (LogForm V) := ⟨⟨[]⟩⟩

instance : Inhabited (LogForm V) := ⟨0⟩

instance : Add (LogForm V) := ⟨fun E F => ⟨E.terms ++ F.terms⟩⟩

instance : Neg (LogForm V) := ⟨fun E => ⟨E.terms.map fun t => (-t.1, t.2)⟩⟩

instance : Sub (LogForm V) := ⟨fun E F => E + -F⟩

instance : SMul ℚ (LogForm V) := ⟨fun q E => ⟨E.terms.map fun t => (q * t.1, t.2)⟩⟩

/-- The terms of the logarithm of an expression. -/
@[simp]
theorem terms_log (a : RatForm V) : (log a).terms = [(1, a)] :=
  rfl

/-- The terms of `0`. -/
@[simp]
theorem terms_zero : (0 : LogForm V).terms = [] :=
  rfl

/-- The terms of a sum. -/
@[simp]
theorem terms_add (E F : LogForm V) : (E + F).terms = E.terms ++ F.terms :=
  rfl

/-- The terms of an opposite. -/
@[simp]
theorem terms_neg (E : LogForm V) : (-E).terms = E.terms.map fun t => (-t.1, t.2) :=
  rfl

/-- Unfolding of a difference. -/
theorem sub_def (E F : LogForm V) : E - F = E + -F :=
  rfl

/-- The terms of a multiple. -/
@[simp]
theorem terms_smul (q : ℚ) (E : LogForm V) :
    (q • E).terms = E.terms.map fun t => (q * t.1, t.2) :=
  rfl

/-! ### Values and domains -/

section Eval

/-- The value `∑ᵢ qᵢ ln aᵢ` of a combination of logarithms at `μ`. -/
noncomputable def eval (E : LogForm V) (μ : V → ℝ) : ℝ :=
  (E.terms.map fun t => (t.1 : ℝ) * Real.log (t.2.eval μ)).sum

/-- The arguments of all logarithms in `E` are defined and positive at `μ`. -/
def Defined (E : LogForm V) (μ : V → ℝ) : Prop :=
  ∀ t ∈ E.terms, t.2.Defined μ ∧ 0 < t.2.eval μ

/-- The arguments of all logarithms in `E` are nonnegative at `μ`. -/
def ArgsNonneg (E : LogForm V) (μ : V → ℝ) : Prop :=
  ∀ t ∈ E.terms, 0 ≤ t.2.eval μ

variable {μ : V → ℝ} {E F : LogForm V}

/-- The value of the logarithm of an expression. -/
@[simp]
theorem eval_log (a : RatForm V) : (log a).eval μ = Real.log (a.eval μ) := by
  simp [eval]

/-- The value of `0`. -/
@[simp]
theorem eval_zero : (0 : LogForm V).eval μ = 0 := by
  simp [eval]

/-- The value of a sum. -/
@[simp]
theorem eval_add : (E + F).eval μ = E.eval μ + F.eval μ := by
  simp [eval]

/-- The value of a multiple. -/
@[simp]
theorem eval_smul (q : ℚ) : (q • E).eval μ = q * E.eval μ := by
  simp only [eval, terms_smul, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => by simp [mul_assoc])

/-- The value of an opposite. -/
@[simp]
theorem eval_neg : (-E).eval μ = -E.eval μ := by
  rw [← neg_one_mul, eval, eval, terms_neg, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => by simp)

/-- The value of a difference. -/
@[simp]
theorem eval_sub : (E - F).eval μ = E.eval μ - F.eval μ := by
  rw [sub_def, eval_add, eval_neg, sub_eq_add_neg]

/-- The condition for the logarithm of an expression to be defined. -/
@[simp]
theorem defined_log (a : RatForm V) : (log a).Defined μ ↔ a.Defined μ ∧ 0 < a.eval μ := by
  simp [Defined]

/-- The condition for `0` to be defined. -/
@[simp]
theorem defined_zero : (0 : LogForm V).Defined μ := by
  simp [Defined]

/-- The condition for a sum to be defined. -/
@[simp]
theorem defined_add : (E + F).Defined μ ↔ E.Defined μ ∧ F.Defined μ :=
  List.forall_mem_append

/-- The condition for an opposite to be defined. -/
@[simp]
theorem defined_neg : (-E).Defined μ ↔ E.Defined μ := by
  simp only [Defined, terms_neg, List.forall_mem_map]

/-- The condition for a difference to be defined. -/
@[simp]
theorem defined_sub : (E - F).Defined μ ↔ E.Defined μ ∧ F.Defined μ := by
  rw [sub_def, defined_add, defined_neg]

/-- The condition for a multiple to be defined. -/
@[simp]
theorem defined_smul (q : ℚ) : (q • E).Defined μ ↔ E.Defined μ := by
  simp only [Defined, terms_smul, List.forall_mem_map]

/-- Nonnegative arguments of the logarithms in the logarithm of an expression. -/
@[simp]
theorem argsNonneg_log (a : RatForm V) : (log a).ArgsNonneg μ ↔ 0 ≤ a.eval μ := by
  simp [ArgsNonneg]

/-- Nonnegative arguments of the logarithms in `0`. -/
@[simp]
theorem argsNonneg_zero : (0 : LogForm V).ArgsNonneg μ := by
  simp [ArgsNonneg]

/-- Nonnegative arguments of the logarithms in a sum. -/
@[simp]
theorem argsNonneg_add : (E + F).ArgsNonneg μ ↔ E.ArgsNonneg μ ∧ F.ArgsNonneg μ :=
  List.forall_mem_append

/-- Nonnegative arguments of the logarithms in an opposite. -/
@[simp]
theorem argsNonneg_neg : (-E).ArgsNonneg μ ↔ E.ArgsNonneg μ := by
  simp only [ArgsNonneg, terms_neg, List.forall_mem_map]

/-- Nonnegative arguments of the logarithms in a difference. -/
@[simp]
theorem argsNonneg_sub : (E - F).ArgsNonneg μ ↔ E.ArgsNonneg μ ∧ F.ArgsNonneg μ := by
  rw [sub_def, argsNonneg_add, argsNonneg_neg]

/-- Nonnegative arguments of the logarithms in a multiple. -/
@[simp]
theorem argsNonneg_smul (q : ℚ) : (q • E).ArgsNonneg μ ↔ E.ArgsNonneg μ := by
  simp only [ArgsNonneg, terms_smul, List.forall_mem_map]

end Eval

/-! ### The exponential -/

section Exp

/-- A common denominator of the coefficients of `E`: the product of their denominators. -/
def clearing (E : LogForm V) : ℕ :=
  (E.terms.map fun t => t.1.den).prod

/-- The rational expression `∏ᵢ aᵢ ^ (k qᵢ)` of value `e^{k E}`, where `k = E.clearing`. -/
def exp (E : LogForm V) : RatForm V :=
  (E.terms.map fun t => t.2.zpow (t.1 * E.clearing).num).prod

variable {μ : V → ℝ} {E F : LogForm V}

/-- The common denominator is positive. -/
theorem clearing_pos (E : LogForm V) : 0 < E.clearing :=
  List.prod_pos fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
    exact t.1.den_pos

/-- The common denominator of the logarithm of an expression. -/
@[simp]
theorem clearing_log (a : RatForm V) : (log a).clearing = 1 := by
  simp [clearing]

/-- The common denominator of `0`. -/
@[simp]
theorem clearing_zero : (0 : LogForm V).clearing = 1 := by
  simp [clearing]

/-- The common denominator of a sum. -/
@[simp]
theorem clearing_add (E F : LogForm V) : (E + F).clearing = E.clearing * F.clearing := by
  simp [clearing]

/-- The common denominator of an opposite. -/
@[simp]
theorem clearing_neg (E : LogForm V) : (-E).clearing = E.clearing := by
  simp [clearing, Function.comp_def]

/-- The common denominator of a difference. -/
@[simp]
theorem clearing_sub (E F : LogForm V) : (E - F).clearing = E.clearing * F.clearing := by
  rw [sub_def, clearing_add, clearing_neg]

/-- The exponents `k qᵢ` are integers. -/
theorem cast_num_mul_clearing {t : ℚ × RatForm V} (ht : t ∈ E.terms) :
    ((t.1 * E.clearing).num : ℚ) = t.1 * E.clearing := by
  obtain ⟨m, hm⟩ : t.1.den ∣ E.clearing :=
    List.dvd_prod (List.mem_map_of_mem (f := fun t : ℚ × RatForm V => t.1.den) ht)
  have h : t.1 * E.clearing = ((t.1.num * m : ℤ) : ℚ) := by
    rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    rfl
  rw [h, Rat.num_intCast]

/-- The rational expression `E.exp` is defined if all arguments of the logarithms are defined and
nonzero. -/
theorem defined_exp : E.exp.Defined μ ↔ ∀ t ∈ E.terms, t.2.Defined μ ∧ t.2.eval μ ≠ 0 := by
  simp [exp]

/-- If the arguments of the logarithms are nonnegative, then `E.exp` is defined exactly if they are
all defined and positive. -/
theorem defined_exp_iff (h : E.ArgsNonneg μ) : E.exp.Defined μ ↔ E.Defined μ :=
  defined_exp.trans <| forall₂_congr fun t ht =>
    and_congr_right fun _ => (h t ht).lt_iff_ne'.symm

/-- If the arguments of the logarithms are defined and positive, then `E.exp` is defined. -/
theorem Defined.exp (h : E.Defined μ) : E.exp.Defined μ :=
  defined_exp.2 fun t ht => ⟨(h t ht).1, (h t ht).2.ne'⟩

/-- The value of `E.exp` is `e^{k E}`. -/
theorem eval_exp (h : E.Defined μ) : E.exp.eval μ = Real.exp (E.clearing * E.eval μ) := by
  rw [LogForm.exp, RatForm.eval_list_prod, List.map_map, eval, ← List.sum_map_mul_left,
    Real.exp_list_sum, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
  obtain ⟨-, hpos⟩ := h t ht
  have hz : (((t.1 * E.clearing).num : ℤ) : ℝ) = t.1 * E.clearing := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (cast_num_mul_clearing ht)
  rw [Function.comp_apply, Function.comp_apply, RatForm.eval_zpow hpos.ne', ← Real.rpow_intCast,
    Real.rpow_def_of_pos hpos, hz]
  congr 1
  ring

end Exp

end LogForm

end Percolation
