/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Percolation.Undecidability.Syntax.Accept
public import Percolation.Undecidability.Syntax.LogForm.Complexity

/-!
# Conditions on linear combinations of logarithms as rational residuals

Outline: `GUIDE.md` §10.15.

Three kinds of conditions on a combination of logarithms `E` (`LogForm`) become residuals of a test.
Here `k = E.clearing` is a common denominator of the coefficients.

| condition | residual | value | an absolute value `< 1` gives |
|---|---|---|---|
| `0 < E` | `E.testPos` | `e^{-k E}` | `0 < E` |
| `E` is bounded | `E.testBounded` | `e^{k E} - e^{-k E}` | `|E| < 1` |
| `r` is small | `E.testExpMul r` | `(e^E r) ^ k` | `|r| < e^{-E}` |

For the members of a test the implications are `Accepts.eval_pos`, `Accepts.abs_logForm_lt_one` and
`Accepts.abs_eval_lt_exp`; they need only that the arguments of the logarithms are nonnegative, and
give also that they are defined and positive. Conversely the residuals vanish if `E → ∞`, `E → 0`,
`e^E r → 0` (`LogForm.vanishes_testPos`, `LogForm.vanishes_testBounded`,
`LogForm.vanishes_testExpMul`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation

namespace LogForm

variable {V : Type*}

/-! ### Residuals -/

section Tests

/-- The residual of the condition `0 < E`, of value `e^{-k E}`. -/
def testPos (E : LogForm V) : RatForm V :=
  (-E).exp

/-- The residual of the condition that `E` is bounded, of value `e^{k E} - e^{-k E}`. -/
def testBounded (E : LogForm V) : RatForm V :=
  E.exp - (-E).exp

/-- The residual of the condition that `e^E r` is small, of value `(e^E r) ^ k`. -/
def testExpMul (E : LogForm V) (r : RatForm V) : RatForm V :=
  E.exp * r ^ E.clearing

variable {μ : V → ℝ} {E : LogForm V} {r : RatForm V}

/-- The condition for the residual of `0 < E` to be defined. -/
theorem defined_testPos (h : E.ArgsNonneg μ) : E.testPos.Defined μ ↔ E.Defined μ := by
  rw [testPos, defined_exp_iff (argsNonneg_neg.2 h), defined_neg]

/-- The condition for the residual of a bounded error to be defined. -/
theorem defined_testBounded (h : E.ArgsNonneg μ) : E.testBounded.Defined μ ↔ E.Defined μ := by
  rw [testBounded, RatForm.defined_sub, defined_exp_iff h, defined_exp_iff (argsNonneg_neg.2 h),
    defined_neg, and_self_iff]

/-- The condition for the residual `(e^E r) ^ k` to be defined. -/
theorem defined_testExpMul (h : E.ArgsNonneg μ) :
    (E.testExpMul r).Defined μ ↔ E.Defined μ ∧ r.Defined μ := by
  rw [testExpMul, RatForm.defined_mul, defined_exp_iff h, RatForm.defined_pow E.clearing_pos.ne']

/-- The value of the residual of `0 < E`. -/
theorem eval_testPos (h : E.Defined μ) :
    E.testPos.eval μ = Real.exp (-(E.clearing * E.eval μ)) := by
  rw [testPos, eval_exp (defined_neg.2 h), clearing_neg, eval_neg, mul_neg]

/-- The value of the residual of a bounded error. -/
theorem eval_testBounded (h : E.Defined μ) :
    E.testBounded.eval μ =
      Real.exp (E.clearing * E.eval μ) - Real.exp (-(E.clearing * E.eval μ)) := by
  rw [testBounded, RatForm.eval_sub h.exp (defined_neg.2 h).exp, eval_exp h,
    eval_exp (defined_neg.2 h), clearing_neg, eval_neg, mul_neg]

/-- The value of the residual `(e^E r) ^ k`. -/
theorem eval_testExpMul (h : E.Defined μ) :
    (E.testExpMul r).eval μ = (Real.exp (E.eval μ) * r.eval μ) ^ E.clearing := by
  rw [testExpMul, RatForm.eval_mul, RatForm.eval_pow, eval_exp h, Real.exp_natCast_mul, mul_pow]

/-- **A strict comparison.** If the residual of `0 < E` has absolute value less than `1`, then
`0 < E`. -/
theorem eval_pos_of_abs_testPos_lt_one (h : E.Defined μ) (hlt : |E.testPos.eval μ| < 1) :
    0 < E.eval μ := by
  rw [eval_testPos h, Real.abs_exp, Real.exp_lt_one_iff, neg_lt_zero] at hlt
  exact pos_of_mul_pos_right hlt (Nat.cast_nonneg _)

/-- **A bounded error.** If the residual `e^{k E} - e^{-k E}` has absolute value less than `1`, then
`|E| < 1`. -/
theorem abs_eval_lt_one_of_abs_testBounded_lt_one (h : E.Defined μ)
    (hlt : |E.testBounded.eval μ| < 1) : |E.eval μ| < 1 := by
  have hk : (1 : ℝ) ≤ E.clearing := by exact_mod_cast E.clearing_pos
  rw [eval_testBounded h] at hlt
  have key : ∀ x : ℝ, |Real.exp x - Real.exp (-x)| < 1 → |x| < 1 := fun x hx => by
    have h₁ : 2 * |x| ≤ |Real.exp x - Real.exp (-x)| := by
      rw [show Real.exp x - Real.exp (-x) = 2 * Real.sinh x by rw [Real.sinh_eq]; ring, abs_mul,
        abs_two, Real.abs_sinh]
      exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.2 (abs_nonneg x)) zero_le_two
    linarith [abs_nonneg x]
  replace key := key _ hlt
  rw [abs_mul, Nat.abs_cast] at key
  exact (le_mul_of_one_le_left (abs_nonneg _) hk).trans_lt key

/-- **A small signed quantity.** If the residual `(e^E r) ^ k` has absolute value less than `1`,
then `|r| < e^{-E}`. -/
theorem abs_eval_lt_exp_of_abs_testExpMul_lt_one (h : E.Defined μ)
    (hlt : |(E.testExpMul r).eval μ| < 1) : |r.eval μ| < Real.exp (-E.eval μ) := by
  rw [eval_testExpMul h, abs_pow, pow_lt_one_iff_of_nonneg (abs_nonneg _) E.clearing_pos.ne',
    abs_mul, Real.abs_exp] at hlt
  rwa [Real.exp_neg, ← one_div, lt_div_iff₀' (Real.exp_pos _)]

/-- A test that contains the residual of `0 < E` accepts only points with `0 < E`. -/
theorem _root_.Percolation.Accepts.eval_pos {L : List (RatForm V)} (h : Accepts L μ)
    (hE : E.ArgsNonneg μ) (hL : E.testPos ∈ L) : E.Defined μ ∧ 0 < E.eval μ :=
  have hd := (defined_testPos hE).1 (h.defined hL)
  ⟨hd, eval_pos_of_abs_testPos_lt_one hd (h.abs_eval_lt_one hL)⟩

/-- A test that contains the residual of a bounded error `E` accepts only points with `|E| < 1`. -/
theorem _root_.Percolation.Accepts.abs_logForm_lt_one {L : List (RatForm V)} (h : Accepts L μ)
    (hE : E.ArgsNonneg μ) (hL : E.testBounded ∈ L) : E.Defined μ ∧ |E.eval μ| < 1 :=
  have hd := (defined_testBounded hE).1 (h.defined hL)
  ⟨hd, abs_eval_lt_one_of_abs_testBounded_lt_one hd (h.abs_eval_lt_one hL)⟩

/-- A test that contains the residual `(e^E r) ^ k` accepts only points with `|r| < e^{-E}`. -/
theorem _root_.Percolation.Accepts.abs_eval_lt_exp {L : List (RatForm V)} (h : Accepts L μ)
    (hE : E.ArgsNonneg μ) (hL : E.testExpMul r ∈ L) :
    E.Defined μ ∧ r.Defined μ ∧ |r.eval μ| < Real.exp (-E.eval μ) :=
  have hd := (defined_testExpMul hE).1 (h.defined hL)
  ⟨hd.1, hd.2, abs_eval_lt_exp_of_abs_testExpMul_lt_one hd.1 (h.abs_eval_lt_one hL)⟩

section Vanishes

variable {ι : Type*} {l : Filter ι} {ν : ι → V → ℝ}

/-- The residual of `0 < E` vanishes if `E` tends to infinity. -/
theorem vanishes_testPos (h : ∀ᶠ i in l, E.Defined (ν i))
    (hE : Tendsto (fun i => E.eval (ν i)) l atTop) : E.testPos.Vanishes l ν := by
  have hk : (0 : ℝ) < E.clearing := by exact_mod_cast E.clearing_pos
  exact ⟨h.mono fun i hi => (defined_neg.2 hi).exp,
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hE.const_mul_atTop hk)).congr'
      (h.mono fun i hi => (eval_testPos hi).symm)⟩

/-- The residual of a bounded error vanishes if the error tends to `0`. -/
theorem vanishes_testBounded (h : ∀ᶠ i in l, E.Defined (ν i))
    (hE : Tendsto (fun i => E.eval (ν i)) l (𝓝 0)) : E.testBounded.Vanishes l ν := by
  have h₁ : Tendsto (fun i => (E.clearing : ℝ) * E.eval (ν i)) l (𝓝 0) := by
    simpa using hE.const_mul (E.clearing : ℝ)
  have h₂ : Continuous fun x : ℝ => Real.exp x - Real.exp (-x) := by fun_prop
  have h₃ := (h₂.tendsto 0).comp h₁
  rw [neg_zero, sub_self] at h₃
  exact ⟨h.mono fun i hi => RatForm.defined_sub.2 ⟨hi.exp, (defined_neg.2 hi).exp⟩,
    h₃.congr' (h.mono fun i hi => (eval_testBounded hi).symm)⟩

/-- The residual `(e^E r) ^ k` vanishes if `r` is eventually defined and `e^E r` tends to `0`. -/
theorem vanishes_testExpMul (h : ∀ᶠ i in l, E.Defined (ν i)) (hr : ∀ᶠ i in l, r.Defined (ν i))
    (hE : Tendsto (fun i => Real.exp (E.eval (ν i)) * r.eval (ν i)) l (𝓝 0)) :
    (E.testExpMul r).Vanishes l ν := by
  have h₁ := hE.pow E.clearing
  rw [zero_pow E.clearing_pos.ne'] at h₁
  exact ⟨(h.and hr).mono fun i hi => RatForm.defined_mul.2 ⟨hi.1.exp, hi.2.pow _⟩,
    h₁.congr' (h.mono fun i hi => (eval_testExpMul hi).symm)⟩

end Vanishes

end Tests

/-! ### Degrees, variables and computability -/

section Degree

variable {E : LogForm V} {r : RatForm V} {k w s : ℕ}

/-- The degree of the residual of `0 < E` is at most `E.degreeBound`. -/
theorem degree_testPos_le_degreeBound (E : LogForm V) : E.testPos.degree ≤ E.degreeBound := by
  refine (degree_exp_le_degreeBound _).trans_eq ?_
  rw [degreeBound, degreeBound, clearing_neg, weight_neg, size_neg]

end Degree

section UsesOnly

variable {S : Set V} {E : LogForm V} {r : RatForm V}

/-- The variables of the residual of `0 < E`. -/
theorem UsesOnly.testPos (hE : E.UsesOnly S) : E.testPos.UsesOnly S :=
  hE.neg.exp

/-- The variables of the residual of a bounded error. -/
theorem UsesOnly.testBounded (hE : E.UsesOnly S) : E.testBounded.UsesOnly S :=
  hE.exp.sub hE.neg.exp

/-- The variables of the residual `(e^E r) ^ k`. -/
theorem UsesOnly.testExpMul (hE : E.UsesOnly S) (hr : r.UsesOnly S) :
    (E.testExpMul r).UsesOnly S :=
  hE.exp.mul (hr.pow _)

end UsesOnly

section Primrec

variable [Primcodable V] {α : Type*} [Primcodable α] {E : α → LogForm V}

/-- `testPos` is primitive recursive. -/
@[fun_prop]
theorem primrec_testPos (hE : Primrec E) : Primrec fun x => (E x).testPos := by
  unfold testPos
  primrec

/-- `testBounded` is primitive recursive. -/
@[fun_prop]
theorem primrec_testBounded (hE : Primrec E) : Primrec fun x => (E x).testBounded := by
  unfold testBounded
  primrec

/-- `testExpMul` is primitive recursive. -/
@[fun_prop]
theorem primrec_testExpMul {r : α → RatForm V} (hE : Primrec E) (hr : Primrec r) :
    Primrec fun x => (E x).testExpMul (r x) := by
  unfold testExpMul
  primrec

end Primrec

end LogForm

end Percolation
