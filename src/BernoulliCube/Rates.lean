/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bernoulli products parametrized by rates

See `GUIDE.md`, section 7.

Let the coordinate `i` of the Boolean cube be `1` with probability `1 - exp (-r i)`: this is the
state at time `1` of a coordinate that opens at rate `r i` and never closes. In the rates, the
derivative of an expectation is again an expectation, of a function that does not depend on the
rates. So the formula can be iterated, and gives derivatives of all orders.

* `BernoulliCube.rateBias r`: the biases `1 - exp (-r i)`; `rateBias_neg_log` recovers every vector
  of biases below `1`.
* `hasDerivAt_bernExp_rateBias`: along a differentiable path of rates, the derivative of `E H` is
  the expectation of `∑ i, r' i * (H (x with xᵢ = 1) - H x)`.
* `bernProb_rateBias_forall_mem_false`: all coordinates of `J` are `0` with probability
  `exp (-∑ i ∈ J, r i)`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-! ### Rates -/

/-- The biases `1 - exp (-r i)` of independent coordinates that open at the rates `r i`, at
time `1`. -/
noncomputable def rateBias (r : ι → ℝ) (i : ι) : ℝ :=
  1 - Real.exp (-r i)

/-- Unfolding of `BernoulliCube.rateBias`. -/
theorem rateBias_apply (r : ι → ℝ) (i : ι) : rateBias r i = 1 - Real.exp (-r i) :=
  rfl

/-- A coordinate of rate `r i` is `0` with probability `exp (-r i)`. -/
@[simp]
theorem one_sub_rateBias (r : ι → ℝ) (i : ι) : 1 - rateBias r i = Real.exp (-r i) :=
  sub_sub_cancel _ _

/-- A coordinate of rate zero has the bias zero. -/
theorem rateBias_eq_zero {r : ι → ℝ} {i : ι} (h : r i = 0) : rateBias r i = 0 := by
  rw [rateBias, h, neg_zero, Real.exp_zero, sub_self]

/-- Nonnegative rates give biases in `[0, 1]`. -/
theorem isBias_rateBias {r : ι → ℝ} (hr : 0 ≤ r) : IsBias (rateBias r) := fun i =>
  ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (hr i))),
    sub_le_self _ (Real.exp_pos _).le⟩

/-- Every vector of biases below `1` is given by the rates `-log (1 - p i)`. -/
theorem rateBias_neg_log {p : ι → ℝ} (hp : ∀ i, p i < 1) :
    rateBias (fun i => -Real.log (1 - p i)) = p := by
  funext i
  rw [rateBias, neg_neg, Real.exp_log (sub_pos.2 (hp i)), sub_sub_cancel]

variable [Fintype ι] [DecidableEq ι]

/-- **The derivative of an expectation in the rates**: it is the expectation of the increments
`H (x with xᵢ = 1) - H x`, each times the derivative of the rate of `i`. -/
theorem hasDerivAt_bernExp_rateBias {r : ℝ → ι → ℝ} {r' : ι → ℝ} {t : ℝ}
    (hr : ∀ i, HasDerivAt (fun s => r s i) (r' i) t) (H : (ι → Bool) → ℝ) :
    HasDerivAt (fun s => bernExp (rateBias (r s)) H)
      (bernExp (rateBias (r t)) fun x => ∑ i, r' i * (H (Function.update x i true) - H x)) t := by
  have hb : ∀ i, HasDerivAt (fun s => rateBias (r s) i) (r' i * Real.exp (-r t i)) t := fun i =>
    ((hr i).fun_neg.exp.const_sub 1).congr_deriv (by ring)
  refine (hasDerivAt_bernExp hb H).congr_deriv ?_
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [bernExp_const_mul, bernExp_sub, bernExp_split _ H i, influence_eq_sub, ← one_sub_rateBias]
  ring

/-- All coordinates of `J` are `0` with probability `exp (-∑ i ∈ J, r i)`. -/
theorem bernProb_rateBias_forall_mem_false (r : ι → ℝ) (J : Finset ι) :
    bernProb (rateBias r) {x | ∀ i ∈ J, x i = false} = Real.exp (-∑ i ∈ J, r i) := by
  simp only [bernProb_forall_mem_false, one_sub_rateBias, ← Real.exp_sum, sum_neg_distrib]

end BernoulliCube
