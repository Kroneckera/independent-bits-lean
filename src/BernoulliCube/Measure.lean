/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# The Bernoulli product as a measure

For success probabilities `p : ι → unitInterval`, the weights `bernWeight p` are the point masses
of the product measure `Measure.pi` of Mathlib's Bernoulli measures `Ber(true, false, p i)` on
`Bool`. Hence `bernExp p f` is the integral of `f` (`bernExp_eq_integral`) and `bernProb p A` is
the measure of `A` (`bernProb_eq_measureReal`). See `GUIDE.md`, section 9.
-/

@[expose] public section

namespace BernoulliCube

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `bernExp` is the integral against the product of the Bernoulli measures. -/
theorem bernExp_eq_integral (p : ι → unitInterval) (f : (ι → Bool) → ℝ) :
    bernExp (fun i => (p i : ℝ)) f = ∫ x, f x ∂Measure.pi fun i => Ber(true, false, p i) := by
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, Measure.real, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  refine congrArg (· * f x) (Finset.prod_congr rfl fun i _ => ?_)
  change _ = (Ber(true, false, p i)).real {x i}
  cases x i <;> simp

/-- `bernProb` is the product of the Bernoulli measures. -/
theorem bernProb_eq_measureReal (p : ι → unitInterval) (A : Set (ι → Bool)) :
    bernProb (fun i => (p i : ℝ)) A = (Measure.pi fun i => Ber(true, false, p i)).real A := by
  rw [bernProb_def, bernExp_eq_integral, integral_indicator_one A.toFinite.measurableSet]

end BernoulliCube
