/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Algebra
public import Percolation.Law.Probability.Defs

/-!
# Traces and joins of laws of partitions

Outline: `GUIDE.md` §3.3 (join and trace).

For a law `μ` on the partitions of a finite set `T` of terminals and a map `f : T' → T`, the
trace `lawComap f μ` is the law on the partitions of `T'`. The probability of an event under a trace
is the probability of its preimage, and the join of two laws (`lawJoin`) is multiplicative on
distribution functions and on isolation probabilities.

* Under the trace of a law along `f` the probability of an event is the probability of its preimage
  (`lawProb_lawComap`). The distribution function `π ↦ lawProb μ (Set.Iic π)` is multiplicative
  under joins (`lawProb_Iic_lawJoin`).
* The terminal `i` is isolated exactly when the partition lies below `alone i`
  (`isolProb_eq_lawProb_Iic`), so the probability that `i` is isolated is multiplicative under joins
  as well (`isolProb_lawJoin`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T T' : Type*}
variable [Finite T]

/-! ### Traces and joins -/

/-- The probability of an event under the trace of a law along `f` is the probability of its
preimage. -/
theorem lawProb_lawComap [Finite T'] (f : T' → T) (μ : Setoid T → ℝ) (A : Set (Setoid T')) :
    lawProb (lawComap f μ) A = lawProb μ {π | π.comap f ∈ A} := by
  rw [lawProb_eq_sum_mul, lawProb_eq_sum_mul, sum_lawComap_mul]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : σ.comap f ∈ A <;> simp [h]

/-- The mass of a partition under a trace is the probability of its preimage. -/
theorem lawComap_apply_eq_lawProb (f : T' → T) (μ : Setoid T → ℝ) (σ : Setoid T') :
    lawComap f μ σ = lawProb μ {π | π.comap f = σ} := by
  rw [lawComap_apply, lawProb_def]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : π.comap f = σ <;> simp [h]

/-- **The distribution function of a join is the product of the distribution functions.** -/
theorem lawProb_Iic_lawJoin (μ ν : Setoid T → ℝ) (π : Setoid T) :
    lawProb (lawJoin μ ν) (Set.Iic π) = lawProb μ (Set.Iic π) * lawProb ν (Set.Iic π) := by
  classical
  simp only [lawProb_eq_sum_mul, sum_lawJoin_mul, sum_mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  by_cases hσ : σ ≤ π <;> by_cases hτ : τ ≤ π <;> simp [hσ, hτ]

/-- The mass of the finest partition of a join is the product of the masses. -/
theorem lawJoin_apply_bot (μ ν : Setoid T → ℝ) : lawJoin μ ν ⊥ = μ ⊥ * ν ⊥ := by
  simpa only [Set.Iic_bot, lawProb_singleton] using lawProb_Iic_lawJoin μ ν ⊥

/-- The total mass of a join is the product of the total masses. -/
theorem sum_lawJoin (μ ν : Setoid T → ℝ) : ∑ π, lawJoin μ ν π = (∑ π, μ π) * ∑ π, ν π := by
  simpa only [Pi.one_apply, mul_one, sum_mul_sum] using sum_lawJoin_mul μ ν 1

/-- The terminal `i` is isolated exactly when the partition lies below `alone i`. -/
theorem isolProb_eq_lawProb_Iic (μ : Setoid T → ℝ) (i : T) :
    isolProb μ i = lawProb μ (Set.Iic (alone i)) := by
  refine congrArg (lawProb μ) (Set.ext fun π => ⟨fun h x y hxy => ?_, fun h j hij => ?_⟩)
  · by_cases hx : x = i
    · subst hx
      exact .inl (h y hxy).symm
    by_cases hy : y = i
    · subst hy
      exact .inl (h x (π.symm' hxy))
    exact .inr ⟨hx, hy⟩
  · exact ((alone_rel.1 (h hij)).elim Eq.symm fun h' => absurd rfl h'.1)

/-- **Isolation in a join**: a terminal is isolated in `σ ⊔ τ` exactly when it is isolated in `σ`
and in `τ`. -/
theorem isolProb_lawJoin (μ ν : Setoid T → ℝ) (i : T) :
    isolProb (lawJoin μ ν) i = isolProb μ i * isolProb ν i := by
  simp only [isolProb_eq_lawProb_Iic, lawProb_Iic_lawJoin]

end Percolation
