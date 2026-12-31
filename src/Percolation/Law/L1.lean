/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Tools.Order.LowerSum

/-!
# Total absolute mass of finite signed laws

Joins with a probability law and restriction to a trace are contractions. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

open PosetLaws.Laws

section Mass

variable {Ω : Type*} [Fintype Ω]

/-- The `ℓ¹` norm of a signed mass vector on `Ω`. -/
noncomputable def l1Norm (v : Ω → ℝ) : ℝ :=
  ∑ π : Ω, |v π|

/-- `l1Norm` is nonnegative. -/
theorem l1Norm_nonneg (v : Ω → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `l1Norm` vanishes iff `v = 0`. -/
theorem l1Norm_eq_zero_iff {v : Ω → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  constructor
  · intro h; funext π; exact abs_eq_zero.1 (h π (Finset.mem_univ π))
  · rintro rfl π _; simp

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (u v : Ω → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun π _ => abs_add_le (u π) (v π)

/-- Triangle inequality for `l1Norm (u - v)`. -/
theorem l1Norm_sub_le (u v w : Ω → ℝ) :
    l1Norm (u - w) ≤ l1Norm (u - v) + l1Norm (v - w) := by
  have h : u - w = (u - v) + (v - w) := by ext π; simp
  rw [h]; exact l1Norm_add_le _ _

/-- `l1Norm` of a probability vector is `1`. -/
theorem l1Norm_eq_one_of_nonneg_sum {v : Ω → ℝ} (hnn : ∀ π, 0 ≤ v π)
    (hsum : ∑ π, v π = 1) : l1Norm v = 1 := by
  rw [l1Norm, Finset.sum_congr rfl fun π _ => abs_of_nonneg (hnn π), hsum]

/-- Total absolute mass is twice total variation distance on a difference. -/
theorem l1Norm_sub_eq (μ ν : Ω → ℝ) : l1Norm (μ - ν) = 2 * tvDist μ ν := by
  simp [l1Norm, tvDist, mul_div_cancel₀]

/-- Control the change in event mass by total absolute mass. -/
theorem abs_lawProb_sub_le_l1Norm (μ ν : Ω → ℝ) (E : Set Ω) :
    |lawProb μ E - lawProb ν E| ≤ l1Norm (μ - ν) := by
  rw [l1Norm_sub_eq]
  exact abs_lawProb_sub_le_two_mul_tvDist μ ν E

/-- Each lower sum is bounded by the total absolute mass. -/
theorem abs_lowerSum_le_l1Norm [PartialOrder Ω] (x : Ω) (μ : Ω → ℝ) :
    |lowerSum x μ| ≤ l1Norm μ := by
  classical
  rw [lowerSum_apply, lawProb_def, l1Norm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [Set.indicator_apply]; split_ifs <;> simp

end Mass

variable {V : Type*} [Finite V]

/-- Joining with a probability law `ν` is an `ℓ¹` contraction. -/
theorem l1Norm_lawJoin_le (η : Setoid V → ℝ) {ν : Setoid V → ℝ}
    (hnn : ∀ τ, 0 ≤ ν τ) (hsum : ∑ τ, ν τ = 1) :
    l1Norm (lawJoin η ν) ≤ l1Norm η := by
  calc l1Norm (lawJoin η ν)
      = ∑ π, |∑ σ, ∑ τ, if σ ⊔ τ = π then η σ * ν τ else 0| := rfl
    _ ≤ ∑ π, ∑ σ, ∑ τ, |if σ ⊔ τ = π then η σ * ν τ else 0| :=
        Finset.sum_le_sum fun π _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun σ _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ σ, ∑ τ, ∑ π, if σ ⊔ τ = π then |η σ| * ν τ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun π _ => ?_
        split_ifs <;> simp [abs_mul, abs_of_nonneg (hnn τ)]
    _ = ∑ σ, ∑ τ, |η σ| * ν τ := by
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_ite_eq]; simp
    _ = l1Norm η := by
        simp only [← Finset.mul_sum, hsum, mul_one, l1Norm]

/-- `lawComap` is an `ℓ¹` contraction. -/
theorem l1Norm_lawComap_le {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y) (η : Setoid Y → ℝ) :
    l1Norm (lawComap f η) ≤ l1Norm η := by
  classical
  calc l1Norm (lawComap f η)
      = ∑ π, |∑ σ, if σ.comap f = π then η σ else 0| :=
        Finset.sum_congr rfl fun π _ => by rw [lawComap_apply]
    _ ≤ ∑ π, ∑ σ, if σ.comap f = π then |η σ| else 0 :=
        Finset.sum_le_sum fun π _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun σ _ => by split_ifs <;> simp)
    _ = ∑ σ, ∑ π, if σ.comap f = π then |η σ| else 0 := Finset.sum_comm
    _ = l1Norm η := Finset.sum_congr rfl fun σ _ => by simp

end Percolation
