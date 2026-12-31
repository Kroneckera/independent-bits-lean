/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The expansion in rare bits

The mean of a function `f` of independent bits is a polynomial in the biases that has degree at most
one in each of them. Its coefficients are given by inclusion and exclusion
(`bernExp_eq_sum_rareCoeff_mul_prod`):
`E f = ∑ A, rareCoeff f A * ∏ e ∈ A, p e` with
`rareCoeff f A = ∑ O ⊆ A, (-1) ^ |A \ O| * f (1_O)`, where `1_O` is the word `onesPoint O` with the
set `O` of ones. If all bits are rarely one, the smallest sets with a nonzero coefficient dominate.

* `abs_rareCoeff_le`: `|rareCoeff f A| ≤ 2 ^ |A| * M` if `|f| ≤ M`.
* `rareCoeff_eq_zero_of_superfluous`: the coefficient of `A` vanishes if some `e ∈ A` is
  *superfluous* in `A`: adding `e` to a set of ones inside `A` never changes the value of `f`.
* `rareCoeff_eq_of_forall_ssubset`: if `f` vanishes at all proper subsets of `A`, the coefficient of
  `A` is the value of `f` at `A`.

No condition on the biases is needed: the expansion is an identity of polynomials.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [DecidableEq ι]

/-- The coefficient of `∏ e ∈ A, p e` in the mean of `f`:
`∑ O ⊆ A, (-1) ^ |A \ O| * f (1_O)`. -/
def rareCoeff (f : (ι → Bool) → ℝ) (A : Finset ι) : ℝ :=
  ∑ O ∈ A.powerset, (-1) ^ #(A \ O) * f (onesPoint O)

/-- Unfolding of `rareCoeff`. -/
theorem rareCoeff_def (f : (ι → Bool) → ℝ) (A : Finset ι) :
    rareCoeff f A = ∑ O ∈ A.powerset, (-1) ^ #(A \ O) * f (onesPoint O) :=
  rfl

/-- **Expansion in rare bits**: the mean of `f` is the sum over the sets `A` of bits of
`rareCoeff f A` times the product of the biases in `A`. -/
theorem bernExp_eq_sum_rareCoeff_mul_prod [Fintype ι] (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernExp p f = ∑ A, rareCoeff f A * ∏ e ∈ A, p e := by
  rw [bernExp, ← (openSetEquiv ι).symm.sum_comp]
  simp only [openSetEquiv_symm_apply, bernWeight_eq_sum_superset, openSetEquiv_onesPoint,
    rareCoeff, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter, filter_subset_univ]
  exact sum_congr rfl fun O _ => by ring

/-- The coefficient of `A` is at most `2 ^ |A|` times a bound of the function. -/
theorem abs_rareCoeff_le {f : (ι → Bool) → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (A : Finset ι) :
    |rareCoeff f A| ≤ 2 ^ #A * M := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M fun O _ => ?_).trans_eq ?_)
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hf _
  · rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Superfluous bits**: if adding `e ∈ A` to a set of ones inside `A` never changes the value of
`f`, then the coefficient of `A` is zero. -/
theorem rareCoeff_eq_zero_of_superfluous {f : (ι → Bool) → ℝ} {A : Finset ι} {e : ι} (he : e ∈ A)
    (h : ∀ O ⊆ A.erase e, f (onesPoint (insert e O)) = f (onesPoint O)) : rareCoeff f A = 0 := by
  obtain ⟨B, hB, rfl⟩ : ∃ B, e ∉ B ∧ insert e B = A := ⟨A.erase e, by simp, insert_erase he⟩
  rw [erase_insert hB] at h
  rw [rareCoeff, sum_powerset_insert hB, ← sum_add_distrib]
  refine sum_eq_zero fun O hO => ?_
  have hO' := mem_powerset.1 hO
  have heO : e ∉ O := fun h => hB (hO' h)
  rw [h O hO', insert_sdiff_insert, sdiff_insert_of_notMem hB, insert_sdiff_of_notMem _ heO,
    card_insert_of_notMem fun h => hB (mem_sdiff.1 h).1, pow_succ]
  ring

/-- If `f` vanishes at the proper subsets of `A`, then the coefficient of `A` is the value of `f`
at `A`. -/
theorem rareCoeff_eq_of_forall_ssubset {f : (ι → Bool) → ℝ} {A : Finset ι}
    (h : ∀ O ⊂ A, f (onesPoint O) = 0) : rareCoeff f A = f (onesPoint A) := by
  rw [rareCoeff, sum_eq_single_of_mem A (mem_powerset_self A) fun O hO hne => by
    rw [h O (ssubset_of_subset_of_ne (mem_powerset.1 hO) hne), mul_zero]]
  simp

end BernoulliCube
