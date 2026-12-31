/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Analysis.Bessel

/-!
# Bessel's inequality for the Walsh characters of the Boolean cube

On the cube `Fin n → Bool` the Walsh character of a set `S` of coordinates is the product
`χ_S(ω) = ∏_{i ∈ S} ξᵢ(ω)` of the signs `ξᵢ(ω) = 1` if `ω i = true` and `-1` otherwise (`walsh`,
`walsh_singleton`). See `GUIDE.md`, section 11.

Distinct characters are orthogonal on the cube, each of square sum `2ⁿ` (`sum_walsh_mul_walsh`);
in particular `χ_S` sums to `0` unless `S = ∅` (`sum_walsh`). For an orthogonal family of
functions of equal square sums `c > 0` and any function `g`, the squared inner products with `g`
add up to at most `c ∑ g²` (`sum_sq_sum_mul_le_of_orthogonal`, Bessel's inequality, from
Mathlib's `Orthonormal.sum_inner_products_le` in `EuclideanSpace`). Hence under the uniform
average the squared Fourier coefficients `E[g χ_S]²` of `g` over any family of distinct sets add
up to at most `E[g²]` (`sum_sq_walshCoeff_le`).
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {n : ℕ}

/-- The Walsh character `χ_S(ω) = ∏_{i ∈ S} ξᵢ(ω)` of a set `S` of coordinates of the Boolean
cube, where `ξᵢ(ω) = 1` if `ω i` and `-1` otherwise; `ξᵢ = χ_{i}` is the sign of the bit `i`. -/
def walsh (S : Finset (Fin n)) (ω : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if ω i then 1 else -1

/-- The Walsh character of the empty set is the constant `1`. -/
theorem walsh_empty (ω : Fin n → Bool) : walsh ∅ ω = 1 :=
  prod_empty

/-- The Walsh character of a singleton is the sign of the bit. -/
theorem walsh_singleton (i : Fin n) (ω : Fin n → Bool) :
    walsh {i} ω = if ω i then 1 else -1 :=
  prod_singleton _ _

/-- The Walsh character of a pair is the product of the two signs. -/
theorem walsh_pair {i j : Fin n} (h : i ≠ j) (ω : Fin n → Bool) :
    walsh {i, j} ω = walsh {i} ω * walsh {j} ω := by
  simp only [walsh, prod_pair h, prod_singleton]

/-- **Orthogonality of the Walsh characters**: `∑_ω χ_S(ω) χ_T(ω)` is `2ⁿ` if `S = T` and `0`
otherwise. -/
theorem sum_walsh_mul_walsh (S T : Finset (Fin n)) :
    ∑ ω, walsh S ω * walsh T ω = if S = T then 2 ^ n else 0 := by
  let e : Fin n → Bool → ℝ := fun i b =>
    (if i ∈ S then (if b then 1 else -1) else 1) * (if i ∈ T then (if b then 1 else -1) else 1)
  have he : ∀ i, ∑ b, e i b = if i ∈ S ↔ i ∈ T then 2 else 0 := fun i => by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> norm_num [e, hs, ht, Fintype.sum_bool]
  calc ∑ ω, walsh S ω * walsh T ω = ∏ i, ∑ b, e i b := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun ω _ => ?_
        simp only [walsh, e, prod_mul_distrib, prod_ite_mem, univ_inter]
    _ = if S = T then 2 ^ n else 0 := by
        rw [prod_congr rfl fun i _ => he i]
        split_ifs with hST
        · simp [hST]
        · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
            by_contra h
            exact hST (ext fun i => by_contra fun hi => h ⟨i, hi⟩)
          exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The sum of a Walsh character over the cube: `2ⁿ` for the empty set, `0` otherwise. -/
theorem sum_walsh (S : Finset (Fin n)) :
    ∑ ω, walsh S ω = if S = ∅ then 2 ^ n else 0 := by
  simpa only [walsh_empty, mul_one] using sum_walsh_mul_walsh S ∅

/-- **Bessel's inequality for Walsh characters** under the uniform average: for a family of
distinct sets `φ a` (`a ∈ s`), the squared coefficients `E[g χ_{φ a}]²` add up to at most
`E[g²]`. -/
theorem sum_sq_walshCoeff_le {ι : Type*} (s : Finset ι) (φ : ι → Finset (Fin n))
    (hφ : Set.InjOn φ s) (g : (Fin n → Bool) → ℝ) :
    ∑ a ∈ s, ((∑ ω, g ω * walsh (φ a) ω) / 2 ^ n) ^ 2 ≤ (∑ ω, g ω ^ 2) / 2 ^ n := by
  classical
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hB := sum_sq_sum_mul_le_of_orthogonal s (fun a => walsh (φ a)) h2
    (fun a ha b hb => by
      rw [sum_walsh_mul_walsh]
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left (congrArg φ hab)]
      · rw [ite_eq_right hab, ite_eq_right fun h => hab (hφ ha hb h)]) g
  simp_rw [div_pow]
  rw [← sum_div, div_le_div_iff₀ (by positivity) h2]
  calc (∑ a ∈ s, (∑ ω, g ω * walsh (φ a) ω) ^ 2) * 2 ^ n
      ≤ (2 ^ n * ∑ ω, g ω ^ 2) * 2 ^ n := by gcongr
    _ = (∑ ω, g ω ^ 2) * (2 ^ n) ^ 2 := by ring

end BernoulliCube
