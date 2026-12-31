/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Basic
public import Percolation.Tools.Renewal.FourierInversion

/-!
# Gaussian integrals with polynomial factors

Outline: `GUIDE.md` §12.14a.

The estimates of the Gaussian expansion have one form: a function dominated by `K e ^ (-b |u| ^ 2)`
on a measurable set has an integral of size `K` times a power of a simple number. Polynomial factors
and the restriction to `|u| ≥ R` are absorbed beforehand, pointwise, by half of the exponent.

* `Percolation.Expansion.euclidSq`: the square `∑ i, u i ^ 2` of the Euclidean norm.
* `Percolation.Expansion.integral_eq_zero_of_odd`: the integral of an odd function vanishes.
* `Percolation.Expansion.one_add_pow_mul_exp_neg_le`,
  `Percolation.Expansion.exp_neg_mul_le_of_sq_le`: absorption of a power of `1 + x`, and of the
  condition `R ^ 2 ≤ x`.
* `Percolation.Expansion.inv_two_pi_pow_mul_norm_setIntegral_le`: the bound of a dominated integral.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Nat

namespace Percolation.Expansion

variable {m : ℕ}

/-! ### The square of the Euclidean norm -/

/-- The square `∑ i, u i ^ 2` of the Euclidean norm on `Fin m → ℝ`. -/
def euclidSq (u : Fin m → ℝ) : ℝ := ∑ i, u i ^ 2

/-- The square of the Euclidean norm is nonnegative. -/
theorem euclidSq_nonneg (u : Fin m → ℝ) : 0 ≤ euclidSq u :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The square of the Euclidean norm is even. -/
theorem euclidSq_neg (u : Fin m → ℝ) : euclidSq (-u) = euclidSq u := by
  simp [euclidSq]

/-- The square of the Euclidean norm is homogeneous of degree two. -/
theorem euclidSq_smul (c : ℝ) (u : Fin m → ℝ) : euclidSq (c • u) = c ^ 2 * euclidSq u := by
  simp [euclidSq, mul_pow, mul_sum]

/-- The square of the Euclidean norm is continuous. -/
@[fun_prop]
theorem continuous_euclidSq : Continuous (euclidSq (m := m)) := by
  unfold euclidSq
  fun_prop

/-- The maximum norm of a real vector, seen as a complex one, is at most its Euclidean norm. -/
theorem norm_ofReal_le_sqrt_euclidSq (u : Fin m → ℝ) :
    ‖fun i => (u i : ℂ)‖ ≤ √(euclidSq u) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

/-- The norm of a complex multiple of a real vector. -/
theorem norm_mul_ofReal_le (w : ℂ) (u : Fin m → ℝ) :
    ‖fun i => w * (u i : ℂ)‖ ≤ ‖w‖ * √(euclidSq u) := by
  change ‖w • fun i => (u i : ℂ)‖ ≤ _
  rw [norm_smul]
  gcongr
  exact norm_ofReal_le_sqrt_euclidSq u

/-- A complex multiple of a real vector lies in the ball of radius `r` if its factor is less than
`r / (1 + |u|)`. -/
theorem mul_ofReal_mem_ball {r : ℝ} {u : Fin m → ℝ} {w : ℂ} (hw : ‖w‖ < r / (1 + √(euclidSq u))) :
    (fun i => w * (u i : ℂ)) ∈ Metric.ball (0 : Fin m → ℂ) r := by
  rw [lt_div_iff₀ (by positivity)] at hw
  rw [mem_ball_zero_iff]
  refine (norm_mul_ofReal_le w u).trans_lt (lt_of_le_of_lt ?_ hw)
  gcongr
  linarith

/-! ### Pointwise estimates -/

/-- The elementary inequality `(1 + √x) ^ 2 ≤ 2 (1 + x)`. -/
theorem one_add_sqrt_sq_le {x : ℝ} (hx : 0 ≤ x) : (1 + √x) ^ 2 ≤ 2 * (1 + x) := by
  nlinarith [sq_nonneg (1 - √x), Real.sq_sqrt hx]

/-- Half of the exponent absorbs a power of `x`. -/
theorem pow_mul_exp_neg_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-(b * x)) ≤ k ! * (2 / b) ^ k * Real.exp (-(b / 2 * x)) := by
  have h : (b / 2 * x) ^ k ≤ k ! * Real.exp (b / 2 * x) := by
    rw [← div_le_iff₀' (by positivity)]
    exact Real.pow_div_factorial_le_exp _ (by positivity) k
  have hsplit : Real.exp (-(b * x)) = Real.exp (-(b / 2 * x)) * Real.exp (-(b / 2 * x)) := by
    rw [← Real.exp_add]
    ring_nf
  calc x ^ k * Real.exp (-(b * x))
      = (2 / b) ^ k * (b / 2 * x) ^ k * Real.exp (-(b / 2 * x)) * Real.exp (-(b / 2 * x)) := by
        rw [hsplit, ← mul_pow, ← mul_assoc]
        congr 3
        field_simp
    _ ≤ (2 / b) ^ k * (k ! * Real.exp (b / 2 * x)) * Real.exp (-(b / 2 * x)) *
          Real.exp (-(b / 2 * x)) := by gcongr
    _ = k ! * (2 / b) ^ k * Real.exp (-(b / 2 * x)) := by
        rw [Real.exp_neg]
        field_simp

/-- Half of the exponent absorbs a power of `1 + x`. -/
theorem one_add_pow_mul_exp_neg_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k * Real.exp (-(b * x)) ≤
      2 ^ k * (1 + k ! * (2 / b) ^ k) * Real.exp (-(b / 2 * x)) := by
  have hpow : (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
    refine (add_pow_le zero_le_one hx k).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · exact Nat.sub_le k 1
  have hexp : Real.exp (-(b * x)) ≤ Real.exp (-(b / 2 * x)) := by
    gcongr
    linarith
  calc (1 + x) ^ k * Real.exp (-(b * x))
      ≤ 2 ^ k * (1 + x ^ k) * Real.exp (-(b * x)) := by gcongr
    _ = 2 ^ k * (Real.exp (-(b * x)) + x ^ k * Real.exp (-(b * x))) := by ring
    _ ≤ 2 ^ k * (Real.exp (-(b / 2 * x)) + k ! * (2 / b) ^ k * Real.exp (-(b / 2 * x))) := by
        have := pow_mul_exp_neg_le hb hx k
        gcongr
    _ = 2 ^ k * (1 + k ! * (2 / b) ^ k) * Real.exp (-(b / 2 * x)) := by ring

/-- For `R ^ 2 ≤ x`, half of the exponent gives the factor `R ^ (-4)`. -/
theorem exp_neg_mul_le_of_sq_le {b x R : ℝ} (hb : 0 < b) (hR : 0 < R) (hx : R ^ 2 ≤ x) :
    Real.exp (-(b * x)) ≤ 2 * (2 / b) ^ 2 / R ^ 4 * Real.exp (-(b / 2 * x)) := by
  have h4 : R ^ 4 ≤ x ^ 2 := by
    calc R ^ 4 = (R ^ 2) ^ 2 := by ring
      _ ≤ x ^ 2 := by gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  calc R ^ 4 * Real.exp (-(b * x)) ≤ x ^ 2 * Real.exp (-(b * x)) := by gcongr
    _ ≤ 2 * (2 / b) ^ 2 * Real.exp (-(b / 2 * x)) := by
        simpa using pow_mul_exp_neg_le hb ((sq_nonneg R).trans hx) 2

/-! ### Integrals -/

/-- The integral of an odd function on `Fin m → ℝ` vanishes. -/
theorem integral_eq_zero_of_odd {f : (Fin m → ℝ) → ℂ} (hodd : ∀ u, f (-u) = -f u) :
    ∫ u : Fin m → ℝ, f u = 0 := by
  have h := integral_neg_eq_self f volume
  simp_rw [hodd, integral_neg] at h
  exact self_eq_neg.1 h.symm

/-- The Gaussian `exp (-b |u| ^ 2)` is integrable for `b > 0`. -/
theorem integrable_exp_neg_mul_euclidSq {b : ℝ} (hb : 0 < b) :
    Integrable fun u : Fin m → ℝ => Real.exp (-(b * euclidSq u)) :=
  Percolation.Renewal.integrable_exp_neg_mul_sum_sq hb

/-- The integral of the Gaussian `exp (-b |u| ^ 2)`. -/
theorem integral_exp_neg_mul_euclidSq (b : ℝ) :
    ∫ u : Fin m → ℝ, Real.exp (-(b * euclidSq u)) = √(Real.pi / b) ^ m :=
  (Percolation.Renewal.integral_exp_neg_mul_sum_sq (ι := Fin m) b).trans (by rw [Fintype.card_fin])

/-- The Gaussian integral, divided by `(2 π) ^ m`, is at most a simple power. -/
theorem inv_two_pi_pow_mul_sqrt_pow_le {b S : ℝ} (hb : 0 < b) (hS : 1 / (32 * b) + 1 ≤ S) (m : ℕ) :
    ((2 * Real.pi) ^ m)⁻¹ * √(Real.pi / b) ^ m ≤ S ^ m := by
  rw [← inv_pow, ← mul_pow]
  gcongr
  refine le_trans ?_ hS
  rw [inv_mul_le_iff₀ (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hπ := Real.two_le_pi
  have h1 : Real.pi / b ≤ (2 * Real.pi) ^ 2 * (4 * (1 / (32 * b))) := by
    rw [show (2 * Real.pi) ^ 2 * (4 * (1 / (32 * b))) = Real.pi / b * (Real.pi / 2) by
      field_simp; ring]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  refine h1.trans ?_
  rw [mul_pow _ (1 / (32 * b) + 1)]
  gcongr
  linarith [sq_nonneg (1 / (32 * b) - 1)]

/-- **Integral of a function dominated by a Gaussian.** -/
theorem inv_two_pi_pow_mul_norm_setIntegral_le {D : Set (Fin m → ℝ)} (hD : MeasurableSet D)
    {f : (Fin m → ℝ) → ℂ} {K b S : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hS : 1 / (32 * b) + 1 ≤ S)
    (hf : ∀ u ∈ D, ‖f u‖ ≤ K * Real.exp (-(b * euclidSq u))) :
    ((2 * Real.pi) ^ m)⁻¹ * ‖∫ u in D, f u‖ ≤ K * S ^ m := by
  have hint : Integrable fun u : Fin m → ℝ => K * Real.exp (-(b * euclidSq u)) :=
    (integrable_exp_neg_mul_euclidSq hb).const_mul K
  have h : ‖∫ u in D, f u‖ ≤ K * √(Real.pi / b) ^ m := by
    calc ‖∫ u in D, f u‖ ≤ ∫ u in D, K * Real.exp (-(b * euclidSq u)) :=
          norm_integral_le_of_norm_le hint.integrableOn (ae_restrict_of_forall_mem hD hf)
      _ ≤ ∫ u, K * Real.exp (-(b * euclidSq u)) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun u => by positivity)
      _ = K * √(Real.pi / b) ^ m := by
          rw [integral_const_mul, integral_exp_neg_mul_euclidSq]
  calc ((2 * Real.pi) ^ m)⁻¹ * ‖∫ u in D, f u‖
      ≤ ((2 * Real.pi) ^ m)⁻¹ * (K * √(Real.pi / b) ^ m) := by gcongr
    _ = K * (((2 * Real.pi) ^ m)⁻¹ * √(Real.pi / b) ^ m) := by ring
    _ ≤ K * S ^ m := by gcongr; exact inv_two_pi_pow_mul_sqrt_pow_le hb hS m

end Percolation.Expansion
