/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.AlternatingExp
public import Percolation.Tools.Analysis.ExpIntegral
public import Percolation.Tools.Analysis.LaurentIntegral
public import Percolation.Tools.Analysis.MellinTilt

/-!
# Rational quadrature for the unit part of the Mellin integral

The two factors of the Gaussian envelope have separate polynomial bounds. Their product
is integrated by moments of the piecewise weight, keeping the coefficient of `log (1 / h)`
separate. See `GUIDE.md` §11.
-/

@[expose] public section

open Finset MeasureTheory

namespace Real

/-- Rational and logarithmic coefficients for the unit-weight moment of order `m`. -/
def w1MonomialInt (h A₀ A₁ B : ℚ) : ℕ → ℚ × ℚ
  | 0 => (A₀ / h + A₁ * (1 / h - 1) - B, 0)
  | 1 => (A₀ / 2 - B / 2, A₁)
  | m + 2 => (A₀ * h ^ (m + 1) / (m + 3 : ℚ) + A₁ * (1 - h ^ (m + 1)) / (m + 1 : ℚ) -
      B / (m + 3 : ℚ), 0)

private theorem unit_moment_split {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (A₀ A₁ B : ℝ) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * x ^ m =
      A₀ / h ^ 2 * (h ^ (m + 1) / (m + 1 : ℝ)) +
        A₁ * (∫ x in h..1, x ^ m / x ^ 2) - B / (m + 1 : ℝ) := by
  have hi : IntervalIntegrable (fun x => pieceWeight h A₀ A₁ 0 x * x ^ m) volume 0 1 :=
    intervalIntegrable_pieceWeight_mul hh hh₁ (by fun_prop)
  have hk : IntervalIntegrable (fun x => B * x ^ m) volume (0 : ℝ) 1 :=
    ((continuous_id'.pow m).intervalIntegrable _ _).const_mul _
  have hl := hi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (Set.mem_uIcc_of_le hh.le hh₁))
  have hr := hi.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hh.le hh₁)
    Set.right_mem_uIcc)
  have he (x : ℝ) : pieceWeight h A₀ A₁ B x * x ^ m =
      pieceWeight h A₀ A₁ 0 x * x ^ m - B * x ^ m := by
    unfold pieceWeight
    split <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hi hk, ← intervalIntegral.integral_add_adjacent_intervals hl hr]
  have e₀ : (∫ x in (0 : ℝ)..h, pieceWeight h A₀ A₁ 0 x * x ^ m) =
      ∫ x in (0 : ℝ)..h, A₀ / h ^ 2 * x ^ m := by
    refine intervalIntegral.integral_congr_Ioo_of_le hh.le fun x hx => ?_
    rw [pieceWeight_of_lt hx.2, sub_zero]
  have e₁ : (∫ x in h..1, pieceWeight h A₀ A₁ 0 x * x ^ m) =
      ∫ x in h..1, A₁ * (x ^ m / x ^ 2) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hh₁ fun x hx => ?_
    rw [pieceWeight_of_le hx.1.le, sub_zero, div_mul_eq_mul_div, mul_div_assoc]
  rw [e₀, e₁, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero m), sub_zero, one_pow, mul_one_div]

/-- Unit mass of the two-branch weight, for the middle-tilt test in `mellin_likelihood_le`. -/
theorem integral_pieceWeight {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (A₀ A₁ B : ℝ) :
    (∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x) = A₀ / h + A₁ * (1 / h - 1) - B := by
  have he := unit_moment_split hh hh₁ A₀ A₁ B 0
  simp only [pow_zero, mul_one, one_div, integral_inv_sq hh hh₁] at he
  rw [he]
  norm_num
  field_simp

/-- Exact moments, including the exceptional logarithmic moment of degree one. -/
theorem integral_pieceWeight_mul_pow {h A₀ A₁ B : ℚ} (hh : 0 < h) (hh₁ : h ≤ 1) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * x ^ m =
      evalLog (1 / h) (w1MonomialInt h A₀ A₁ B m) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hle : (h : ℝ) ≤ 1 := by exact_mod_cast hh₁
  match m with
  | 0 => simp [integral_pieceWeight hp hle, w1MonomialInt]
  | 1 =>
    rw [unit_moment_split hp hle]
    have he : (∫ x in (h : ℝ)..1, x ^ 1 / x ^ 2) = log (1 / h) := by
      rw [← integral_inv_of_pos hp one_pos]
      refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx => ?_
      have := hp.trans hx.1
      field_simp
    rw [he, w1MonomialInt, evalLog_mk]
    push_cast
    field_simp
    ring
  | m + 2 =>
    rw [unit_moment_split hp hle]
    have he : (∫ x in (h : ℝ)..1, x ^ (m + 2) / x ^ 2) = ∫ x in (h : ℝ)..1, x ^ m := by
      refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx => ?_
      rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ (hp.trans hx.1).ne')]
    rw [he, integral_pow, one_pow, w1MonomialInt, evalLog_mk,
      show m + 2 + 1 = m + 1 + 2 by omega, pow_add _ (m + 1)]
    push_cast
    rw [show (m : ℝ) + 2 + 1 = m + 3 by ring]
    field_simp
    ring

/-- Taylor coefficient with the remainder factor `E` starting at degree `n`. -/
def mellinExpCoeff (z E : ℚ) (n j : ℕ) : ℚ :=
  z ^ j / (j.factorial : ℚ) * (if j < n then 1 else E)

private noncomputable def productPoly (p : ℕ → ℚ) (n m : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ range n, (p j : ℝ) * x ^ j) * (∑ k ∈ range m, (gaussCoeff k : ℝ) * x ^ (2 * k))

private theorem productPoly_bounds {z E : ℚ} (hz : 0 ≤ z) (hE : exp z ≤ E) {x : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    productPoly (mellinExpCoeff z E n) n 4 x ≤ mellinF z x ∧
      mellinF z x ≤ productPoly (mellinExpCoeff z E n) (n + 1) 5 x := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hzx := mul_nonneg hz' hx
  have e : (∑ j ∈ range n, (mellinExpCoeff z E n j : ℝ) * x ^ j) =
      ∑ j ∈ range n, ((z : ℝ) * x) ^ j / (j.factorial : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    rw [mellinExpCoeff, ite_eq_left (mem_range.mp hj), mul_one, mul_pow]
    push_cast
    ring
  have hp := sum_le_exp_of_nonneg hzx n
  have hu : exp (z * x) ≤ ∑ j ∈ range (n + 1), (mellinExpCoeff z E n j : ℝ) * x ^ j := by
    rw [sum_range_succ, e]
    refine (exp_taylor_upper_of_nonneg n hzx (mul_le_of_le_one_right hz' hx₁)).trans ?_
    apply add_le_add_right
    rw [mellinExpCoeff, ite_eq_right (lt_irrefl n), mul_pow]
    push_cast
    convert mul_le_mul_of_nonneg_left hE
      (show 0 ≤ (z : ℝ) ^ n * x ^ n / (n.factorial : ℝ) by positivity) using 1
    ring
  have hg := alternating_exp_neg_bounds 2 (show 0 ≤ x ^ 2 / 2 by positivity)
  rw [mellinF, sub_eq_add_neg, exp_add, productPoly, productPoly, e,
    sum_gaussCoeff_mul_pow, sum_gaussCoeff_mul_pow]
  exact ⟨mul_le_mul_of_nonneg_left hg.1 (sum_nonneg fun j _ => by positivity) |>.trans
    (mul_le_mul_of_nonneg_right hp (exp_pos _).le),
    mul_le_mul hu hg.2 (exp_pos _).le ((exp_pos _).le.trans hu)⟩

/-- Sum the unit moments with exponential and Gaussian coefficients, shifting degrees by `d`. -/
def unitQuadrature (h A₀ A₁ B : ℚ) (s : Finset (ℕ × ℕ)) (p : ℕ → ℚ) (d : ℕ) :
    ℚ × ℚ :=
  let term (i : ℕ × ℕ) := w1MonomialInt h A₀ A₁ B (i.1 + 2 * i.2 - d)
  (∑ i ∈ s, p i.1 * gaussCoeff i.2 * (term i).1,
   ∑ i ∈ s, p i.1 * gaussCoeff i.2 * (term i).2)

private noncomputable def unitPoly (s : Finset (ℕ × ℕ)) (p : ℕ → ℚ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, ((p i.1 * gaussCoeff i.2 : ℚ) : ℝ) * x ^ (i.1 + 2 * i.2 - d)

private theorem integral_unitPoly {h A₀ A₁ B : ℚ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (s : Finset (ℕ × ℕ)) (p : ℕ → ℚ) (d : ℕ) :
    ∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * unitPoly s p d x =
      evalLog (1 / h) (unitQuadrature h A₀ A₁ B s p d) := by
  let W := pieceWeight (h : ℝ) A₀ A₁ B
  let c (i : ℕ × ℕ) := ((p i.1 * gaussCoeff i.2 : ℚ) : ℝ)
  let n (i : ℕ × ℕ) := i.1 + 2 * i.2 - d
  have hi (i : ℕ × ℕ) (_ : i ∈ s) : IntervalIntegrable
      (fun x => W x * (c i * x ^ n i)) volume 0 1 :=
    intervalIntegrable_pieceWeight_mul (by exact_mod_cast hh) (by exact_mod_cast hh₁) (by fun_prop)
  unfold unitPoly unitQuadrature
  simp only [mul_sum]
  rw [intervalIntegral.integral_finsetSum hi, evalLog_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [W, c, n, mul_left_comm (pieceWeight _ _ _ _ _), intervalIntegral.integral_const_mul,
    integral_pieceWeight_mul_pow hh hh₁, evalLog, Rat.cast_mul]
  ring

private theorem unitPoly_zero (n m : ℕ) (p : ℕ → ℚ) (x : ℝ) :
    unitPoly (range n ×ˢ range m) p 0 x = productPoly p n m x := by
  rw [unitPoly, sum_product, productPoly, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.sub_zero, pow_add, Rat.cast_mul]
  ring

private theorem unitPoly_one {n : ℕ} (p : ℕ → ℚ) (hp : p 0 = 1) {x : ℝ} (hx : 0 < x) :
    unitPoly ((range (n + 1) ×ˢ range 5).erase (0, 0)) p 1 x =
      (productPoly p (n + 1) 5 x - 1) / x := by
  rw [← unitPoly_zero, eq_div_iff hx.ne', unitPoly, unitPoly, sum_mul,
    ← sum_erase_add _ _ (show (0, 0) ∈ range (n + 1) ×ˢ range 5 by simp)]
  simp only [hp, gaussCoeff, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, Rat.cast_one, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, add_sub_cancel_right]
  refine sum_congr rfl fun ⟨j, k⟩ hi => ?_
  have hne := (mem_erase.mp hi).1
  have hk : j + 2 * k ≠ 0 := by
    simp only [ne_eq, Prod.mk.injEq] at hne
    omega
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]

/-- Coefficients of the upper approximation for the unit part of `mellinJ`. -/
def w1J1UpperRat (h A₀ A₁ B z E : ℚ) (n : ℕ) : ℚ × ℚ :=
  unitQuadrature h A₀ A₁ B ((range (n + 1) ×ˢ range 5).erase (0, 0)) (mellinExpCoeff z E n) 1

/-- Upper approximation to the unit part of the first moment. -/
def w1Jp1UpperRat (h A₀ A₁ B z E : ℚ) (n : ℕ) : ℚ × ℚ :=
  unitQuadrature h A₀ A₁ B (range (n + 1) ×ˢ range 5) (mellinExpCoeff z E n) 0

/-- Lower approximation to the unit part of the first moment. -/
def w1Jp1LowerRat (h A₀ A₁ B z : ℚ) (n : ℕ) : ℚ × ℚ :=
  unitQuadrature h A₀ A₁ B (range n ×ˢ range 4) (mellinExpCoeff z 1 n) 0

private theorem integrable_unitPoly {h A₀ A₁ B : ℚ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (s : Finset (ℕ × ℕ)) (p : ℕ → ℚ) (d : ℕ) : IntervalIntegrable
    (fun x => pieceWeight h A₀ A₁ B x * unitPoly s p d x) volume 0 1 := by
  refine intervalIntegrable_pieceWeight_mul (by exact_mod_cast hh) (by exact_mod_cast hh₁) ?_
  unfold unitPoly
  fun_prop

/-- Integrated upper Taylor bound with the constant term removed before division by `x`. -/
theorem integral_pieceWeight_J1_le {h A₀ A₁ B z E : ℚ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hz : 0 ≤ z)
    (hw : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ pieceWeight h A₀ A₁ B x)
    (hE : exp z ≤ E) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * ((mellinF z x - 1) / x) ≤
      evalLog (1 / h) (w1J1UpperRat h A₀ A₁ B z E n) := by
  rw [w1J1UpperRat, ← integral_unitPoly hh hh₁]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_pieceWeight_mellinF_sub_one (by exact_mod_cast hh)
      (by exact_mod_cast hh₁) _) (integrable_unitPoly hh hh₁ _ _ _) fun x hx => ?_
  rw [unitPoly_one _ (by simp [mellinExpCoeff, show 0 < n from hn]) hx.1]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_sub (productPoly_bounds hz hE hx.1.le hx.2.le n).2 le_rfl) hx.1.le) (hw x hx)

/-- Two-sided Taylor bounds for the unit part of the first moment. -/
theorem integral_pieceWeight_Jp1_bounds {h A₀ A₁ B z E : ℚ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hz : 0 ≤ z)
    (hw : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ pieceWeight h A₀ A₁ B x)
    (hE : exp z ≤ E) (n : ℕ) :
    evalLog (1 / h) (w1Jp1LowerRat h A₀ A₁ B z n) ≤
        ∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * mellinF z x ∧
      (∫ x in (0 : ℝ)..1, pieceWeight h A₀ A₁ B x * mellinF z x) ≤
        evalLog (1 / h) (w1Jp1UpperRat h A₀ A₁ B z E n) := by
  have hi : IntervalIntegrable (fun x => pieceWeight h A₀ A₁ B x * mellinF z x) volume 0 1 :=
    intervalIntegrable_pieceWeight_mul (by exact_mod_cast hh) (by exact_mod_cast hh₁)
      (by unfold mellinF; fun_prop)
  rw [w1Jp1LowerRat, w1Jp1UpperRat, ← integral_unitPoly hh hh₁, ← integral_unitPoly hh hh₁]
  constructor
  · refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (integrable_unitPoly hh hh₁ _ _ _) hi fun x hx => ?_
    rw [unitPoly_zero]
    apply mul_le_mul_of_nonneg_left _ (hw x hx)
    have he : productPoly (mellinExpCoeff z 1 n) n 4 x =
        productPoly (mellinExpCoeff z E n) n 4 x := by
      unfold productPoly
      congr 1
      exact sum_congr rfl fun j hj => by simp only [mellinExpCoeff, ite_eq_left (mem_range.mp hj)]
    rw [he]
    exact (productPoly_bounds hz hE hx.1.le hx.2.le n).1
  · refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi
      (integrable_unitPoly hh hh₁ _ _ _) fun x hx => ?_
    rw [unitPoly_zero]
    exact mul_le_mul_of_nonneg_left (productPoly_bounds hz hE hx.1.le hx.2.le n).2 (hw x hx)

end Real
