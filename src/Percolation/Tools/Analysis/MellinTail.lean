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
# Rational quadrature for the Gaussian tail on `[1, 6]`

A three-term state tracks the integrals of shifted powers divided by `x`, `x²` and `x³`.
The same alternating remainder controls the tail and its first moment. See `GUIDE.md` §11.
-/

@[expose] public section

open Finset MeasureTheory

namespace Real

/-- Polynomial moment about `z` on `[1, 6]`. -/
def shiftPolyInt (z : ℚ) (n : ℕ) : ℚ :=
  ((6 - z) ^ (n + 1) - (1 - z) ^ (n + 1)) / ((n : ℚ) + 1)

/-- Rational and logarithmic coefficients of the shifted moments for poles of order one,
two and three, in that order. -/
def shiftRec (z : ℚ) : ℕ → (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 1), (5 / 6, 0), (35 / 72, 0))
  | n + 1 =>
    let ((a, b), (c, d), (e, f)) := shiftRec z n
    ((shiftPolyInt z n - z * a, -z * b), (a - z * c, b - z * d), (c - z * e, d - z * f))

/-- Unfold one step while keeping the preceding state shared. -/
theorem shiftRec_succ (z : ℚ) (n : ℕ) :
    shiftRec z (n + 1) =
      let ((a, b), (c, d), (e, f)) := shiftRec z n
      ((shiftPolyInt z n - z * a, -z * b), (a - z * c, b - z * d), (c - z * e, d - z * f)) :=
  shiftRec.eq_2 z n

/-- Integrate a shifted power without expanding it. -/
theorem integral_shift_poly (z : ℚ) (n : ℕ) :
    ∫ x in (1 : ℝ)..6, (x - (z : ℝ)) ^ n = (shiftPolyInt z n : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ n), integral_pow, shiftPolyInt]
  push_cast
  rfl

private theorem shift_integrable (z : ℝ) (n r : ℕ) :
    IntervalIntegrable (fun x => (x - z) ^ n / x ^ r) volume 1 6 := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun _ hx => pow_ne_zero _ (zero_lt_one.trans_le hx.1).ne')

private theorem integral_shift_step (z : ℝ) (n r : ℕ) :
    (∫ x in (1 : ℝ)..6, (x - z) ^ (n + 1) / x ^ (r + 1)) =
      (∫ x in (1 : ℝ)..6, (x - z) ^ n / x ^ r) - z *
        ∫ x in (1 : ℝ)..6, (x - z) ^ n / x ^ (r + 1) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (shift_integrable z n r) ((shift_integrable z n (r + 1)).const_mul z)]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
  have := zero_lt_one.trans hx.1
  rw [pow_succ, pow_succ]
  field_simp

/-- Evaluate all three pole orders simultaneously. -/
theorem integral_shift_div_pows (z : ℚ) (n : ℕ) :
    (∫ x in (1 : ℝ)..6, (x - (z : ℝ)) ^ n / x = evalLog 6 (shiftRec z n).1) ∧
    (∫ x in (1 : ℝ)..6, (x - (z : ℝ)) ^ n / x ^ 2 = evalLog 6 (shiftRec z n).2.1) ∧
    (∫ x in (1 : ℝ)..6, (x - (z : ℝ)) ^ n / x ^ 3 = evalLog 6 (shiftRec z n).2.2) := by
  induction n with
  | zero =>
    have h₃ : (∫ x in (1 : ℝ)..6, (x ^ 3)⁻¹) = 35 / 72 := by
      have he := integral_zpow_eq_laurentInt zero_lt_one (by norm_num : (0 : ℝ) < 6) (-3)
      norm_num [laurentInt, zpow_neg] at he
      exact he
    norm_num [shiftRec, evalLog, integral_inv_of_pos zero_lt_one (by norm_num : (0 : ℝ) < 6),
      integral_inv_sq zero_lt_one (by norm_num : (1 : ℝ) ≤ 6), h₃]
  | succ n ih =>
    have h₁ := integral_shift_step z n 0
    have h₂ := integral_shift_step z n 1
    have h₃ := integral_shift_step z n 2
    simp only [pow_zero, pow_one, div_one, Nat.reduceAdd, integral_shift_poly,
      ih.1, ih.2.1, ih.2.2] at h₁ h₂ h₃
    rw [h₁, h₂, h₃, shiftRec_succ]
    generalize shiftRec z n = s
    rcases s with ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩
    simp only [evalLog_mk, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul]
    exact ⟨by ring, by ring, by ring⟩

private theorem integral_shift_mul (z : ℚ) (n : ℕ) :
    (∫ x in (1 : ℝ)..6, x * (x - (z : ℝ)) ^ n) =
      (shiftPolyInt z (n + 1) : ℝ) + z * (shiftPolyInt z n : ℝ) := by
  have hi (j : ℕ) : IntervalIntegrable (fun x => (x - (z : ℝ)) ^ j) volume 1 6 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← integral_shift_poly, ← integral_shift_poly, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi _) ((hi _).const_mul _)]
  exact intervalIntegral.integral_congr fun x _ => by ring

private theorem integral_shift_mul_sq (z : ℚ) (n : ℕ) :
    (∫ x in (1 : ℝ)..6, x ^ 2 * (x - (z : ℝ)) ^ n) =
      (shiftPolyInt z (n + 2) : ℝ) + 2 * z * (shiftPolyInt z (n + 1) : ℝ) +
        (z : ℝ) ^ 2 * (shiftPolyInt z n : ℝ) := by
  have hi (j : ℕ) : IntervalIntegrable (fun x => x * (x - (z : ℝ)) ^ j) volume 1 6 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have he : (∫ x in (1 : ℝ)..6, x ^ 2 * (x - (z : ℝ)) ^ n) =
      (∫ x in (1 : ℝ)..6, x * (x - (z : ℝ)) ^ (n + 1)) +
        z * ∫ x in (1 : ℝ)..6, x * (x - (z : ℝ)) ^ n := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi _)
      ((hi _).const_mul _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [he, integral_shift_mul, integral_shift_mul]
  ring

/-- Coefficients of the tail moment divided by `x`. -/
def tailDivMoment (z A B C : ℚ) (n : ℕ) : ℚ × ℚ :=
  let s := shiftRec z n
  (A * s.2.2.1 + B * s.1.1 + C * (shiftPolyInt z (n + 1) + z * shiftPolyInt z n),
    A * s.2.2.2 + B * s.1.2)

/-- Coefficients of the unmodified tail moment. -/
def tailMoment (z A B C : ℚ) (n : ℕ) : ℚ × ℚ :=
  let s := shiftRec z n
  (A * s.2.1.1 + B * shiftPolyInt z n + C * (shiftPolyInt z (n + 2) +
    2 * z * shiftPolyInt z (n + 1) + z ^ 2 * shiftPolyInt z n), A * s.2.1.2)

private theorem integral_three_terms {f g k : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 6)
    (hg : IntervalIntegrable g volume 1 6) (hk : IntervalIntegrable k volume 1 6) (a b c : ℝ) :
    (∫ x in (1 : ℝ)..6, a * f x + b * g x + c * k x) =
      a * (∫ x in (1 : ℝ)..6, f x) + b * (∫ x in (1 : ℝ)..6, g x) + c * ∫ x in (1 : ℝ)..6, k x := by
  rw [intervalIntegral.integral_add ((hf.const_mul _).add (hg.const_mul _)) (hk.const_mul _),
    intervalIntegral.integral_add (hf.const_mul _) (hg.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

/-- Integrate the shifted monomial against the tail weight with a factor `1 / x`. -/
theorem integral_tailDivMoment (z A B C : ℚ) (n : ℕ) :
    (∫ x in (1 : ℝ)..6, tailWeight A B C x / x * (x - (z : ℝ)) ^ n) =
      evalLog 6 (tailDivMoment z A B C n) := by
  have hi : IntervalIntegrable (fun x => x * (x - (z : ℝ)) ^ n) volume 1 6 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hj := shift_integrable z n 1
  simp only [pow_one] at hj
  refine Eq.trans ?_ ((integral_three_terms (shift_integrable z n 3) hj hi A B C).trans ?_)
  · refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => ?_
    have := zero_lt_one.trans hx.1
    unfold tailWeight
    field_simp
  rw [(integral_shift_div_pows z n).2.2, (integral_shift_div_pows z n).1, integral_shift_mul]
  simp only [tailDivMoment, evalLog, Rat.cast_add, Rat.cast_mul]
  ring

/-- Integrate the shifted monomial against the tail weight. -/
theorem integral_tailMoment (z A B C : ℚ) (n : ℕ) :
    (∫ x in (1 : ℝ)..6, tailWeight A B C x * (x - (z : ℝ)) ^ n) =
      evalLog 6 (tailMoment z A B C n) := by
  have hi : IntervalIntegrable (fun x => x ^ 2 * (x - (z : ℝ)) ^ n) volume 1 6 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => (x - (z : ℝ)) ^ n) volume 1 6 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  refine Eq.trans ?_ ((integral_three_terms (shift_integrable z n 2) hj hi A B C).trans ?_)
  · refine intervalIntegral.integral_congr fun x _ => ?_
    unfold tailWeight
    ring
  rw [(integral_shift_div_pows z n).2.1, integral_shift_poly, integral_shift_mul_sq]
  simp only [tailMoment, evalLog, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  ring

/-- Sum the Gaussian coefficients against a table of shifted moments. -/
def gaussQuadrature (M : ℕ → ℚ × ℚ) (m : ℕ) : ℚ × ℚ :=
  (∑ j ∈ range (2 * m), gaussCoeff j * (M (2 * j)).1,
   ∑ j ∈ range (2 * m), gaussCoeff j * (M (2 * j)).2)

/-- Rational approximation to the centered Gaussian tail integral with a pole at zero. -/
def tailJ2PolyRat (z A B C : ℚ) (m : ℕ) : ℚ × ℚ :=
  gaussQuadrature (tailDivMoment z A B C) m

/-- Rational approximation to the first moment of the centered Gaussian tail. -/
def tailJp2PolyRat (z A B C : ℚ) (m : ℕ) : ℚ × ℚ :=
  gaussQuadrature (tailMoment z A B C) m

private theorem integral_gaussQuadrature {z : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 1 6))
    {M : ℕ → ℚ × ℚ} (hM : ∀ n, (∫ x in (1 : ℝ)..6, w x * (x - z) ^ n) = evalLog 6 (M n))
    (m : ℕ) : (∫ x in (1 : ℝ)..6, w x *
      (∑ j ∈ range (2 * m), (gaussCoeff j : ℝ) * (x - z) ^ (2 * j))) =
        evalLog 6 (gaussQuadrature M m) := by
  have hi (j : ℕ) (_ : j ∈ range (2 * m)) : IntervalIntegrable
      (fun x => w x * ((gaussCoeff j : ℝ) * (x - z) ^ (2 * j))) volume 1 6 :=
    (hw.mul (by fun_prop)).intervalIntegrable_of_Icc (by norm_num)
  simp only [mul_sum, gaussQuadrature]
  rw [intervalIntegral.integral_finsetSum hi, evalLog_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_left_comm (w _) (gaussCoeff j : ℝ), intervalIntegral.integral_const_mul,
    hM, evalLog, Rat.cast_mul]
  ring

private theorem gaussQuadrature_error {z U R : ℝ} {w W : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 1 6)) (hW : ContinuousOn W (Set.Icc 1 6))
    (hdom : ∀ x ∈ Set.Icc (1 : ℝ) 6, |w x| ≤ W x)
    (hR : (∫ x in (1 : ℝ)..6, W x) ≤ R)
    {M : ℕ → ℚ × ℚ} (hM : ∀ n, (∫ x in (1 : ℝ)..6, w x * (x - z) ^ n) = evalLog 6 (M n))
    (m : ℕ) (hU : ∀ x ∈ Set.Icc (1 : ℝ) 6, (x - z) ^ 2 / 2 ≤ U) :
    |(∫ x in (1 : ℝ)..6, w x * exp (-((x - z) ^ 2 / 2))) - evalLog 6 (gaussQuadrature M m)| ≤
      U ^ (2 * m) / ((2 * m).factorial : ℝ) * R := by
  have h16 : (1 : ℝ) ≤ 6 := by norm_num
  let F (x : ℝ) := exp (-((x - z) ^ 2 / 2))
  let P (x : ℝ) := ∑ j ∈ range (2 * m), (gaussCoeff j : ℝ) * (x - z) ^ (2 * j)
  let D := U ^ (2 * m) / ((2 * m).factorial : ℝ)
  have hD : 0 ≤ D := div_nonneg (Even.pow_nonneg (even_two_mul m) _) (by positivity)
  have hf : IntervalIntegrable (fun x => w x * F x) volume 1 6 :=
    (hw.mul (by unfold F; fun_prop)).intervalIntegrable_of_Icc h16
  have hp : IntervalIntegrable (fun x => w x * P x) volume 1 6 :=
    (hw.mul (by unfold P; fun_prop)).intervalIntegrable_of_Icc h16
  rw [← integral_gaussQuadrature hw hM, ← intervalIntegral.integral_sub hf hp, ← norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hD)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le h16 (ae_of_all _ fun x hx => ?_)
    ((hW.intervalIntegrable_of_Icc h16).const_mul D)
  have hx' := Set.Ioc_subset_Icc_self hx
  have he : |F x - P x| ≤ D := by
    unfold P F D
    rw [sum_gaussCoeff_mul_pow]
    refine (exp_sub_alternating_abs_le m (by positivity)).trans ?_
    gcongr
    exact hU x hx'
  rw [norm_eq_abs, ← mul_sub, abs_mul, mul_comm D]
  exact mul_le_mul (hdom x hx') he (abs_nonneg _) ((abs_nonneg _).trans (hdom x hx'))

private theorem abs_tailWeight_le {A B C : ℚ} (hA : 0 ≤ A) (hB : B ≤ 0) (hC : 0 ≤ C)
    (x : ℝ) : |tailWeight A B C x| ≤ tailWeight A (-B : ℚ) C x := by
  have ha : (0 : ℝ) ≤ A := by exact_mod_cast hA
  have hb : (B : ℝ) ≤ 0 := by exact_mod_cast hB
  have hc : (0 : ℝ) ≤ C := by exact_mod_cast hC
  unfold tailWeight
  rw [Rat.cast_neg]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_of_nonneg (by positivity : 0 ≤ (A : ℝ) / x ^ 2), abs_of_nonpos hb]
  · rw [abs_of_nonneg (by positivity : 0 ≤ (C : ℝ) * x ^ 2)]

/-- Absolute error for the tail contribution to the value at a fixed tilt, after removing
`exp (z² / 2)`. The argument bound `U` is uniform on `[1, 6]`. -/
theorem integral_tailWeight_div_x_approx {z A B C : ℚ} (hA : 0 ≤ A) (hB : B ≤ 0) (hC : 0 ≤ C)
    (m : ℕ) {U : ℝ} (hU : ∀ x ∈ Set.Icc (1 : ℝ) 6, (x - (z : ℝ)) ^ 2 / 2 ≤ U) :
    |(∫ x in (1 : ℝ)..6, tailWeight A B C x / x * exp (-((x - (z : ℝ)) ^ 2 / 2))) -
        evalLog 6 (tailJ2PolyRat z A B C m)| ≤
      U ^ (2 * m) / ((2 * m).factorial : ℝ) * ((A : ℝ) / 2 + -(B : ℝ) * 2 + (C : ℝ) * 18) := by
  have hc (b : ℚ) : ContinuousOn (fun x => tailWeight A b C x / x) (Set.Icc 1 6) :=
    (continuousOn_tailWeight _ _ _ zero_lt_one).div continuousOn_id
      (fun _ hx => (zero_lt_one.trans_le hx.1).ne')
  refine gaussQuadrature_error (hc B) (hc (-B)) ?_ ?_ (integral_tailDivMoment z A B C) m hU
  · intro x hx
    have hx0 := zero_lt_one.trans_le hx.1
    rw [abs_div, abs_of_pos hx0]
    exact div_le_div_of_nonneg_right (abs_tailWeight_le hA hB hC _) hx0.le
  · have he := integral_tailDivMoment 0 A (-B) C 0
    norm_num [evalLog, tailDivMoment, shiftRec, shiftPolyInt] at he
    rw [Rat.cast_neg, he]
    have ha : (0 : ℝ) ≤ A := by exact_mod_cast hA
    have hb : (0 : ℝ) ≤ -(B : ℝ) := by exact_mod_cast neg_nonneg.mpr hB
    have hc' : (0 : ℝ) ≤ C := by exact_mod_cast hC
    have hl : log 6 ≤ 2 := by linarith [log_six_bounds.2]
    linarith only [ha, hc', mul_le_mul_of_nonneg_left hl hb]

/-- Absolute error for the first moment of the tail after removing `exp (z² / 2)`. -/
theorem integral_tailWeight_plain_approx {z A B C : ℚ} (hA : 0 ≤ A) (hB : B ≤ 0) (hC : 0 ≤ C)
    (m : ℕ) {U : ℝ} (hU : ∀ x ∈ Set.Icc (1 : ℝ) 6, (x - (z : ℝ)) ^ 2 / 2 ≤ U) :
    |(∫ x in (1 : ℝ)..6, tailWeight A B C x * exp (-((x - (z : ℝ)) ^ 2 / 2))) -
        evalLog 6 (tailJp2PolyRat z A B C m)| ≤
      U ^ (2 * m) / ((2 * m).factorial : ℝ) * ((A : ℝ) + -(B : ℝ) * 5 + (C : ℝ) * 72) := by
  refine gaussQuadrature_error (continuousOn_tailWeight _ _ _ zero_lt_one)
    (continuousOn_tailWeight _ _ _ zero_lt_one) (fun x _ => abs_tailWeight_le hA hB hC x)
    ?_ (integral_tailMoment z A B C) m hU
  have he := integral_tailMoment 0 A (-B) C 0
  norm_num [evalLog, tailMoment, shiftRec, shiftPolyInt] at he
  rw [Rat.cast_neg, he]
  have ha : (0 : ℝ) ≤ A := by exact_mod_cast hA
  have hc : (0 : ℝ) ≤ C := by exact_mod_cast hC
  linarith only [ha, hc]

end Real
