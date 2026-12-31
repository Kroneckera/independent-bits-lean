/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Percolation.Giant.CrossingRate.Scalar.UValue

/-!
# Derivative comparison on separated intervals

To bound the integral in `scalarV'`, pair `x` and `a + b - x` on each half-unit interval
`[a,b]`. Their density product is at least the product at the endpoints: both the rational
and the exponential factor improve when the points move towards the centre. Thus the average
is at least the geometric mean of the endpoint values. Five such estimates suffice to
compare the derivatives beyond the comparison point. See `GUIDE.md` §8.
-/

@[expose] public section

/-! ### Growth of the positive term -/

open Set Real MeasureTheory

namespace Percolation.CrossingRate

namespace Scalar

private theorem hasDerivAt_first_integral {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (z : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ x in h..1, (exp (w * x) - 1) / x ^ 3)
      (∫ x in h..1, 1 / x ^ 3 * (x * exp (z * x))) z := by
  have hw : ContinuousOn (fun x : ℝ => 1 / x ^ 3) (Icc h 1) :=
    continuousOn_const.div (continuousOn_pow 3) fun _ hx => pow_ne_zero 3 (hh.trans_le hx.1).ne'
  have hd := Real.hasDerivAt_expIntegral hh hh' hw (K := fun _ => 0) continuousOn_const hw.neg z
  simpa only [add_zero, Pi.neg_apply, one_div, inv_mul_eq_div, ← sub_eq_add_neg, sub_div]
    using hd

private theorem hasDerivAt_second_integral (z : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ x in (1 : ℝ)..√10,
      (2 / x ^ 3 - 0.2 / x) * exp (w * x - x ^ 2 / 2))
      (∫ x in (1 : ℝ)..√10, (2 / x ^ 3 - 0.2 / x) * (x * exp (z * x - x ^ 2 / 2))) z := by
  have ha : (1 : ℝ) ≤ √10 := one_le_sqrt.mpr (by norm_num)
  simpa only [add_zero, sub_eq_add_neg] using Real.hasDerivAt_expIntegral one_pos ha
    (continuousOn_weight one_pos) (K := fun x => -(x ^ 2 / 2))
    (Continuous.continuousOn (by fun_prop))
    (C := fun _ => 0) continuousOn_const z

private theorem hasDerivAt_scalarU {q : ℝ} (hq : 1 ≤ q) (z : ℝ) :
    HasDerivAt (scalarU q)
      (2 * (∫ x in q ^ (-(3 / 4 : ℝ)) / 40..1, 1 / x ^ 3 * (x * exp (z * x))) +
        ∫ x in (1 : ℝ)..√10, (2 / x ^ 3 - 0.2 / x) * (x * exp (z * x - x ^ 2 / 2))) z := by
  obtain ⟨hh, hh', -, -⟩ := cutoff_bounds hq
  exact ((hasDerivAt_first_integral hh hh' z).const_mul 2).add (hasDerivAt_second_integral z)

private theorem chord_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (d : ℝ) :
    exp (d * x) ≤ 1 + exp d * x := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ d) (sub_nonneg.mpr hx') hx
    (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  rw [mul_comm d x]
  linarith only [h, hx]

private theorem tilted_integrand_le {x d : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hd : 0 ≤ d) :
    1 / x ^ 3 * (x * exp ((4 + d) * x)) ≤ 1 * (x ^ 2)⁻¹ + 5 * exp d * x⁻¹ +
      exp d * ((exp (4 * x) - 1 - 4 * x) / x ^ 2) := by
  have he : exp (d * x) ≤ exp d := exp_le_exp.mpr (mul_le_of_le_one_right hd hx')
  have hr : 0 ≤ exp (4 * x) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  calc _ = (exp (d * x) + exp (d * x) * (exp (4 * x) - 1)) / x ^ 2 := by
          rw [add_mul, exp_add]
          field_simp
          ring
    _ ≤ (1 + exp d * x + exp d * (exp (4 * x) - 1)) / x ^ 2 :=
      div_le_div_of_nonneg_right
        (add_le_add (chord_exp hx.le hx' d) (mul_le_mul_of_nonneg_right he hr)) (sq_nonneg _)
    _ = _ := by field_simp; ring

private theorem tilted_integral_le {h d : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hd : 0 ≤ d) :
    (∫ x in h..1, 1 / x ^ 3 * (x * exp ((4 + d) * x))) ≤
      1 * (h⁻¹ - 1) + 5 * exp d * log (1 / h) + exp d * (43 / 2) := by
  have hn : ∀ x ∈ Icc h 1, x ≠ 0 := fun _ hx => (hh.trans_le hx.1).ne'
  refine integral_le_of_poles hh hh' ?_ ?_ (exp_pos _).le (int_R2_4x_le hh hh')
    (fun _ hx => tilted_integrand_le (hh.trans_le hx.1) hx.2 hd)
  · exact (continuousOn_const.div (continuousOn_pow 3) fun x hx => pow_ne_zero 3 (hn x hx)).mul
      (by fun_prop)
  · exact ContinuousOn.div (by fun_prop) (continuousOn_pow 2) fun x hx => pow_ne_zero 2 (hn x hx)

private theorem first_deriv_le {q d : ℝ} (hq : 1 ≤ q) (hd : log q / 4 ≤ d) :
    (∫ x in q ^ (-(3 / 4 : ℝ)) / 40..1, 1 / x ^ 3 * (x * exp ((4 + d) * x))) ≤
      81 * exp (3.5 * d) := by
  obtain ⟨hh, hh', hi, hl⟩ := cutoff_bounds hq
  have hd0 := (div_nonneg (log_nonneg hq) (by norm_num : (0 : ℝ) ≤ 4)).trans hd
  have hA := tilted_integral_le hh hh' hd0
  rw [hi] at hA
  have hlog := mul_le_mul_of_nonneg_left hl (show 0 ≤ 5 * exp d by positivity)
  have hp : 5 * exp d * (15 / 4 * exp (log q / 4)) ≤ 75 / 4 * exp (3.5 * d) := by
    rw [show 5 * exp d * (15 / 4 * exp (log q / 4)) = 75 / 4 * exp (d + log q / 4) by
      rw [exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hd, hd0])) (by norm_num)
  have h3 : exp (3 * (log q / 4)) ≤ exp (3.5 * d) :=
    exp_le_exp.mpr (by linarith only [hd, hd0])
  have h1 : exp d ≤ exp (3.5 * d) := exp_le_exp.mpr (by linarith only [hd0])
  linarith only [hA, hlog.trans hp, h3, h1, exp_pos (3.5 * d)]

-- The moment is independent of the cutoff and of the excess tilt.
private noncomputable def moment (x : ℝ) :=
  x * ((2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2))

private theorem moment_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable moment volume a b := by
  unfold moment
  have he : Continuous (fun x : ℝ => exp (4 * x - x ^ 2 / 2)) := by fun_prop
  exact (continuousOn_id.mul ((continuousOn_weight ha).mul he.continuousOn))
    |>.intervalIntegrable_of_Icc hab

private theorem moment_piece_le {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ √10)
    (h : ∀ {x}, x ∈ Icc a (√10) → (2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2) ≤ M) :
    (∫ x in a..b, moment x) ≤ M * ((b ^ 2 - a ^ 2) / 2) := by
  rw [← integral_id, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (moment_integrable ha hab)
    ((continuous_const.mul continuous_id).intervalIntegrable a b) fun x hx => ?_
  rw [moment, mul_comm M]
  exact mul_le_mul_of_nonneg_left (h ⟨hx.1, hx.2.trans hb⟩) (ha.trans_le hx.1).le

private theorem moment_integral_le : (∫ x in (1 : ℝ)..√10, moment x) ≤ 230 := by
  have h3 : (3 : ℝ) ≤ √10 := le_sqrt_of_sq_le (by norm_num)
  have hq : (11 / 4 : ℝ) ≤ √10 := le_trans (by norm_num) h3
  have hh : (5 / 2 : ℝ) ≤ √10 := le_trans (by norm_num) hq
  have h₁ := moment_piece_le one_pos (by norm_num) hh second_integrand_le
  have h₂ := moment_piece_le (by norm_num) (by norm_num) hq second_integrand_le_of_five_halves
  have h₃ := moment_piece_le (by norm_num) (by norm_num) h3 second_integrand_le_of_eleven_quarters
  have h₄ := moment_piece_le (by norm_num) h3 le_rfl second_integrand_le_of_three
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] at h₄
  have hs := fun {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ √10) =>
    intervalIntegral.integral_add_adjacent_intervals (moment_integrable ha hab)
      (moment_integrable (ha.trans_le hab) hb)
  rw [← hs one_pos (by norm_num) hh, ← hs (by norm_num) (by norm_num) hq,
    ← hs (by norm_num) (by norm_num) h3]
  exact (add_le_add h₁ (add_le_add h₂ (add_le_add h₃ h₄))).trans (by norm_num)

private theorem second_deriv_le {d : ℝ} (hd : 0 ≤ d) :
    (∫ x in (1 : ℝ)..√10, (2 / x ^ 3 - 0.2 / x) * (x * exp ((4 + d) * x - x ^ 2 / 2))) ≤
      230 * exp (3.5 * d) := by
  have ha : (1 : ℝ) ≤ √10 := one_le_sqrt.mpr (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right moment_integral_le (exp_pos _).le)
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on ha ?_
    ((moment_integrable one_pos ha).mul_const _) fun x hx => ?_
  · exact ((continuousOn_weight one_pos).mul (Continuous.continuousOn (by fun_prop)))
      |>.intervalIntegrable_of_Icc ha
  · have hx0 := one_pos.trans_le hx.1
    have hw := weight_nonneg hx0 hx.2
    have hx' : x ≤ 3.5 := hx.2.trans (by norm_num [Real.sqrt_le_iff])
    have he : exp (d * x) ≤ exp (3.5 * d) := by
      rw [mul_comm (3.5 : ℝ)]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hd)
    calc _ = moment x * exp (d * x) := by
            rw [add_mul, add_sub_right_comm, exp_add, moment]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by unfold moment; positivity)

end Scalar

open Scalar

/-- The two densities in the derivative of `scalarU` are nonnegative. -/
theorem monotone_scalarU {q : ℝ} (hq : 1 ≤ q) : Monotone (scalarU q) := by
  obtain ⟨hh, hh', -, -⟩ := cutoff_bounds hq
  refine monotone_of_hasDerivAt_nonneg (hasDerivAt_scalarU hq) fun z => ?_
  refine add_nonneg (mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hh' ?_))
    (intervalIntegral.integral_nonneg (one_le_sqrt.mpr (by norm_num)) ?_)
  · intro x hx
    have := hh.trans_le hx.1
    positivity
  · intro x hx
    have hx0 := one_pos.trans_le hx.1
    exact mul_nonneg (weight_nonneg hx0 hx.2) (by positivity)

/-- The derivative of `scalarU` admits the same exponential scale as the lower bound for
`scalarV` once the parameter has reached `4 + (log q)/4`. -/
theorem hasDerivAt_scalarU_le {q z : ℝ} (hq : 1 ≤ q) (hz : 4 + log q / 4 ≤ z) :
    ∃ u, HasDerivAt (scalarU q) u z ∧ u ≤ 392 * exp (3.5 * (z - 4)) := by
  have hd : log q / 4 ≤ z - 4 := by linarith only [hz]
  have hd0 := (div_nonneg (log_nonneg hq) (by norm_num : (0 : ℝ) ≤ 4)).trans hd
  refine ⟨_, hasDerivAt_scalarU hq z, ?_⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left (first_deriv_le hq hd) zero_le_two)
    (second_deriv_le hd0)
  rw [add_sub_cancel] at h
  exact h.trans_eq (by ring)

end Percolation.CrossingRate

/-! ### The derivative on the far interval and the scalar comparison -/

open Set Real MeasureTheory

namespace Percolation.CrossingRate

namespace Scalar

private noncomputable def farWeight (x : ℝ) := 0.2 - 2 / x ^ 2

private noncomputable def farDensity (z x : ℝ) := farWeight x * exp (z * x - 0.501 * x ^ 2)

private theorem far_pos {x : ℝ} (hx : 3.5 ≤ x) : 0 < x := lt_of_lt_of_le (by norm_num) hx

private theorem farWeight_nonneg {x : ℝ} (hx : 3.5 ≤ x) : 0 ≤ farWeight x := by
  rw [farWeight, sub_nonneg, div_le_iff₀ (pow_pos (far_pos hx) 2)]
  linarith only [pow_le_pow_left₀ (by norm_num) hx 2]

private theorem farDensity_nonneg {z x : ℝ} (hx : 3.5 ≤ x) : 0 ≤ farDensity z x :=
  mul_nonneg (farWeight_nonneg hx) (exp_pos _).le

private theorem continuousOn_farDensity {a b : ℝ} (ha : 0 < a) (z : ℝ) :
    ContinuousOn (farDensity z) (Icc a b) := by
  have hn : ∀ x ∈ Icc a b, x ^ 2 ≠ 0 := fun _ hx => pow_ne_zero 2 (ha.trans_le hx.1).ne'
  unfold farDensity farWeight
  exact (continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 2) hn)).mul (by fun_prop)

private theorem farWeight_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    farWeight x * farWeight y = 0.04 - (0.4 * (x ^ 2 + y ^ 2) - 4) / (x * y) ^ 2 := by
  unfold farWeight
  field_simp
  ring

-- Reflection preserves the sum, increases the product and decreases the sum of squares.
private theorem farDensity_mul_le {a b x : ℝ} (ha : 3.5 ≤ a) (hx : x ∈ Icc a b) :
    farDensity 4 a * farDensity 4 b ≤ farDensity 4 x * farDensity 4 (a + b - x) := by
  let y := a + b - x
  have hy : a ≤ y := by unfold y; linarith only [hx.2]
  have hb := ha.trans (hx.1.trans hx.2)
  have hprod : a * b ≤ x * y := by
    unfold y
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have hsq : x ^ 2 + y ^ 2 ≤ a ^ 2 + b ^ 2 := by
    unfold y at *
    linarith only [hprod]
  have hw : farWeight a * farWeight b ≤ farWeight x * farWeight y := by
    rw [farWeight_mul (far_pos ha) (far_pos hb),
      farWeight_mul (far_pos (ha.trans hx.1)) (far_pos (ha.trans hy)), sub_le_sub_iff_left]
    have hpos := mul_pos (far_pos ha) (far_pos hb)
    refine div_le_div₀ ?_ (by linarith only [hsq]) (pow_pos hpos 2)
      (pow_le_pow_left₀ hpos.le hprod 2)
    linarith only [pow_le_pow_left₀ (by norm_num) ha 2, sq_nonneg b]
  have he : 4 * a - 0.501 * a ^ 2 + (4 * b - 0.501 * b ^ 2) ≤
      4 * x - 0.501 * x ^ 2 + (4 * y - 0.501 * y ^ 2) := by
    linarith only [hsq, show x + y = a + b by unfold y; ring]
  unfold farDensity
  rw [mul_mul_mul_comm, mul_mul_mul_comm (farWeight x), ← exp_add, ← exp_add]
  exact mul_le_mul hw (exp_le_exp.mpr he) (exp_pos _).le
    (mul_nonneg (farWeight_nonneg (ha.trans hx.1)) (farWeight_nonneg (ha.trans hy)))

private theorem farDensity_add_reflection {a b L : ℝ} (ha : 3.5 ≤ a)
    (hL : L ^ 2 ≤ farDensity 4 a * farDensity 4 b) {x : ℝ} (hx : x ∈ Icc a b) :
    2 * L ≤ farDensity 4 x + farDensity 4 (a + b - x) := by
  have hy : 3.5 ≤ a + b - x := by linarith only [ha, hx.2]
  refine le_of_sq_le_sq ?_ (add_nonneg (farDensity_nonneg (ha.trans hx.1)) (farDensity_nonneg hy))
  linarith only [hL.trans (farDensity_mul_le ha hx),
    sq_nonneg (farDensity 4 x - farDensity 4 (a + b - x))]

private theorem far_piece_ge {a b A B : ℝ} (L : ℝ) (ha : 3.5 ≤ a) (hab : a ≤ b)
    (hA : A ≤ farDensity 4 a) (hB : B ≤ farDensity 4 b) (hB0 : 0 ≤ B) (hL : L ^ 2 ≤ A * B) :
    (b - a) * L ≤ ∫ x in a..b, farDensity 4 x := by
  have hi := (continuousOn_farDensity (far_pos ha) 4).intervalIntegrable_of_Icc (μ := volume) hab
  have hj : IntervalIntegrable (fun x => farDensity 4 (a + b - x)) volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using (hi.comp_sub_left (a + b)).symm
  have hp := hL.trans (mul_le_mul hA hB hB0 (farDensity_nonneg ha))
  have h := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := 2 * L))
    (hi.add hj) fun _ hx => farDensity_add_reflection ha hp hx
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_left, add_sub_cancel_right] at h
  linarith only [h]

private theorem farDensity_ge {x M : ℝ} (n : ℕ) (r : ℝ) (hx : 3.5 ≤ x)
    (hr : 0 ≤ r) (he : 4 * x - 0.501 * x ^ 2 = n + r)
    (hM : M ≤ (0.2 - 2 / x ^ 2) * (2.718 ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6))) :
    M ≤ farDensity 4 x := by
  rw [farDensity, he]
  exact hM.trans (mul_le_mul_of_nonneg_left (cubic_le_exp_add n hr) (farWeight_nonneg hx))

private theorem farDensity_seven_halves : 90 ≤ farDensity 4 3.5 := by
  apply farDensity_ge 7 (3451 / 4000) <;> norm_num

private theorem farDensity_four : 210 ≤ farDensity 4 4 := by
  apply farDensity_ge 7 (123 / 125) <;> norm_num

private theorem farDensity_nine_halves : 250 ≤ farDensity 4 4.5 := by
  apply farDensity_ge 7 (3419 / 4000) <;> norm_num

private theorem farDensity_five : 200 ≤ farDensity 4 5 := by
  apply farDensity_ge 7 (19 / 40) <;> norm_num

private theorem farDensity_eleven_halves : 120 ≤ farDensity 4 5.5 := by
  apply farDensity_ge 6 (3379 / 4000) <;> norm_num

private theorem farDensity_six : 54 ≤ farDensity 4 6 := by
  apply farDensity_ge 5 (241 / 250) <;> norm_num

private theorem far_integral_ge : 405 ≤ ∫ x in (3.5 : ℝ)..6, farDensity 4 x := by
  have h₁ := far_piece_ge 135 (by norm_num) (by norm_num) farDensity_seven_halves
    farDensity_four (by norm_num) (by norm_num)
  have h₂ := far_piece_ge 225 (by norm_num) (by norm_num) farDensity_four
    farDensity_nine_halves (by norm_num) (by norm_num)
  have h₃ := far_piece_ge 220 (by norm_num) (by norm_num) farDensity_nine_halves
    farDensity_five (by norm_num) (by norm_num)
  have h₄ := far_piece_ge 150 (by norm_num) (by norm_num) farDensity_five
    farDensity_eleven_halves (by norm_num) (by norm_num)
  have h₅ := far_piece_ge 80 (by norm_num) (by norm_num) farDensity_eleven_halves
    farDensity_six (by norm_num) (by norm_num)
  have hi := fun {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) =>
    (continuousOn_farDensity ha 4).intervalIntegrable_of_Icc (μ := volume) hab
  have hs := fun {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 6) =>
    intervalIntegral.integral_add_adjacent_intervals (hi ha hab) (hi (ha.trans_le hab) hb)
  have h := add_le_add h₁ (add_le_add h₂ (add_le_add h₃ (add_le_add h₄ h₅)))
  rw [hs (by norm_num) (by norm_num) (by norm_num), hs (by norm_num) (by norm_num) (by norm_num),
    hs (by norm_num) (by norm_num) (by norm_num), hs (by norm_num) (by norm_num) (by norm_num)] at h
  exact le_trans (by norm_num) h

private theorem farWeight_eq {x : ℝ} (hx : 0 < x) :
    (0.2 / x - 2 / x ^ 3) * x = farWeight x := by
  unfold farWeight
  field_simp

private theorem hasDerivAt_scalarV (z : ℝ) :
    HasDerivAt scalarV (∫ x in (3.5 : ℝ)..6, farDensity z x) z := by
  have ha : (0 : ℝ) < 3.5 := by norm_num
  have hab : (3.5 : ℝ) ≤ 6 := by norm_num
  have hw : ContinuousOn (fun x : ℝ => 0.2 / x - 2 / x ^ 3) (Icc 3.5 6) := by
    refine (continuousOn_weight ha).neg.congr fun x _ => ?_
    simp only [Pi.neg_apply, neg_sub]
  have hd := Real.hasDerivAt_expIntegral ha hab hw (K := fun x => -(0.501 * x ^ 2))
    (by fun_prop) (C := fun _ => 0) continuousOn_const z
  simp only [add_zero, ← sub_eq_add_neg] at hd
  refine hd.congr_deriv (intervalIntegral.integral_congr ?_)
  intro x hx
  rw [uIcc_of_le hab] at hx
  simp only [farDensity, ← mul_assoc, farWeight_eq (far_pos hx.1)]

private theorem hasDerivAt_scalarV_ge {z : ℝ} (hz : 4 ≤ z) :
    ∃ v, HasDerivAt scalarV v z ∧ 405 * exp (3.5 * (z - 4)) ≤ v := by
  refine ⟨_, hasDerivAt_scalarV z, ?_⟩
  refine (mul_le_mul_of_nonneg_right far_integral_ge (exp_pos _).le).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  have hi := fun w => (continuousOn_farDensity (by norm_num : (0 : ℝ) < 3.5) w)
    |>.intervalIntegrable_of_Icc (μ := volume) (b := 6) (by norm_num)
  refine intervalIntegral.integral_mono_on (by norm_num) ((hi 4).mul_const _) (hi z) fun x hx => ?_
  rw [farDensity, farDensity, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (farWeight_nonneg hx.1)
  linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hz)]

end Scalar

open Scalar

/-- The subtracted integral is nonnegative at every parameter. -/
theorem scalarV_nonneg (z : ℝ) : 0 ≤ scalarV z := by
  refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
  have hx0 := far_pos hx.1
  apply mul_nonneg _ (exp_pos _).le
  exact nonneg_of_mul_nonneg_left ((farWeight_eq hx0).symm ▸ farWeight_nonneg hx.1) hx0

/-- Beyond the comparison point the far interval outweighs the two near intervals. -/
theorem antitoneOn_scalarU_sub_scalarV {q : ℝ} (hq : 1 ≤ q) :
    AntitoneOn (fun z => scalarU q z - scalarV z) (Ici (4 + log q / 4)) := by
  have hd : ∀ z ∈ Ici (4 + log q / 4), ∃ d, HasDerivAt (fun w => scalarU q w - scalarV w) d z ∧
      d ≤ 0 := by
    intro z hz
    obtain ⟨u, hu, hu'⟩ := hasDerivAt_scalarU_le hq hz
    have hz' : 4 ≤ z := le_trans (le_add_of_nonneg_right
      (div_nonneg (log_nonneg hq) (by norm_num))) hz
    obtain ⟨v, hv, hv'⟩ := hasDerivAt_scalarV_ge hz'
    exact ⟨u - v, hu.sub hv, sub_nonpos.mpr (hu'.trans ((mul_le_mul_of_nonneg_right
      (by norm_num : (392 : ℝ) ≤ 405) (exp_pos _).le).trans hv'))⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun z hz => (hd z hz).choose_spec.1.continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).choose_spec.1.differentiableAt.differentiableWithinAt)
    ?_
  intro z hz
  obtain ⟨d, hd', hd0⟩ := hd z (interior_subset hz)
  rwa [hd'.deriv]

/-- Scalar comparison for the crossing-rate estimate: the signed integral costs at most `563 q`.
The sign assumption on the parameter is retained for the candidate bound. -/
theorem scalarU_sub_scalarV_le {q z : ℝ} (hq : 1 ≤ q) (_hz : 0 ≤ z) :
    scalarU q z - scalarV z ≤ 563 * q := by
  rcases le_total z (4 + log q / 4) with hz | hz
  · exact (sub_le_self _ (scalarV_nonneg z)).trans
      ((monotone_scalarU hq hz).trans (scalarU_at_z0_le hq))
  · exact (antitoneOn_scalarU_sub_scalarV hq (mem_Ici.mpr le_rfl) hz hz).trans
      ((sub_le_self _ (scalarV_nonneg _)).trans (scalarU_at_z0_le hq))

end Percolation.CrossingRate
