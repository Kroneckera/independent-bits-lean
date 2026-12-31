/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Percolation.Tools.Analysis.ExpEstimates
public import Percolation.Tools.Analysis.ExpIntegral

/-!
# An upper bound at the scalar comparison point

The candidate estimate uses a cutoff `h = q^(-3/4) / 40`. At `z = 4 + (log q)/4`,
subtracting the two poles in the first integral of `scalarU` leaves a controlled exponential
remainder. The first and second terms cost at most `424 q` and `139 q`, respectively.
See `GUIDE.md` §8.
-/

@[expose] public section

/-! ### The second density in the scalar comparison -/

open Real Set

namespace Percolation.CrossingRate.Scalar

/-- The rational weight in the second integral is continuous away from the origin. -/
theorem continuousOn_weight {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => 2 / x ^ 3 - 0.2 / x) (Icc a b) := by
  have hn : ∀ x ∈ Icc a b, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
  exact (continuousOn_const.div (continuousOn_pow 3) fun x hx => pow_ne_zero 3 (hn x hx)).sub
    (continuousOn_const.div continuousOn_id hn)

private theorem weight_eq {x : ℝ} (hx : 0 < x) :
    2 / x ^ 3 - 0.2 / x = (2 - 0.2 * x ^ 2) / x ^ 3 := by field_simp

/-- The weight is nonnegative up to its zero at `√10`. -/
theorem weight_nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ √10) : 0 ≤ 2 / x ^ 3 - 0.2 / x := by
  rw [weight_eq hx]
  refine div_nonneg ?_ (by positivity)
  have hs := (le_sqrt hx.le (by norm_num : (0 : ℝ) ≤ 10)).mp hx'
  linarith only [hs]

private noncomputable def density (x : ℝ) :=
  (2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2)

private noncomputable def quartic (u : ℝ) := u ^ 4 - 15 * u ^ 2 + 14 * u - 2

private theorem hasDerivAt_density {x : ℝ} (hx : 0 < x) :
    HasDerivAt density (exp (4 * x - x ^ 2 / 2) * quartic (x - 1) / (5 * x ^ 4)) x := by
  have hw := ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx.ne')).sub
    ((hasDerivAt_const x (0.2 : ℝ)).div (hasDerivAt_id' x) hx.ne')
  have he := (((hasDerivAt_id' x).const_mul 4).sub ((hasDerivAt_pow 2 x).div_const 2)).exp
  refine (hw.mul he).congr_deriv ?_
  norm_num [quartic]
  field_simp
  ring

private theorem quartic_sub (u v : ℝ) :
    quartic u - quartic v = (u - v) * (14 - (u + v) * (15 - u ^ 2 - v ^ 2)) := by
  unfold quartic
  ring

private theorem quartic_nonpos_left {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 0.17) : quartic u ≤ 0 := by
  refine le_trans (b := quartic 0.17) ?_ (by norm_num [quartic])
  rw [← sub_nonpos, quartic_sub]
  refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sub_nonneg.mpr ?_)
  calc (u + 0.17) * (15 - u ^ 2 - 0.17 ^ 2) ≤ (u + 0.17) * 15 := by
          exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg u]) (by positivity)
    _ ≤ 14 := by linarith only [h']

private theorem quartic_nonpos_right {u : ℝ} (h : 0.81 ≤ u) (h' : u ≤ 2.17) :
    quartic u ≤ 0 := by
  refine le_trans (b := quartic 0.81) ?_ (by norm_num [quartic])
  rw [← sub_nonpos, quartic_sub]
  refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr ?_)
  have hs : u ^ 2 ≤ 2.17 ^ 2 := pow_le_pow_left₀ (by linarith) h' 2
  calc (14 : ℝ) ≤ 1.62 * 9 := by norm_num
    _ ≤ (u + 0.81) * (15 - u ^ 2 - 0.81 ^ 2) := by
      exact mul_le_mul (by linarith only [h]) (by linarith only [hs]) (by norm_num) (by linarith)

-- On the middle interval the quartic lies above the chord joining the two endpoints.
private theorem quartic_nonneg_middle {u : ℝ} (h : 0.18 ≤ u) (h' : u ≤ 0.8) :
    0 ≤ quartic u := by
  have hu : 0 ≤ u := by linarith only [h]
  have hc : 0 ≤ 15 - (u ^ 2 + (0.18 + 0.8) * u + (0.18 ^ 2 + 0.18 * 0.8 + 0.8 ^ 2)) := by
    linarith only [h', pow_le_pow_left₀ hu h' 2]
  have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')) hc
  unfold quartic
  linarith only [hprod, h']

private theorem density_antitoneOn {a b : ℝ} (ha : 0 < a)
    (hs : ∀ x ∈ Icc a b, quartic (x - 1) ≤ 0) : AntitoneOn density (Icc a b) := by
  have hd := fun x (hx : x ∈ Icc a b) => hasDerivAt_density (ha.trans_le hx.1)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hs x (interior_subset hx))) (by positivity)

private theorem density_antitone_tail : AntitoneOn density (Icc 1.81 3.17) := by
  refine density_antitoneOn (by norm_num) fun x hx => ?_
  exact quartic_nonpos_right (by linarith only [hx.1]) (by linarith only [hx.2])

private theorem density_monotone_middle : MonotoneOn density (Icc 1.18 1.8) := by
  have hd := fun x (hx : x ∈ Icc (1.18 : ℝ) 1.8) =>
    hasDerivAt_density (lt_of_lt_of_le (by norm_num) hx.1)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' : x ∈ Icc (1.18 : ℝ) 1.8 := interior_subset hx
  rw [(hd x hx').deriv]
  exact div_nonneg (mul_nonneg (exp_pos _).le
    (quartic_nonneg_middle (by linarith only [hx'.1]) (by linarith only [hx'.2]))) (by positivity)

-- A single numerical test covers both an endpoint (a = b) and a short bracket (a < b).
private theorem density_le_of_bracket {a b x M : ℝ} (n : ℕ) (r : ℝ)
    (ha : 0 < a) (hb : b ≤ 4) (ha' : a ^ 2 ≤ 10) (hx : x ∈ Icc a b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : 4 * b - b ^ 2 / 2 = n + r)
    (hM : (2 / a ^ 3 - 0.2 / a) * (2.719 ^ n *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * (5 / 96))) ≤ M) : density x ≤ M := by
  have hx0 := ha.trans_le hx.1
  have hnum : 0 ≤ 2 - 0.2 * a ^ 2 := by linarith only [ha']
  have hw : 2 / x ^ 3 - 0.2 / x ≤ 2 / a ^ 3 - 0.2 / a := by
    rw [weight_eq hx0, weight_eq ha]
    exact div_le_div₀ hnum (by linarith only [pow_le_pow_left₀ ha.le hx.1 2])
      (by positivity) (pow_le_pow_left₀ ha.le hx.1 3)
  have hn : exp n ≤ 2.719 ^ n := by
    rw [← mul_one (n : ℝ), exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) n
  have hfrac : exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * (5 / 96) := by
    have h := exp_bound' hr hr' (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  refine le_trans (mul_le_mul hw ?_ (exp_pos _).le ?_) hM
  · have hquad : 4 * x - x ^ 2 / 2 ≤ 4 * b - b ^ 2 / 2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx.2)
        (show 0 ≤ 8 - (x + b) by linarith only [hx.2, hb])]
    refine (exp_le_exp.mpr hquad).trans ?_
    rw [he, exp_add]
    exact mul_le_mul hn hfrac (exp_pos _).le (by positivity)
  · rw [weight_eq ha]
    exact div_nonneg hnum (by positivity)

private theorem density_one_le : density 1 ≤ 64 := by
  apply density_le_of_bracket (a := 1) (b := 1) 3 (1 / 2) <;> norm_num

private theorem density_le_first_bracket {x : ℝ} (hx : x ∈ Icc (1.17 : ℝ) 1.18) :
    density x ≤ 64 := by
  apply density_le_of_bracket 4 (119 / 5000) _ _ _ hx <;> norm_num

private theorem density_le_second_bracket {x : ℝ} (hx : x ∈ Icc (1.8 : ℝ) 1.81) :
    density x ≤ 64 := by
  apply density_le_of_bracket 5 (12039 / 20000) _ _ _ hx <;> norm_num

/-- At parameter `4` the second density is at most `64` on the full interval. -/
theorem second_integrand_le {x : ℝ} (hx : x ∈ Icc (1 : ℝ) (√10)) :
    (2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2) ≤ 64 := by
  change density x ≤ 64
  rcases le_total x 1.17 with h | h
  · have hanti : AntitoneOn density (Icc 1 1.17) :=
      density_antitoneOn one_pos fun t ht =>
        quartic_nonpos_left (sub_nonneg.mpr ht.1) (by linarith only [ht.2])
    exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hx.1, h⟩ hx.1).trans density_one_le
  rcases le_total x 1.18 with h' | h'
  · exact density_le_first_bracket ⟨h, h'⟩
  rcases le_total x 1.8 with hm | hm
  · exact (density_monotone_middle ⟨h', hm⟩ ⟨by norm_num, le_rfl⟩ hm).trans
      (density_le_second_bracket ⟨le_rfl, by norm_num⟩)
  rcases le_total x 1.81 with ht | ht
  · exact density_le_second_bracket ⟨hm, ht⟩
  have hu : x ≤ 3.17 := hx.2.trans (by norm_num [Real.sqrt_le_iff])
  exact (density_antitone_tail ⟨le_rfl, by norm_num⟩ ⟨ht, hu⟩ ht).trans
    (density_le_second_bracket ⟨by norm_num, le_rfl⟩)

private theorem density_tail_le {a x M : ℝ} (ha : 1.81 ≤ a) (hx : x ∈ Icc a (√10))
    (hM : density a ≤ M) : density x ≤ M := by
  have hu : x ≤ 3.17 := hx.2.trans (by norm_num [Real.sqrt_le_iff])
  exact (density_antitone_tail ⟨ha, hx.1.trans hu⟩ ⟨ha.trans hx.1, hu⟩ hx.1).trans hM

/-- The envelope improves to `47` from `5/2` onwards. -/
theorem second_integrand_le_of_five_halves {x : ℝ} (hx : x ∈ Icc (5 / 2 : ℝ) (√10)) :
    (2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2) ≤ 47 := by
  refine density_tail_le (by norm_num) hx ?_
  apply density_le_of_bracket (a := 5 / 2) (b := 5 / 2) 6 (7 / 8) <;> norm_num

/-- The envelope improves to `33` from `11/4` onwards. -/
theorem second_integrand_le_of_eleven_quarters {x : ℝ} (hx : x ∈ Icc (11 / 4 : ℝ) (√10)) :
    (2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2) ≤ 33 := by
  refine density_tail_le (by norm_num) hx ?_
  apply density_le_of_bracket (a := 11 / 4) (b := 11 / 4) 7 (7 / 32) <;> norm_num

/-- The envelope improves to `14` from `3` onwards. -/
theorem second_integrand_le_of_three {x : ℝ} (hx : x ∈ Icc (3 : ℝ) (√10)) :
    (2 / x ^ 3 - 0.2 / x) * exp (4 * x - x ^ 2 / 2) ≤ 14 := by
  refine density_tail_le (by norm_num) hx ?_
  apply density_le_of_bracket (a := 3) (b := 3) 7 (1 / 2) <;> norm_num

end Percolation.CrossingRate.Scalar

/-! ### Parameters and value at the comparison point -/

open Real Set MeasureTheory

namespace Percolation.CrossingRate

/-- The positive contribution to the scalar comparison, with cutoff `q^(-3/4) / 40`. -/
noncomputable def scalarU (q z : ℝ) : ℝ :=
  let h := q ^ (-(3 / 4 : ℝ)) / 40
  2 * (∫ x in h..1, (Real.exp (z * x) - 1) / x ^ 3) +
    ∫ x in (1 : ℝ)..√10, (2 / x ^ 3 - 0.2 / x) * Real.exp (z * x - x ^ 2 / 2)

/-- The contribution subtracted on the far interval of the scalar comparison. -/
noncomputable def scalarV (z : ℝ) : ℝ :=
  ∫ x in (3.5 : ℝ)..6, (0.2 / x - 2 / x ^ 3) * Real.exp (z * x - 0.501 * x ^ 2)

namespace Scalar

/-- A lower estimate for the exponential at an integer plus a nonnegative remainder. -/
theorem cubic_le_exp_add (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    2.718 ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6) ≤ exp (n + r) := by
  rw [exp_add]
  refine mul_le_mul (pow_le_exp_natCast n) ?_ (by positivity) (exp_pos _).le
  have h := sum_le_exp_of_nonneg hr 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

private theorem log_forty_le : log 40 ≤ 15 / 4 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := cubic_le_exp_add 3 (r := 3 / 4) (by norm_num)
  norm_num at h ⊢
  linarith only [h]

/-- Cutoff identities and the logarithmic cost of the simple pole, with `t = (log q)/4`. -/
theorem cutoff_bounds {q : ℝ} (hq : 1 ≤ q) :
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    let t := log q / 4
    0 < h ∧ h ≤ 1 ∧ h⁻¹ = 40 * exp (3 * t) ∧ log (1 / h) ≤ 15 / 4 * exp t := by
  intro h t
  have hq0 := one_pos.trans_le hq
  have ht : 0 ≤ t := div_nonneg (log_nonneg hq) (by norm_num)
  have hi : h⁻¹ = 40 * exp (3 * t) := by
    dsimp only [h, t]
    rw [inv_div, rpow_def_of_pos hq0, show log q * -(3 / 4) = -(3 * (log q / 4)) by ring,
      exp_neg, div_inv_eq_mul]
  refine ⟨by unfold h; positivity, ?_, hi, ?_⟩
  · exact (div_le_one (by norm_num : (0 : ℝ) < 40)).mpr
      ((rpow_le_one_of_one_le_of_nonpos hq (by norm_num)).trans (by norm_num))
  · rw [one_div, hi, log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith only [log_forty_le, add_one_le_exp t, ht]

private theorem cutoff_inv_le {q : ℝ} (hq : 1 ≤ q) :
    (q ^ (-(3 / 4 : ℝ)) / 40)⁻¹ ≤ 40 * q := by
  rw [(cutoff_bounds hq).2.2.1]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact (exp_le_exp.mpr (by linarith only [log_nonneg hq] : 3 * (log q / 4) ≤ log q)).trans_eq
    (exp_log (one_pos.trans_le hq))

private theorem enlargement_ratio_lt {q h : ℝ} (hq : 0 < q) (hi : h⁻¹ ≤ 40 * q) :
    exp (-(12 + log q)) / h < 1 / 4000 := by
  have he : (160000 : ℝ) < exp 12 := by
    have := pow_le_exp_natCast 12
    norm_num at this
    exact lt_of_lt_of_le (by norm_num) this
  rw [exp_neg, exp_add, exp_log hq, div_eq_mul_inv, mul_comm]
  calc h⁻¹ * (exp 12 * q)⁻¹ ≤ 40 * q * (exp 12 * q)⁻¹ := by gcongr
    _ = 40 / exp 12 := by field_simp
    _ < 1 / 4000 := (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [he])

end Scalar

open Scalar

/-- Endpoint, enlargement and logarithmic bounds for the candidate comparison. -/
theorem candidate_param_bounds {q : ℝ} (hq : 1 ≤ q) :
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    let t₀ := Real.exp (-(12 + Real.log q))
    (t₀ + h) / h ^ 2 < 41 * q ∧ 6 * t₀ / h < 0.0015 ∧ 0.2 * Real.log (6 / h) ≤ 2 * q := by
  intro h t₀
  have hq0 := one_pos.trans_le hq
  have hh : 0 < h := (cutoff_bounds hq).1
  have hi : h⁻¹ ≤ 40 * q := cutoff_inv_le hq
  have hr : t₀ / h < 1 / 4000 := enlargement_ratio_lt hq0 hi
  refine ⟨?_, ?_, ?_⟩
  · calc (t₀ + h) / h ^ 2 = (t₀ / h + 1) * h⁻¹ := by field_simp
      _ < (1 / 4000 + 1) * h⁻¹ := mul_lt_mul_of_pos_right (by gcongr) (by positivity)
      _ ≤ 41 * q := by linarith only [hi, hq0]
  · rw [mul_div_assoc]
    linarith only [hr]
  · have hlog : log 240 ≤ 6 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := pow_le_exp_natCast 6
      norm_num at this
      exact le_trans (by norm_num) this
    have hl : log (6 / h) ≤ log (240 * q) :=
      log_le_log (by positivity) (by rw [div_eq_mul_inv]; linarith only [hi])
    rw [log_mul (by norm_num) hq0.ne'] at hl
    linarith only [hl, hlog, log_le_sub_one_of_pos hq0, hq]

/-- Two-sided quadratic estimates for the logarithm on the enlargement interval. -/
theorem log_one_sub_bounds_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 0.0015) :
    -t - 0.501 * t ^ 2 ≤ Real.log (1 - t) ∧ Real.log (1 - t) ≤ -t - t ^ 2 / 2 := by
  have ht : t < 1 := ht1.trans_lt (by norm_num)
  have h := abs_log_sub_add_sum_range_le (by rwa [abs_of_nonneg ht0] : |t| < 1) 3
  rw [abs_of_nonneg ht0] at h
  norm_num [Finset.sum_range_succ] at h
  have hr : t ^ 4 / (1 - t) ≤ t ^ 3 / 3 := by
    rw [div_le_iff₀ (sub_pos.mpr ht)]
    linarith only [mul_nonneg (pow_nonneg ht0 3) (show 0 ≤ 1 - 4 * t by linarith only [ht1])]
  obtain ⟨hl, hu⟩ := abs_le.mp (h.trans hr)
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_right ht1 (sq_nonneg t)]
  · linarith only [hu]

namespace Scalar

/-- Integrate a majorant with a double pole, a simple pole and a remainder of bounded integral.
Both the first term of `scalarU` and its derivative have this form. -/
theorem integral_le_of_poles {h a b c M : ℝ} {f R : ℝ → ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hf : ContinuousOn f (Icc h 1)) (hR : ContinuousOn R (Icc h 1)) (hc : 0 ≤ c)
    (hM : (∫ x in h..1, R x) ≤ M)
    (hle : ∀ x ∈ Icc h 1, f x ≤ a * (x ^ 2)⁻¹ + b * x⁻¹ + c * R x) :
    (∫ x in h..1, f x) ≤ a * (h⁻¹ - 1) + b * log (1 / h) + c * M := by
  have hn : ∀ x ∈ Icc h 1, x ≠ 0 := fun _ hx => (hh.trans_le hx.1).ne'
  have hi : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume h 1 :=
    ((continuousOn_pow 2).inv₀ (s := Icc h 1) fun x hx => pow_ne_zero 2 (hn x hx))
      |>.intervalIntegrable_of_Icc hh'
  have hj : IntervalIntegrable (fun x : ℝ => x⁻¹) volume h 1 :=
    (continuousOn_id.inv₀ hn).intervalIntegrable_of_Icc hh'
  have i := (hi.const_mul a).add (hj.const_mul b)
  have j := (hR.intervalIntegrable_of_Icc (μ := volume) hh').const_mul c
  have hcomp := intervalIntegral.integral_mono_on hh' (hf.intervalIntegrable_of_Icc hh')
    (i.add j) hle
  rw [intervalIntegral.integral_add i j,
    intervalIntegral.integral_add (hi.const_mul a) (hj.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, Real.integral_inv_sq hh hh',
    integral_inv_of_pos hh one_pos, inv_one] at hcomp
  exact hcomp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hc))

private theorem first_integrand_le {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) (hx' : x ≤ 1) :
    let z := 4 + log q / 4
    (exp (z * x) - 1) / x ^ 3 ≤ z * (x ^ 2)⁻¹ + z ^ 2 / 2 * x⁻¹ +
      q * ((exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3) := by
  intro z
  have hL := log_nonneg hq
  have hz : 4 ≤ z := le_add_of_nonneg_right (by positivity)
  have hc : (z / 4) ^ 3 * exp ((z - 4) * x) ≤ q := by
    rw [show z / 4 = 1 + log q / 16 by unfold z; ring, show z - 4 = log q / 4 by
      unfold z; ring]
    refine le_trans ?_ ((coef_le hL).trans_eq (exp_log (one_pos.trans_le hq)))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hx'))
      (by positivity)
  calc (exp (z * x) - 1) / x ^ 3 = z * (x ^ 2)⁻¹ + z ^ 2 / 2 * x⁻¹ +
          (exp (z * x) - 1 - z * x - (z * x) ^ 2 / 2) / x ^ 3 := by field_simp; ring
    _ ≤ _ := add_le_add le_rfl
      ((R3_scale hx hz).trans (mul_le_mul_of_nonneg_right hc (R3_4x_nonneg hx.le)))

private theorem first_integral_le {q h : ℝ} (hq : 1 ≤ q) (hh : 0 < h) (hh' : h ≤ 1) :
    let z := 4 + log q / 4
    (∫ x in h..1, (exp (z * x) - 1) / x ^ 3) ≤
      z * (h⁻¹ - 1) + z ^ 2 / 2 * log (1 / h) + q * 22 := by
  intro z
  have hn : ∀ x ∈ Icc h 1, x ^ 3 ≠ 0 := fun _ hx => pow_ne_zero 3 (hh.trans_le hx.1).ne'
  refine integral_le_of_poles hh hh' ?_ ?_ (zero_le_one.trans hq) (int_R3_4x_le hh hh')
    (fun x hx => first_integrand_le hq (hh.trans_le hx.1) hx.2)
  · exact ContinuousOn.div (by fun_prop) (continuousOn_pow 3) hn
  · exact ContinuousOn.div (by fun_prop) (continuousOn_pow 3) hn

private theorem pole_costs_le {t h : ℝ} (ht : 0 ≤ t) (hi : h⁻¹ = 40 * exp (3 * t))
    (hl : log (1 / h) ≤ 15 / 4 * exp t) :
    (4 + t) * (h⁻¹ - 1) + (4 + t) ^ 2 / 2 * log (1 / h) ≤ 190 * exp (4 * t) := by
  have hz : 4 + t ≤ 4 * exp t := by linarith only [add_one_le_exp t, ht]
  have hlin : (4 + t) * (h⁻¹ - 1) ≤ 160 * exp (4 * t) := by
    rw [hi]
    calc (4 + t) * (40 * exp (3 * t) - 1) ≤ (4 + t) * (40 * exp (3 * t)) := by
            exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
      _ ≤ 4 * exp t * (40 * exp (3 * t)) := by gcongr
      _ = 160 * exp (4 * t) := by rw [show 4 * t = t + 3 * t by ring, exp_add]; ring
  have hquad : (4 + t) ^ 2 / 2 * log (1 / h) ≤ 30 * exp (4 * t) := by
    calc (4 + t) ^ 2 / 2 * log (1 / h) ≤ (4 + t) ^ 2 / 2 * (15 / 4 * exp t) := by gcongr
      _ ≤ (4 * exp t) ^ 2 / 2 * (15 / 4 * exp t) := by gcongr
      _ = 30 * exp (3 * t) := by rw [show 3 * t = t + (t + t) by ring, exp_add, exp_add]; ring
      _ ≤ 30 * exp (4 * t) := by gcongr; norm_num
  linarith only [hlin, hquad]

private theorem first_term_le {q : ℝ} (hq : 1 ≤ q) :
    2 * (∫ x in (q ^ (-(3 / 4 : ℝ)) / 40)..1, (exp ((4 + log q / 4) * x) - 1) / x ^ 3) ≤
      424 * q := by
  obtain ⟨hh, hh', hi, hl⟩ := cutoff_bounds hq
  have hp := pole_costs_le (div_nonneg (log_nonneg hq) (by norm_num)) hi hl
  rw [show 4 * (log q / 4) = log q by ring, exp_log (one_pos.trans_le hq)] at hp
  have h := first_integral_le hq hh hh'
  dsimp only at h
  linarith only [h, hp]

private theorem second_term_le {q : ℝ} (hq : 1 ≤ q) :
    (∫ x in (1 : ℝ)..√10, (2 / x ^ 3 - 0.2 / x) * exp ((4 + log q / 4) * x - x ^ 2 / 2)) ≤
      139 * q := by
  have hq0 := one_pos.trans_le hq
  have hL := log_nonneg hq
  have ha : (1 : ℝ) ≤ √10 := one_le_sqrt.mpr (by norm_num)
  have hb : √10 ≤ 3.17 := by norm_num [Real.sqrt_le_iff]
  calc _ ≤ ∫ _x in (1 : ℝ)..√10, 64 * q := by
          refine intervalIntegral.integral_mono_on ha ?_ intervalIntegrable_const fun x hx => ?_
          · exact ((continuousOn_weight one_pos).mul (Continuous.continuousOn (by fun_prop)))
              |>.intervalIntegrable_of_Icc ha
          · rw [add_mul, add_sub_right_comm, exp_add, ← mul_assoc]
            refine mul_le_mul (second_integrand_le hx) ?_ (exp_pos _).le (by norm_num)
            refine le_trans (exp_le_exp.mpr ?_) (exp_log hq0).le
            linarith only [mul_le_mul_of_nonneg_left (hx.2.trans hb) hL, hL]
    _ = (√10 - 1) * (64 * q) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 139 * q := by linarith only [mul_le_mul_of_nonneg_right hb hq0.le, hq0]

end Scalar

/-- At the comparison point, the two contributions to `scalarU` cost at most `563 q`. -/
theorem scalarU_at_z0_le {q : ℝ} (hq : 1 ≤ q) :
    scalarU q (4 + Real.log q / 4) ≤ 563 * q := by
  exact (add_le_add (first_term_le hq) (second_term_le hq)).trans_eq (by ring)

end Percolation.CrossingRate
