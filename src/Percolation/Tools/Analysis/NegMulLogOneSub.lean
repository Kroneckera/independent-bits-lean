/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The function `(1 - x) log (1 / (1 - x))`

Mathlib-only tool. The function `x ↦ negMulLog (1 - x)`, that is `(1 - x) log (1 / (1 - x))`, on
`[0, 1]`:

* `Percolation.concaveOn_negMulLog_one_sub`: it is concave.
* `Percolation.convexOn_negMulLog_one_sub_mul`: for `0 ≤ r ≤ 1` the difference
  `negMulLog (1 - r x) - r negMulLog (1 - x)` is a convex function of `x`.
* `Percolation.mul_exp_mul_negMulLog_one_sub_le`: this difference is at least
  `r (exp ((1 - r) x / 2) - 1) negMulLog (1 - x)`.
* `Percolation.negMulLog_one_sub_le_mul_exp`: the function is at most `x exp (-x / 2)`.

The last two hold because `negMulLog (1 - x) / x` times `exp (x / 2)` is nonincreasing.
-/

@[expose] public section

open Real Set

namespace Percolation

/-- `x ↦ (1 - x) log (1 / (1 - x))` is concave on `[0, 1]`. -/
theorem concaveOn_negMulLog_one_sub : ConcaveOn ℝ (Icc 0 1) fun x => negMulLog (1 - x) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  have h := concaveOn_negMulLog.2 (x := 1 - x) (y := 1 - y) (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2)
    hs ht hst
  refine h.trans_eq (congrArg negMulLog ?_)
  simp only [smul_eq_mul]
  linear_combination hst

/-- The derivative of `x ↦ (1 - r x) log (1 / (1 - r x))` at a point with `r x ≠ 1`. -/
theorem hasDerivAt_negMulLog_one_sub_mul (r : ℝ) {x : ℝ} (hx : 1 - r * x ≠ 0) :
    HasDerivAt (fun x => negMulLog (1 - r * x)) (r * (log (1 - r * x) + 1)) x := by
  have h := (hasDerivAt_negMulLog hx).comp x (((hasDerivAt_id x).const_mul r).const_sub 1)
  refine h.congr_deriv ?_
  ring

/-- For `0 ≤ r ≤ 1` the function `x ↦ negMulLog (1 - r x) - r negMulLog (1 - x)` is convex on
`[0, 1]`. -/
theorem convexOn_negMulLog_one_sub_mul {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ConvexOn ℝ (Icc 0 1) fun x => negMulLog (1 - r * x) - r * negMulLog (1 - x) := by
  have hr : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → 0 < 1 - r * x := fun {x} hx => by
    have := mul_le_of_le_one_left hx.1.le hr₁
    linarith [hx.2]
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun x => negMulLog (1 - r * x) - r * negMulLog (1 - x))
      (r * (log (1 - r * x) - log (1 - x))) x := fun x hx => by
    have h1 := hasDerivAt_negMulLog_one_sub_mul 1 (x := x) (by linarith [hx.2])
    simp only [one_mul] at h1
    exact ((hasDerivAt_negMulLog_one_sub_mul r (hr hx).ne').sub (h1.const_mul r)).congr_deriv
      (by ring)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) ?_ ?_ ?_
  · fun_prop
  · rw [interior_Icc]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    refine mul_le_mul_of_nonneg_left ?_ hr₀
    have hx' : 0 < 1 - x := sub_pos.2 hx.2
    have hy' : 0 < 1 - y := sub_pos.2 hy.2
    rw [← log_div (hr hx).ne' hx'.ne', ← log_div (hr hy).ne' hy'.ne']
    refine log_le_log (div_pos (hr hx) hx') ?_
    rw [div_le_div_iff₀ hx' hy']
    linarith [mul_nonneg (sub_nonneg.2 hr₁) (sub_nonneg.2 hxy)]

/-- `x + x ^ 2 / 2 ≤ log (1 / (1 - x))` for `0 ≤ x < 1`: two terms of the series. -/
theorem add_sq_div_two_le_neg_log_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    x + x ^ 2 / 2 ≤ -log (1 - x) := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx₁⟩))
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- `negMulLog (1 - x) * exp (x / 2) / x` is nonincreasing on `(0, 1)`. -/
theorem antitoneOn_negMulLog_one_sub_mul_exp_div :
    AntitoneOn (fun x => negMulLog (1 - x) * exp (x / 2) / x) (Ioo 0 1) := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => negMulLog (1 - x) * exp (x / 2) / x)
      ((((log (1 - x) + 1) * exp (x / 2) + negMulLog (1 - x) * (exp (x / 2) * (1 / 2))) * x -
        negMulLog (1 - x) * exp (x / 2) * 1) / x ^ 2) x := fun x hx => by
    have h1 := hasDerivAt_negMulLog_one_sub_mul 1 (x := x) (by linarith [hx.2])
    simp only [one_mul] at h1
    exact (h1.mul ((hasDerivAt_id x).div_const 2).exp).div (hasDerivAt_id x) hx.1.ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioo]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hd x hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    have hL := add_sq_div_two_le_neg_log_one_sub hx.1.le hx.2
    have hc : 0 ≤ 1 - x / 2 + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    have h := mul_le_mul_of_nonneg_right hL hc
    have h3 : 0 ≤ x ^ 3 := pow_nonneg hx.1.le 3
    have h4 : 0 ≤ x ^ 4 := pow_nonneg hx.1.le 4
    have key : (log (1 - x) + 1) * x + negMulLog (1 - x) * (1 / 2) * x - negMulLog (1 - x) ≤ 0 := by
      rw [negMulLog]
      linarith
    calc _ = ((log (1 - x) + 1) * x + negMulLog (1 - x) * (1 / 2) * x - negMulLog (1 - x)) *
          exp (x / 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg key (exp_pos _).le

/-- `r exp ((1 - r) x / 2) negMulLog (1 - x) ≤ negMulLog (1 - r x)` for `r` and `x` in `[0, 1]`. -/
theorem mul_exp_mul_negMulLog_one_sub_le {r x : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hx₀ : 0 ≤ x)
    (hx₁ : x ≤ 1) :
    r * exp ((1 - r) * x / 2) * negMulLog (1 - x) ≤ negMulLog (1 - r * x) := by
  have hrx : r * x ≤ x := mul_le_of_le_one_left hx₀ hr₁
  have hnn : 0 ≤ negMulLog (1 - r * x) :=
    negMulLog_nonneg (by linarith) (by linarith [mul_nonneg hr₀ hx₀])
  rcases hr₀.eq_or_lt with rfl | hr
  · simp
  rcases hx₀.eq_or_lt with rfl | hx
  · simp
  rcases hx₁.eq_or_lt with rfl | hx1
  · simpa using hnn
  have hpos := mul_pos hr hx
  have h := antitoneOn_negMulLog_one_sub_mul_exp_div ⟨hpos, hrx.trans_lt hx1⟩ ⟨hx, hx1⟩ hrx
  simp only at h
  rw [div_le_div_iff₀ hx hpos] at h
  have he : exp (x / 2) = exp ((1 - r) * x / 2) * exp (r * x / 2) := by
    rw [← exp_add]
    ring_nf
  rw [he] at h
  refine le_of_mul_le_mul_right ?_ (mul_pos hx (exp_pos (r * x / 2)))
  linarith

/-- `negMulLog (1 - x) ≤ x` for `x ≤ 1`. -/
theorem negMulLog_one_sub_le {x : ℝ} (hx : x ≤ 1) : negMulLog (1 - x) ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hx' : 0 < 1 - x := sub_pos.2 hx
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 hx')) hx'.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ hx'.ne'] at h
  rw [negMulLog]
  linarith

/-- `negMulLog (1 - x) ≤ x exp (-x / 2)` for `x` in `[0, 1]`. -/
theorem negMulLog_one_sub_le_mul_exp {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    negMulLog (1 - x) ≤ x * exp (-x / 2) := by
  -- let `r → 0` in the last inequality but one
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, exp ((1 - r) * x / 2) * negMulLog (1 - x) ≤ x := fun r hr => by
    have h1 := mul_exp_mul_negMulLog_one_sub_le hr.1.le hr.2.le hx₀ hx₁
    have h2 := negMulLog_one_sub_le ((mul_le_of_le_one_left hx₀ hr.2.le).trans hx₁)
    refine le_of_mul_le_mul_left ?_ hr.1
    linarith
  have hlim : Filter.Tendsto (fun r => exp ((1 - r) * x / 2) * negMulLog (1 - x))
      (nhdsWithin 0 (Ioi 0)) (nhds (exp ((1 - 0) * x / 2) * negMulLog (1 - x))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) key)
  have he : exp ((1 - 0) * x / 2) * exp (-x / 2) = 1 := by
    rw [← exp_add, show (1 - 0) * x / 2 + -x / 2 = 0 by ring, exp_zero]
  calc negMulLog (1 - x) = exp ((1 - 0) * x / 2) * negMulLog (1 - x) * exp (-x / 2) := by
        rw [mul_right_comm, he, one_mul]
    _ ≤ x * exp (-x / 2) := mul_le_mul_of_nonneg_right h (exp_pos _).le

end Percolation
