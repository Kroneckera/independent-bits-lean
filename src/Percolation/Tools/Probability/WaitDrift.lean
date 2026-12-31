/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A Lyapunov inequality for standardized waiting times

For one logarithmic window, the exponential moment of the next score is bounded
by an exponential with a contracted argument and a variance correction. We show
that this bound, plus a constant, absorbs the compensated cost of the current score.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Real

namespace ProbabilityTheory

/-- Logarithmic length of the window between levels `k - 1` and `k`. -/
noncomputable def winLen (k : ℕ) : ℝ := log ((k : ℝ) / (k - 1)) / 2

/-- Window length as a difference of log endpoints. -/
theorem winLen_eq_log_sub {k : ℕ} (hk : 2 ≤ k) :
    winLen k = (log (k : ℝ) - log ((k : ℝ) - 1)) / 2 := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [winLen, log_div (by linarith) (by linarith)]

/-- Elementary two-sided bounds for the window length. -/
theorem winLen_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 / (2 * (k : ℝ)) ≤ winLen k ∧ winLen k ≤ 1 / (2 * ((k : ℝ) - 1)) := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hk₁ : 0 < (k : ℝ) - 1 := by linarith
  have hpos := div_pos hk₀ hk₁
  have lo := one_sub_inv_le_log_of_pos hpos
  have hi := log_le_sub_one_of_pos hpos
  rw [inv_div, show 1 - ((k : ℝ) - 1) / k = 1 / k by field_simp; ring] at lo
  rw [show (k : ℝ) / (k - 1) - 1 = 1 / ((k : ℝ) - 1) by field_simp; ring] at hi
  unfold winLen
  rw [← one_div_mul_one_div, ← one_div_mul_one_div]
  constructor <;> linarith

/-- The lower endpoint is at least two, and every window is short, from the
six-millionth level onwards. -/
theorem winLen_small {k : ℕ} (hk : 6 * 10 ^ 6 ≤ k) :
    2 ≤ k ∧ winLen k ≤ 1 / 1000 := by
  have h : (6 * 10 ^ 6 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (2 : ℝ) ≤ k := by linarith
  have hk₂ : 2 ≤ k := by exact_mod_cast h₂
  exact ⟨hk₂, (winLen_bounds hk₂).2.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith))⟩

/- Both signs of the score use the same envelope: take the maximum of
`y * exp (-(1-u)*y)` before estimating the increment of the exponential. -/
private theorem exp_window_sub_one_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 1000) (y : ℝ) :
    exp (u * y) - 1 ≤ 37 / 100 * u * exp y := by
  have hmax : y * exp (-((1 - u) * y)) ≤ 37 / 100 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 - u by linarith)
    rw [← mul_assoc]
    refine (mul_exp_neg_le_exp_neg_one _).trans ?_
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm _ (exp 1)]
    have h : (271 : ℝ) / 100 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 271 / 100 * (999 / 1000 * (37 / 100)))
      (mul_le_mul h (by linarith) (by norm_num) (exp_pos _).le)
  have hinc : exp (u * y) - 1 ≤ u * y * exp (u * y) := by
    have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (u * y)) (exp_pos (u * y)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith only [h]
  have hmul := mul_le_mul_of_nonneg_right hmax (exp_pos y).le
  rw [mul_assoc, ← exp_add, show -((1 - u) * y) + y = u * y by ring] at hmul
  exact hinc.trans (by linarith only [mul_le_mul_of_nonneg_left hmul hu])

private theorem exp_discount_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 100) :
    exp (-t) ≤ 1 - 99 / 100 * t := by
  have h := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |-t| ≤ 1 by rw [abs_neg, abs_of_nonneg ht]; linarith))).2
  linarith only [h, mul_le_mul_of_nonneg_left ht' ht]

private theorem drift_nonpos {u d δ x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 1000)
    (hd : 1 - u ≤ d) (hδ : δ ≤ u) (hx : x ≤ 0) :
    exp (u * (0 - 1052 / 1000)) * (exp (d * x + δ) + 38 / 100) ≤ exp x + 38 / 100 := by
  have ha : exp (u * (0 - 1052 / 1000) + (d * x + δ)) ≤ exp x + 37 / 100 * u := by
    have h := mul_le_mul_of_nonneg_left (exp_window_sub_one_le hu hu' (-x)) (exp_pos x).le
    rw [mul_sub, ← exp_add, mul_one, mul_left_comm, ← exp_add, add_neg_cancel,
      exp_zero, mul_one] at h
    refine (exp_le_exp.mpr ?_).trans (sub_le_iff_le_add'.mp h)
    linarith only [mul_le_mul_of_nonpos_right hd hx, hδ, hu]
  have hb := exp_discount_le (t := u * (1052 / 1000)) (by positivity) (by linarith)
  rw [mul_add, ← exp_add]
  rw [zero_sub, mul_neg] at ha ⊢
  linarith only [ha, hb, hu]

private theorem drift_pos {u d δ x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 1000)
    (he : (u - (1 - d)) * x ≤ u / 1000) (hδ : δ ≤ u) :
    exp (u * (x - 1052 / 1000)) * (exp (d * x + δ) + 38 / 100) ≤ exp x + 38 / 100 := by
  have ha : exp (u * (x - 1052 / 1000) + (d * x + δ)) ≤
      exp x * (1 - 99 / 100 * (51 / 1000 * u)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_discount_le (by positivity)
      (by linarith)) (exp_pos x).le)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [he, hδ])
  have hb : exp (x - 1052 / 1000) ≤ 35 / 100 * exp x := by
    have hlo : 1 ≤ 35 / 100 * exp (1052 / 1000) := by
      linarith only [Real.exp_one_mul_le_exp (x := 1052 / 1000), exp_one_gt_d9]
    rw [exp_sub, div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hlo (exp_pos x).le]
  have hc := (exp_window_sub_one_le hu hu' (x - 1052 / 1000)).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [mul_add, ← exp_add]
  linarith only [ha, hc, mul_nonneg hu (exp_pos x).le]

/- The contraction lies between the tangents obtained from consecutive indices. -/
private theorem contraction_bounds {t : ℝ} (ht : 0 < t) :
    1 - 1 / (2 * t) ≤ √(t / (t + 1)) ∧ √(t / (t + 1)) ≤ 1 - 1 / (2 * (t + 1)) := by
  set d := √(t / (t + 1))
  have hd : d ^ 2 * (t + 1) = t := by rw [sq_sqrt (by positivity), div_mul_cancel₀ _
    (by positivity)]
  have hd₁ : d ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one₀ (by positivity)]; linarith)
  have hd₀ : 0 ≤ d := sqrt_nonneg _
  have hs : d ^ 2 ≤ d := pow_le_of_le_one hd₀ hd₁ (by norm_num)
  have h₁ : 2 * t ≤ (1 + d) * (t + 1) := by
    linarith only [hd, mul_le_mul_of_nonneg_right hs (show 0 ≤ t + 1 by positivity)]
  have h₂ : (1 + d) * (t + 1) ≤ 2 * (t + 1) := by gcongr; linarith
  have h₀ := sub_nonneg.mpr hd₁
  constructor
  · rw [sub_le_comm, le_div_iff₀ (by positivity)]
    linarith only [hd, mul_le_mul_of_nonneg_left h₁ h₀]
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith only [hd, mul_le_mul_of_nonneg_left h₂ h₀]

private theorem contraction_error {t u d : ℝ} (ht : 6 * 10 ^ 6 ≤ t) (hu : 0 ≤ u)
    (hu' : u ≤ 1 / (2 * (t - 1))) (hd : d ≤ 1 - 1 / (2 * (t + 1))) :
    (u - (1 - d)) * √t ≤ u / 1000 := by
  rw [le_div_iff₀ (by linarith : 0 < 2 * (t - 1))] at hu'
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < 2 * (t + 1))] at hd
  have he : u - (1 - d) ≤ 2 * u / (t + 1) := by
    rw [le_div_iff₀ (by linarith : 0 < t + 1)]
    linarith only [hu', hd]
  refine (mul_le_mul_of_nonneg_right he (sqrt_nonneg t)).trans ?_
  have hs : 2000 ≤ √t := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h : 2000 * √t ≤ t + 1 := by
    linarith only [mul_le_mul_of_nonneg_right hs (sqrt_nonneg t), sq_sqrt (by linarith : 0 ≤ t)]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h hu]

/-- Compensated one-step drift for the potential `exp x + 0.38`. The exponent on the
left includes the variance bound for the new wait. -/
theorem exp_mul_waitScore_drift_le {k : ℕ} (hk : 6 * 10 ^ 6 ≤ k) {x : ℝ} (hx : x ≤ √k) :
    exp (winLen k * (max x 0 - 1052 / 1000)) *
      (exp (√((k : ℝ) / (k + 1)) * x + 1 / (2 * ((k : ℝ) + 1))) + 38 / 100) ≤
        exp x + 38 / 100 := by
  have ht : (6 * 10 ^ 6 : ℝ) ≤ k := by exact_mod_cast hk
  have ht₀ : (0 : ℝ) < k := by linarith
  obtain ⟨hk₂, hu'⟩ := winLen_small hk
  obtain ⟨hlo, hhi⟩ := winLen_bounds hk₂
  have hu : 0 ≤ winLen k := le_trans (by positivity) hlo
  obtain ⟨hd, hd'⟩ := contraction_bounds ht₀
  have hdu := (sub_le_sub_left hlo 1).trans hd
  have hδ := (one_div_le_one_div_of_le (by positivity : 0 < 2 * (k : ℝ))
    (by linarith : 2 * (k : ℝ) ≤ 2 * ((k : ℝ) + 1))).trans hlo
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]
    exact drift_nonpos hu hu' hdu hδ h
  · rw [max_eq_left h]
    exact drift_pos hu hu' ((mul_le_mul_of_nonneg_left hx (by linarith only [hdu])).trans
      (contraction_error ht hu hhi hd')) hδ

end ProbabilityTheory
