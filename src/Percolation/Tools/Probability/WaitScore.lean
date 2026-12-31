/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpMoments
public import Percolation.Tools.Probability.HybridExpLaw

/-!
# Standardized shortfalls of exponential waiting times

The shortfall of the first `k` waits has a one-sided Gaussian moment bound.
Its positive part also bounds the linear term in the cost of changing the prefix rate.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory Real

namespace ProbabilityTheory

/-- The shortfall of the first `k` waits in units of the unit-rate standard deviation. -/
noncomputable def waitScore (k : ℕ) (W : ℕ → ℝ) : ℝ :=
  ((k : ℝ) - waitSum k W) / √k

/-- Express the standardized shortfall in terms of the arrival time. -/
theorem waitScore_apply (k : ℕ) (W : ℕ → ℝ) :
    waitScore k W = ((k : ℝ) - waitSum k W) / √k := rfl

/-- The empty prefix has score zero. -/
@[simp]
theorem waitScore_zero (W : ℕ → ℝ) : waitScore 0 W = 0 := by
  simp [waitScore]

/-- The first score is the centered shortfall of the first wait. -/
@[simp]
theorem waitScore_one (W : ℕ → ℝ) : waitScore 1 W = 1 - W 0 := by
  simp [waitScore, waitSum]

/-- The shortfall is measurable as a function of the sequence. -/
@[fun_prop]
theorem measurable_waitScore (k : ℕ) : Measurable (waitScore k) :=
  (measurable_const.sub (measurable_waitSum k)).div_const _

/-- The score update separates the previous shortfall from the new wait. -/
theorem waitScore_succ (k : ℕ) (W : ℕ → ℝ) :
    waitScore (k + 1) W = √((k : ℝ) / (k + 1)) * waitScore k W +
      (1 - W k) / √((k : ℝ) + 1) := by
  have h : √k * waitScore k W = (k : ℝ) - waitSum k W := by
    by_cases hk : k = 0
    · simp [hk]
    have hs : 0 < √k := by positivity
    rw [waitScore, mul_div_cancel₀ _ hs.ne']
  rw [waitScore_apply (k + 1), waitSum_succ, Nat.cast_add, Nat.cast_one,
    Real.sqrt_div (Nat.cast_nonneg k), div_mul_eq_mul_div, h, ← add_div]
  congr 1
  ring

/-- Increasing the waits can only decrease the score. -/
theorem waitScore_antitone (k : ℕ) : Antitone (waitScore k) := by
  intro W V h
  exact div_le_div_of_nonneg_right (sub_le_sub_left (sum_le_sum fun i _ => h i) _)
    (sqrt_nonneg _)

/-- An upper bound valid on all nonnegative sequences. -/
theorem waitScore_le_sqrt (k : ℕ) {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) : waitScore k W ≤ √k := by
  have h : 0 ≤ waitSum k W := sum_nonneg fun i _ => hW i
  exact (div_le_div_of_nonneg_right (sub_le_self _ h) (sqrt_nonneg _)).trans_eq Real.div_sqrt

/-- Positive exponential moments of the score exist at every positive rate. -/
theorem integrable_exp_mul_waitScore {v z : ℝ} (hv : 0 < v) (k : ℕ) (hz : 0 ≤ z) :
    Integrable (fun W => exp (z * waitScore k W)) (expSeqLaw v) := by
  have := isProbabilityMeasure_expSeqLaw hv
  refine (integrable_const (exp (z * √k))).mono' (by fun_prop) ?_
  filter_upwards [ae_expSeqLaw_pos hv] with W hW
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (waitScore_le_sqrt k fun i => (hW i).le) hz)

/-- Unit-rate standardized shortfalls have sub-Gaussian positive exponential moments. -/
theorem integral_exp_mul_waitScore_le {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 ≤ z) :
    ∫ W, exp (z * waitScore k W) ∂expSeqLaw 1 ≤ exp (z ^ 2 / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hscore (W : ℕ → ℝ) : waitScore k W = ∑ i ∈ range k, (√k)⁻¹ * (1 - W i) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_eq_div]
    rfl
  have hs : (∑ _i ∈ range k, ((√k)⁻¹) ^ 2) = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, inv_pow, sq_sqrt hk'.le, mul_inv_cancel₀ hk'.ne']
  simp_rw [hscore]
  simpa only [hs, mul_one] using expWait_mgf_le k (fun _ => (√k)⁻¹) (by intros; positivity) z hz

/-- Upper tail of the unit-rate shortfall. -/
theorem expSeqLaw_tail_waitScore_le {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (expSeqLaw 1).real {W | t < waitScore k W} ≤ exp (-(t ^ 2 / 2)) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
    (integrable_exp_mul_waitScore one_pos k ht) (exp (t ^ 2))
  have hsub : {W | t < waitScore k W} ⊆ {W | exp (t ^ 2) ≤ exp (t * waitScore k W)} := by
    intro W hW
    exact exp_le_exp.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left hW.le ht)
  apply le_of_mul_le_mul_left _ (exp_pos (t ^ 2))
  rw [← exp_add, show t ^ 2 + -(t ^ 2 / 2) = t ^ 2 / 2 by ring]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (exp_pos _).le).trans
    (h.trans (integral_exp_mul_waitScore_le hk ht))

private theorem neg_log_prefix_remainder {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) :
    -log (1 - u) ≤ u + (1 / 2 + u) * u ^ 2 := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (show |u| < 1 by rw [abs_of_nonneg hu]; linarith) 3)).1
  rw [abs_of_nonneg hu, sum_range_succ, sum_range_succ, sum_range_one] at h
  norm_num at h
  have hr : u ^ 4 / (1 - u) ≤ 2 / 3 * u ^ 3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - u)]
    linarith only [mul_nonneg (pow_nonneg hu 3) (show 0 ≤ 2 - 5 * u by linarith)]
  linarith only [h, hr]

/-- Bound the negative log likelihood of a thinned prefix by a multiple of the positive
shortfall and a quadratic cost. -/
theorem neg_log_prefixLikelihood_le {u B a c₁ : ℝ} {k : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) (hk : 1 ≤ k)
    (ha : u * √k ≤ a) (hc1 : (1 / 2 + u) * (u * √k) ^ 2 ≤ c₁) :
    -log (prefixLikelihood u B k) ≤ a * max (((k : ℝ) - B) / √k) 0 + c₁ := by
  have h : 0 < 1 - u := by linarith
  rw [prefixLikelihood, log_mul (exp_pos _).ne' (pow_pos h k).ne', log_exp, log_pow]
  have hs : 0 < √k := sqrt_pos.mpr (by exact_mod_cast hk)
  have hlin : u * ((k : ℝ) - B) ≤ a * max (((k : ℝ) - B) / √k) 0 := by
    calc
      _ = u * √k * (((k : ℝ) - B) / √k) := by rw [mul_assoc, mul_div_cancel₀ _ hs.ne']
      _ ≤ u * √k * max (((k : ℝ) - B) / √k) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (le_max_right _ _)
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg k)] at hc1
  linarith only [hlin, hc1, mul_le_mul_of_nonneg_left (neg_log_prefix_remainder hu0 hu1)
    (Nat.cast_nonneg (α := ℝ) k)]

end ProbabilityTheory
