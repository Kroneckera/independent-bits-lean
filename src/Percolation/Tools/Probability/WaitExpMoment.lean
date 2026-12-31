/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.WaitScore
public import Percolation.Tools.Probability.WaitLevels

/-!
# Exponential moment of the integrated positive waiting-time score

Multiplying by the potential `exp x + 0.38` makes the compensated discrete moment
nonincreasing. We include the last window in the induction and then discard its terminal
potential. Scaling the sequence gives the result for all rates in `(0, 1]`.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace ProbabilityTheory

private theorem lintegral_exp_mul_waitScore_le {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ W, ENNReal.ofReal (exp (z * waitScore k W)) ∂expSeqLaw 1 ≤
      ENNReal.ofReal (exp (z ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_waitScore one_pos k hz)
    (ae_of_all _ fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (integral_exp_mul_waitScore_le hk hz)

private theorem lintegral_exp_innovation_le (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (exp ((1 - x) / √((n : ℝ) + 1))) ∂expMeasure 1 ≤
      ENNReal.ofReal (exp (1 / (2 * ((n : ℝ) + 1)))) := by
  rw [← map_eval_expSeqLaw one_pos 0, lintegral_map (by fun_prop) (measurable_pi_apply 0)]
  have h := lintegral_exp_mul_waitScore_le (k := 1) le_rfl
    (show 0 ≤ (√((n : ℝ) + 1))⁻¹ by positivity)
  simp only [waitScore_one, inv_mul_eq_div, inv_pow, sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)] at h
  rwa [one_div, mul_inv_rev, ← div_eq_mul_inv]

private abbrev history (n : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance

private theorem measurable_waitScore_history {k n : ℕ} (hkn : k ≤ n) :
    Measurable[history n] (waitScore k) := by
  unfold waitScore waitSum
  refine (measurable_const.sub (Finset.measurable_sum _ fun i hi => ?_)).div_const _
  exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio n) =>
    MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) i
    ((mem_range.mp hi).trans_le hkn))

/- Integrate only the next innovation. No integrability of the history weight is needed. -/
private theorem lintegral_next_potential_le (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable[history n] F) :
    ∫⁻ W, F W * ENNReal.ofReal (exp (waitScore (n + 1) W) + 38 / 100) ∂expSeqLaw 1 ≤
      ∫⁻ W, F W * ENNReal.ofReal (exp (√((n : ℝ) / (n + 1)) * waitScore n W +
        1 / (2 * ((n : ℝ) + 1))) + 38 / 100) ∂expSeqLaw 1 := by
  have hle : history n ≤ MeasurableSpace.pi :=
    iSup₂_le fun i _ => (measurable_pi_apply i).comap_le
  have hm : Measurable fun W => F W * ENNReal.ofReal (38 / 100) :=
    (hF.mono hle le_rfl).mul measurable_const
  simp_rw [ENNReal.ofReal_add (exp_pos _).le (by positivity : (0 : ℝ) ≤ 38 / 100),
    mul_add (F _)]
  rw [lintegral_add_right _ hm, lintegral_add_right _ hm]
  refine add_le_add_left ?_ _
  simp_rw [waitScore_succ, exp_add, ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc]
  have hA : Measurable[history n] (fun W => F W * ENNReal.ofReal
      (exp (√((n : ℝ) / (n + 1)) * waitScore n W))) :=
    hF.mul (measurable_const.mul (measurable_waitScore_history le_rfl)).exp.ennreal_ofReal
  have hg : Measurable fun x : ℝ => ENNReal.ofReal (exp ((1 - x) / √((n : ℝ) + 1))) :=
    by fun_prop
  rw [lintegral_mul_coord_eq n hA hg, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left (lintegral_exp_innovation_le n) zero_le

/-- Compensated cost of the completed windows before `n`. -/
private noncomputable def windowCost (m n : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Ico m n, winLen k * (max (waitScore k W) 0 - 1052 / 1000)

private theorem windowCost_succ {m n : ℕ} (h : m ≤ n) (W : ℕ → ℝ) :
    windowCost m (n + 1) W = windowCost m n W +
      winLen n * (max (waitScore n W) 0 - 1052 / 1000) :=
  sum_Ico_succ_top h _

private theorem measurable_windowCost (m n : ℕ) : Measurable (windowCost m n) := by
  unfold windowCost
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul
    (((measurable_waitScore k).max measurable_const).sub measurable_const)

private theorem measurable_windowCost_history (m n : ℕ) :
    Measurable[history n] (windowCost m (n + 1)) := by
  unfold windowCost
  refine Finset.measurable_sum _ fun k hk => measurable_const.mul
    (((measurable_waitScore_history ?_).max measurable_const).sub measurable_const)
  exact Nat.lt_succ_iff.mp (mem_Ico.mp hk).2

private theorem lintegral_window_step {m n : ℕ} (hn : 6 * 10 ^ 6 ≤ n) (hmn : m ≤ n) :
    ∫⁻ W, ENNReal.ofReal (exp (windowCost m (n + 1) W)) *
        ENNReal.ofReal (exp (waitScore (n + 1) W) + 38 / 100) ∂expSeqLaw 1 ≤
      ∫⁻ W, ENNReal.ofReal (exp (windowCost m n W)) *
        ENNReal.ofReal (exp (waitScore n W) + 38 / 100) ∂expSeqLaw 1 := by
  refine (lintegral_next_potential_le n
    (measurable_windowCost_history m n).exp.ennreal_ofReal).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_expSeqLaw_pos one_pos] with W hW
  rw [windowCost_succ hmn, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (exp_mul_waitScore_drift_le hn (waitScore_le_sqrt n fun i => (hW i).le))) zero_le

private theorem lintegral_window_chain {m n : ℕ} (hm : 6 * 10 ^ 6 ≤ m) (hmn : m ≤ n) :
    ∫⁻ W, ENNReal.ofReal (exp (windowCost m n W)) *
        ENNReal.ofReal (exp (waitScore n W) + 38 / 100) ∂expSeqLaw 1 ≤
      ENNReal.ofReal (exp (1 / 2) + 38 / 100) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have h1 : 1 ≤ m := le_trans (by norm_num : 1 ≤ 2) (winLen_small hm).1
    have h := lintegral_exp_mul_waitScore_le h1 zero_le_one
    simp only [one_mul, one_pow] at h
    simp only [windowCost, Ico_self, sum_empty, exp_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.ofReal_add (exp_pos _).le (by positivity : (0 : ℝ) ≤ 38 / 100)]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add_left h _
  | succ n hn ih => exact (lintegral_window_step (hm.trans hn) hn).trans ih

private theorem interval_cost_le {h b L : ℝ} (hh : 0 < h) (hbL : b ≤ L)
    (hm : 6 * 10 ^ 6 ≤ threshIdx h b) {W V : ℕ → ℝ} (hVW : V ≤ W) :
    (∫ l in b..L, max (waitScore (threshIdx h l) W) 0) - 1052 / 1000 * (L - b) ≤
      windowCost (threshIdx h b) (threshIdx h L + 1) V + 1 / 100 := by
  have hmn : threshIdx h b ≤ threshIdx h L := threshIdx_mono hbL
  obtain ⟨hm₂, h₀⟩ := winLen_small hm
  have h₁ := (winLen_small (hm.trans hmn)).2
  have hl := sum_winLen_Icc_le hh hbL hm₂
  have hs := intervalIntegral_threshIdx_le_sum hh hbL hm₂
    (f := fun k => max (waitScore k W) 0) (fun _ => le_max_right _ _)
  have hc : (∑ k ∈ Icc (threshIdx h b) (threshIdx h L), winLen k * max (waitScore k W) 0) ≤
      ∑ k ∈ Icc (threshIdx h b) (threshIdx h L), winLen k * max (waitScore k V) 0 := by
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (max_le_max (waitScore_antitone k hVW) le_rfl) ?_
    exact (show (0 : ℝ) ≤ 1 / (2 * k) by positivity).trans
      (winLen_bounds (hm₂.trans (mem_Icc.mp hk).1)).1
  unfold windowCost
  rw [Ico_add_one_right_eq_Icc]
  simp_rw [mul_sub (winLen _)]
  rw [sum_sub_distrib, ← sum_mul]
  linarith only [hs, hc, hl, h₀, h₁]

private theorem exp_le_mul_potential {a s : ℝ} (has : a ≤ s + 1 / 100) (x : ℝ) :
    exp a ≤ 11 / 4 * (exp s * (exp x + 38 / 100)) := by
  have h : exp (1 / 100) ≤ 11 / 4 * (38 / 100) := by
    have ht := (abs_le.mp (Real.abs_exp_sub_one_le (by norm_num : |(1 : ℝ) / 100| ≤ 1))).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] at ht
    linarith only [ht]
  refine (exp_le_exp.mpr has).trans ?_
  rw [exp_add, mul_left_comm (11 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (exp_pos x).le) (by positivity))) (exp_pos _).le

private theorem initial_moment_le_six : 11 / 4 * (exp (1 / 2) + 38 / 100) ≤ 6 := by
  have h : exp (1 / 2) ^ 2 < 3 := by
    rw [sq, ← exp_add, add_halves]
    exact exp_one_lt_three
  have h' : exp (1 / 2) ≤ 7 / 4 := by
    exact le_of_sq_le_sq (by linarith only [h]) (by norm_num)
  linarith only [h']

private theorem lintegral_scaled_exp_integral_le_six {u h b L : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hh : 0 < h) (hbL : b ≤ L) (hm : 6 * 10 ^ 6 ≤ threshIdx h b) :
    ∫⁻ W, ENNReal.ofReal (exp ((∫ l in b..L, max (waitScore (threshIdx h l) W) 0) -
      1052 / 1000 * (L - b))) ∂expSeqLaw (1 - u) ≤ ENNReal.ofReal 6 := by
  let m := threshIdx h b
  let n := threshIdx h L + 1
  let F (W : ℕ → ℝ) := ENNReal.ofReal (exp (windowCost m n W)) *
    ENNReal.ofReal (exp (waitScore n W) + 38 / 100)
  have hF : Measurable F := (measurable_windowCost m n).exp.ennreal_ofReal.mul
    ((measurable_waitScore n).exp.add measurable_const).ennreal_ofReal
  have hmn : m ≤ n := (threshIdx_mono hbL).trans (Nat.le_succ _)
  have hv := sub_pos.mpr hu1
  have hscale : Measurable (fun (W : ℕ → ℝ) (k : ℕ) => (1 - u) * W k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  calc
    _ ≤ ∫⁻ W, ENNReal.ofReal (11 / 4) * F (fun k => (1 - u) * W k) ∂expSeqLaw (1 - u) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_expSeqLaw_pos hv] with W hW
      have hle : (fun k => (1 - u) * W k) ≤ W := fun k =>
        mul_le_of_le_one_left (hW k).le (sub_le_self _ hu0)
      unfold F
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (exp_le_mul_potential (interval_cost_le hh hbL hm hle) _)
    _ = ENNReal.ofReal (11 / 4) * ∫⁻ W, F W ∂expSeqLaw 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map hF hscale,
        map_scale_expSeqLaw hv]
    _ ≤ ENNReal.ofReal (11 / 4) * ENNReal.ofReal (exp (1 / 2) + 38 / 100) :=
      mul_le_mul_of_nonneg_left (lintegral_window_chain hm hmn) zero_le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal initial_moment_le_six

/-- Integrability of the exponentially weighted positive score at rates in `(0, 1]`. -/
theorem integrable_scaled_exp_integral_waitScore {u h b L : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hh : 0 < h) (hbL : b ≤ L) (hk0 : 6 * 10 ^ 6 ≤ threshIdx h b) :
    Integrable (fun W => exp ((∫ l in b..L, max (waitScore (threshIdx h l) W) 0) -
      1052 / 1000 * (L - b))) (expSeqLaw (1 - u)) := by
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (exp_pos _).le)).mpr
    (lt_of_le_of_lt (lintegral_scaled_exp_integral_le_six hu0 hu1 hh hbL hk0)
      ENNReal.ofReal_lt_top)⟩
  have heq (W : ℕ → ℝ) := intervalIntegral_threshIdx_eq_sum hbL h
    (fun k => max (waitScore k W) 0)
  simp_rw [heq]
  exact ((Finset.measurable_sum _ fun k _ => measurable_const.mul
    ((measurable_waitScore k).max measurable_const)).sub measurable_const).exp.aestronglyMeasurable

/-- At rate `1 - u` in `(0, 1]`, the exponential moment of the integrated positive
score, compensated by `1.052` per unit time, is at most six. -/
theorem expSeqLaw_scaled_exp_integral_le_six {u h b L : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hh : 0 < h) (hbL : b ≤ L) (hk0 : 6 * 10 ^ 6 ≤ threshIdx h b) :
    ∫ W, exp ((∫ l in b..L, max (waitScore (threshIdx h l) W) 0) -
      1052 / 1000 * (L - b)) ∂expSeqLaw (1 - u) ≤ 6 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 6),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_scaled_exp_integral_waitScore hu0 hu1 hh hbL hk0)
      (ae_of_all _ fun _ => (exp_pos _).le)]
  exact lintegral_scaled_exp_integral_le_six hu0 hu1 hh hbL hk0

end ProbabilityTheory
