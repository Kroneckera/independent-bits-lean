/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.CensoredBill
public import Percolation.Influence.HyperedgeClock.Ordinary.ComponentBills

/-!
# The ordinary hyperedge step bill

The atom at the censoring cutoff has probability at most `n⁻⁵`. Its contribution and
the integrated component estimate give equation (3) of the first-port clock argument.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory
open Percolation.Influence.Clock
open Real (exp log)

namespace Percolation.Influence.HyperedgeClock

private theorem censor_probability_le {n : ℝ} (hn : 1 ≤ n) :
    exp (-hAlpha * stepCutoff n) ≤ 1 / n ^ 5 := by
  have hn0 := zero_lt_one.trans_le hn
  rw [neg_mul, Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc
    n ^ 5 = exp ((5 : ℕ) * log n) := by rw [Real.exp_natCast_mul, Real.exp_log hn0]
    _ ≤ exp (hAlpha * stepCutoff n) := by
      rw [stepCutoff_def, ← mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num [hAlpha])
        (Real.log_nonneg hn))

private theorem censor_cost_le {n : ℝ} (hn : 10 ^ 5 ≤ n) :
    exp (-hAlpha * stepCutoff n) * (1 + 10 * n ^ 4) ≤ 2 / 10000 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn0 := zero_lt_one.trans_le hn1
  refine (mul_le_mul_of_nonneg_right (censor_probability_le hn1) (by positivity :
    0 ≤ 1 + 10 * n ^ 4)).trans ?_
  calc
    _ ≤ 1 / n ^ 5 * (11 * n ^ 4) := mul_le_mul_of_nonneg_left
      (by linarith only [one_le_pow₀ hn1 (n := 4)]) (by positivity)
    _ = 11 / n := by field_simp
    _ ≤ _ := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn).trans (by norm_num)

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (a b : V) (s : ClockState V E)

/-- The censoring atom costs at most `0.0002` after averaging the initial offset. -/
theorem censoredBill_le (hs : ∀ e, 0 ≤ s.rate e) {n : ℝ} (hn : 10 ^ 5 ≤ n)
    (hM : stopThreshold n ≤ s.totalRate) : censoredBill G a b s n ≤ 2 / 10000 := by
  have hH : 0 ≤ stepCutoff n := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3600)
    (Real.log_nonneg (le_trans (by norm_num) hn))
  have hm := (stopThreshold_pos n).trans_le hM
  have h : (∫ x in Set.Ioo (12 : ℝ) 32,
      exp (-hAlpha * stepCutoff n) * fixedAgeBill G a b s n (x + stepCutoff n) true) ≤
      ∫ _ in Set.Ioo (12 : ℝ) 32, (2 / 10000 : ℝ) := by
    refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 ≤ x := le_trans (by norm_num) hx.1.le
      exact mul_nonneg (Real.exp_pos _).le
        (fixedAgeBill_bounds G a b s hs hm n (add_nonneg hx0 hH) true).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxL := hx.1.le.trans (le_add_of_nonneg_right hH)
      have hxU := add_le_add_left hx.2.le (stepCutoff n)
      exact (mul_le_mul_of_nonneg_left (censored_fixedAgeBill_le G a b s hs hn hxL hxU hM)
        (Real.exp_pos _).le).trans (censor_cost_le hn)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
  norm_num

/-- The ordinary hyperedge step, including censoring and averaging over the offset,
costs at most `0.318` times the incoming rate in exponentially rescaled units. -/
theorem ordinary_step_bill_le (hs : ∀ e, 0 ≤ s.rate e) {n : ℝ} (hn : 10 ^ 5 ≤ n)
    (hM : stopThreshold n ≤ s.totalRate) :
    ordStepExp n (fixedAgeBill G a b s n) ≤ (318 / 1000 : ℝ) := by
  rw [ordStepExp_fixedAgeBill_eq G a b s hs hn hM]
  have hm := (stopThreshold_pos n).trans_le hM
  have hu := (uncensoredBill_le_atomSum G a b s hs hn hM).trans
    (add_le_add le_rfl (atomMellinBill_sum_le G s hs hm))
  exact (add_le_add hu (censoredBill_le G a b s hs hn hM)).trans (by norm_num)

end Percolation.Influence.HyperedgeClock
