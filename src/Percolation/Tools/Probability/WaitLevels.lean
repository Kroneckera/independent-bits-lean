/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.WaitDrift
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Logarithmic levels for waiting-time scores

The integral of a function sampled at the rounded exponential index is a finite sum.
Replacing each partial window by the full window costs at most the lengths of the two
endpoint windows in the total time.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory Real

namespace ProbabilityTheory

/-- Index of the first integer level at least `h² exp (2l)` at logarithmic time `l`. -/
noncomputable def threshIdx (h l : ℝ) : ℕ := ⌈h ^ 2 * exp (2 * l)⌉₊

/-- The index is a rounded exponential. -/
theorem threshIdx_def (h l : ℝ) : threshIdx h l = ⌈h ^ 2 * exp (2 * l)⌉₊ := rfl

/-- The index is nondecreasing in logarithmic time. -/
theorem threshIdx_mono {h : ℝ} : Monotone (threshIdx h) := by
  intro b l hbl
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sq_nonneg h))

/-- The index is measurable in logarithmic time. -/
@[fun_prop]
theorem measurable_threshIdx (h : ℝ) : Measurable (threshIdx h) := threshIdx_mono.measurable

/-- Endpoint inequalities for one level. The upper endpoint belongs to this level. -/
theorem threshIdx_eq_bounds {h l : ℝ} {k : ℕ} (hh : 0 < h) (hk : 2 ≤ k)
    (hl : threshIdx h l = k) :
    log ((k : ℝ) - 1) / 2 - log h < l ∧ l ≤ log (k : ℝ) / 2 - log h := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < h ^ 2 * exp (2 * l) := by positivity
  have hlog : log (h ^ 2 * exp (2 * l)) = 2 * log h + 2 * l := by
    rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp, Nat.cast_ofNat]
  have hlt : (k : ℝ) - 1 < h ^ 2 * exp (2 * l) := by
    have hceil := Nat.ceil_lt_add_one hx.le
    rw [← threshIdx_def, hl] at hceil
    linarith
  have hle : h ^ 2 * exp (2 * l) ≤ (k : ℝ) := Nat.ceil_le.mp hl.le
  constructor
  · linarith only [hlog, log_lt_log (by linarith : (0 : ℝ) < k - 1) hlt]
  · linarith only [hlog, log_le_log hx hle]

private theorem measurableSet_level (h : ℝ) (k : ℕ) : MeasurableSet {l | threshIdx h l = k} :=
  (measurable_threshIdx h) (measurableSet_singleton k)

/-- Decompose an integral over logarithmic time into the exact lengths of the levels
intersected with the integration interval. -/
theorem intervalIntegral_threshIdx_eq_sum {b L : ℝ} (hbL : b ≤ L) (h : ℝ) (f : ℕ → ℝ) :
    ∫ l in b..L, f (threshIdx h l) = ∑ k ∈ Icc (threshIdx h b) (threshIdx h L),
      volume.real (Set.Ioc b L ∩ {l | threshIdx h l = k}) * f k := by
  let g (k : ℕ) := {l | threshIdx h l = k}.indicator (fun _ => f k)
  have hg (k : ℕ) : IntegrableOn (g k) (Set.Ioc b L) :=
    (integrable_const _).indicator (measurableSet_level h k)
  rw [intervalIntegral.integral_of_le hbL]
  calc
    _ = ∫ l in Set.Ioc b L, ∑ k ∈ Icc (threshIdx h b) (threshIdx h L), g k l := by
      refine setIntegral_congr_fun measurableSet_Ioc fun l hl => ?_
      have hm : threshIdx h l ∈ Icc (threshIdx h b) (threshIdx h L) :=
        mem_Icc.mpr ⟨threshIdx_mono hl.1.le, threshIdx_mono hl.2⟩
      rw [sum_eq_single_of_mem _ hm (fun j _ hj =>
        Set.indicator_of_notMem (fun he => hj (Eq.symm he)) _)]
      exact (Set.indicator_of_mem (show l ∈ {t | threshIdx h t = threshIdx h l} from rfl)
        (fun _ => f (threshIdx h l))).symm
    _ = _ := by
      rw [integral_finsetSum _ (fun k _ => hg k)]
      refine sum_congr rfl fun k _ => ?_
      unfold g
      rw [setIntegral_indicator (measurableSet_level h k), setIntegral_const, smul_eq_mul]

/-- Replacing each level by its full window gives an upper sum for nonnegative data. -/
theorem intervalIntegral_threshIdx_le_sum {h b L : ℝ} (hh : 0 < h) (hbL : b ≤ L)
    (hk : 2 ≤ threshIdx h b) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∫ l in b..L, f (threshIdx h l) ≤ ∑ k ∈ Icc (threshIdx h b) (threshIdx h L),
      winLen k * f k := by
  rw [intervalIntegral_threshIdx_eq_sum hbL]
  refine sum_le_sum fun k hmem => mul_le_mul_of_nonneg_right ?_ (hf k)
  have hk' := hk.trans (mem_Icc.mp hmem).1
  have hsub : Set.Ioc b L ∩ {l | threshIdx h l = k} ⊆
      Set.Ioc (log ((k : ℝ) - 1) / 2 - log h) (log (k : ℝ) / 2 - log h) :=
    fun _ hl => threshIdx_eq_bounds hh hk' hl.2
  have hlen : log (k : ℝ) / 2 - log h - (log ((k : ℝ) - 1) / 2 - log h) = winLen k := by
    rw [winLen_eq_log_sub hk']; ring
  have hpos : 0 ≤ winLen k := (show (0 : ℝ) ≤ 1 / (2 * k) by positivity).trans
    (winLen_bounds hk').1
  refine (measureReal_mono hsub).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le (sub_nonneg.mp (hlen.symm ▸ hpos)), hlen]

/-- Consecutive full windows telescope. -/
theorem sum_winLen_Icc {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Icc m n, winLen k = (log (n : ℝ) - log ((m : ℝ) - 1)) / 2 := by
  induction n, hmn using Nat.le_induction with
  | base => rw [Icc_self, sum_singleton, winLen_eq_log_sub hm]
  | succ n hn ih =>
    have h := hn.trans (Nat.le_succ n)
    rw [sum_Icc_succ_top h, ih, winLen_eq_log_sub (hm.trans h), Nat.cast_succ, add_sub_cancel_right]
    ring

/-- Only the first and last levels can extend outside the integration interval. -/
theorem sum_winLen_Icc_le {h b L : ℝ} (hh : 0 < h) (hbL : b ≤ L) (hk : 2 ≤ threshIdx h b) :
    ∑ k ∈ Icc (threshIdx h b) (threshIdx h L), winLen k ≤
      L - b + winLen (threshIdx h b) + winLen (threshIdx h L) := by
  have hmono : threshIdx h b ≤ threshIdx h L := threshIdx_mono hbL
  have hend := hk.trans hmono
  have hb := (threshIdx_eq_bounds hh hk rfl).2
  have hL := (threshIdx_eq_bounds hh hend rfl).1
  rw [sum_winLen_Icc hk hmono, winLen_eq_log_sub hk, winLen_eq_log_sub hend]
  linarith only [hb, hL]

end ProbabilityTheory
