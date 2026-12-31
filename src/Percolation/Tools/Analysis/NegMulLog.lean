/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Bounds for `t log (1 / t)`

Mathlib-only tool. Outline: `GUIDE.md` §9.6; used in §7.6.

`Real.negMulLog t = -t log t` is nondecreasing on `[0, 1 / e]` (`Percolation.monotoneOn_negMulLog`)
and attains its maximum `1 / e` at `1 / e` (`Percolation.negMulLog_exp_neg_one`,
`Percolation.negMulLog_le_exp_neg_one`). It is at most `2 √t`
(`Percolation.negMulLog_le_two_mul_sqrt`), and on `[0, 1]` it is at least `t (1 - t)`, at least
`2 t` if `t ≤ 1 / 8`, and at least `1 / 4` if `1 / 8 ≤ t ≤ 1 / 2`
(`Percolation.mul_one_sub_le_negMulLog`, `Percolation.two_mul_le_negMulLog`,
`Percolation.quarter_le_negMulLog`).

`Percolation.continuousOn_mul_log`: `f log g` is continuous where `0 ≤ f ≤ g ≤ 1`, also at the zeros
of `g`.
-/

@[expose] public section

open Real

namespace Percolation

/-- `t log (1 / t)` is nondecreasing on `[0, 1 / e]`. -/
theorem monotoneOn_negMulLog : MonotoneOn negMulLog (Set.Icc 0 (exp (-1))) :=
  mul_log_strictAntiOn.antitoneOn.neg.congr fun x _ => (neg_mul x (log x)).symm

/-- The maximum of `t log (1 / t)` is `1 / e`, at `1 / e`. -/
theorem negMulLog_exp_neg_one : negMulLog (exp (-1)) = exp (-1) := by
  simp [negMulLog, log_exp]

/-- `t log (1 / t)` is at most `1 / e` on `[0, ∞)`. -/
theorem negMulLog_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) : negMulLog t ≤ exp (-1) := by
  rcases le_total t (exp (-1)) with h | h
  · exact (monotoneOn_negMulLog ⟨ht, h⟩ ⟨(exp_pos _).le, le_rfl⟩ h).trans
      negMulLog_exp_neg_one.le
  · have h' := mul_log_strictMonoOn.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    rw [← negMulLog_exp_neg_one]
    simp only [negMulLog, neg_mul]
    linarith

/-- `t log (1 / t)` is at most `2 √t` on `[0, ∞)`. -/
theorem negMulLog_le_two_mul_sqrt {t : ℝ} (ht : 0 ≤ t) : negMulLog t ≤ 2 * √t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hs := sqrt_pos.2 ht
  -- `s ^ 2 log (1 / s) ≤ s ^ 2 (1 / s) = s` for `s = √t`
  have h := mul_le_mul_of_nonneg_left (log_le_self (inv_pos.2 hs).le) (sq_nonneg (√t))
  have e : √t ^ 2 * (√t)⁻¹ = √t := by field_simp
  rw [e, log_inv, sq_sqrt ht.le, log_sqrt ht.le] at h
  rw [negMulLog]
  linarith

/-! ### Lower bounds on `[0, 1]` -/

/-- `log 2 > 2 / 3`. -/
private theorem two_thirds_lt_log_two : (2 / 3 : ℝ) < log 2 := by
  have := log_two_gt_d9
  norm_num at this ⊢
  linarith

/-- `log (1 / 8) = -3 log 2`. -/
private theorem log_eighth : log (1 / 8 : ℝ) = -(3 * log 2) := by
  rw [one_div, log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
  push_cast
  ring

/-- `x log (1 / x) ≥ 1 / 4` on `[1 / 8, 1 / 2]`, by concavity and `log 2 ≥ 2 / 3`. -/
theorem quarter_le_negMulLog {x : ℝ} (h0 : 1 / 8 ≤ x) (h1 : x ≤ 1 / 2) : 1 / 4 ≤ negMulLog x := by
  have hlog := two_thirds_lt_log_two
  have hcv : ConcaveOn ℝ (Set.Icc (1 / 8 : ℝ) (1 / 2)) negMulLog :=
    concaveOn_negMulLog.subset (fun y hy => le_trans (by norm_num) hy.1) (convex_Icc _ _)
  have hL : negMulLog (1 / 8 : ℝ) = 3 / 8 * log 2 := by
    simp only [negMulLog, log_eighth]
    ring
  have hR : negMulLog (1 / 2 : ℝ) = 1 / 2 * log 2 := by
    simp only [negMulLog, one_div, log_inv]
    ring
  have hmin := hcv.min_le_of_mem_Icc (by norm_num : (1 / 8 : ℝ) ∈ Set.Icc (1 / 8) (1 / 2))
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 8) (1 / 2)) ⟨h0, h1⟩
  rw [hL, hR] at hmin
  have : 1 / 4 ≤ min (3 / 8 * log 2) (1 / 2 * log 2) :=
    le_min (by linarith) (by linarith)
  linarith

/-- `x log (1 / x) ≥ 2 x` for `0 ≤ x ≤ 1 / 8`. -/
theorem two_mul_le_negMulLog {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 8) : 2 * x ≤ negMulLog x := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · have hlog : log x ≤ -(3 * log 2) := by
      rw [← log_eighth]
      exact log_le_log hpos h1
    have h2 : (2 : ℝ) ≤ -log x := by linarith [two_thirds_lt_log_two]
    have := mul_le_mul_of_nonneg_left h2 h0
    simp only [negMulLog]
    linarith

/-- `x (1 - x) ≤ x log (1 / x)` for `0 ≤ x ≤ 1`. -/
theorem mul_one_sub_le_negMulLog {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x * (1 - x) ≤ negMulLog x := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · have hl := log_le_sub_one_of_pos hpos
    have := mul_le_mul_of_nonneg_left (show 1 - x ≤ -log x by linarith) h0
    simp only [negMulLog]
    linarith

/-! ### Products with a logarithm -/

/-- For `0 ≤ a ≤ b ≤ 1`, the term `|a log b|` is at most `negMulLog b`. -/
private theorem abs_mul_log_le_negMulLog {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |a * log b| ≤ negMulLog b := by
  have hb0 : 0 ≤ b := ha.trans hab
  rcases hb0.eq_or_lt with h | h
  · subst h
    simp [negMulLog]
  · have hlog : log b ≤ 0 := log_nonpos hb0 hb
    have key : (b - a) * log b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hab) hlog
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hlog), negMulLog, neg_mul]
    linarith [sub_mul b a (log b)]

/-- `f log g` is continuous where `0 ≤ f ≤ g ≤ 1`, also at the zeros of `g`. -/
theorem continuousOn_mul_log {s : Set ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hfg : ∀ r ∈ s, 0 ≤ f r ∧ f r ≤ g r ∧ g r ≤ 1) :
    ContinuousOn (fun r => f r * log (g r)) s := by
  intro r hr
  by_cases hgr : g r = 0
  · have hfr : f r = 0 := le_antisymm (by linarith [(hfg r hr).2.1]) (hfg r hr).1
    have h : ContinuousWithinAt (fun x => negMulLog (g x)) s r :=
      continuous_negMulLog.continuousAt.comp_continuousWithinAt (hg r hr)
    have hlim : Filter.Tendsto (fun x => negMulLog (g x)) (nhdsWithin r s)
        (nhds (negMulLog (g r))) := h
    have h0 : negMulLog (g r) = 0 := by simp [negMulLog, hgr]
    rw [h0] at hlim
    change Filter.Tendsto (fun x => f x * log (g x)) (nhdsWithin r s) (nhds (f r * log (g r)))
    rw [hfr, hgr, log_zero, mul_zero]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [norm_eq_abs]
    exact abs_mul_log_le_negMulLog (hfg x hx).1 (hfg x hx).2.1 (hfg x hx).2.2
  · exact (hf r hr).mul ((hg r hr).log hgr)

end Percolation
