/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Percolation.Tools.Analysis.ExpEstimates

/-!
# Numerical bounds for the stopped score

The Chernoff cost at scale `s = √k` has derivative `r / (1 + r / s)` in the threshold `r`.
Comparing these slopes reduces the sum for the first 99 indices to six evaluations at `r = 5`.
We also bound the contributions of the geometric bins and the moderate-cluster cutoff.
See `GUIDE.md` §8.
-/

@[expose] public section

open Finset Real

namespace Percolation.CrossingRate

/-- The constant terms of the moderate-cluster estimate fit below the available margin. -/
theorem moderate_const_bound : (26 : ℝ) + 4 + 2 / Real.exp 1 < 0.999 * (31.5 - 0.001) := by
  have h : 2 / exp 1 < 1 := (div_lt_one (exp_pos _)).2 (by linarith [exp_one_gt_d9])
  linarith

/-- The large-cluster remainder at the moderate-cluster cutoff is less than `0.001`. -/
theorem moderate_tail_bound :
    Real.exp 30000 * (1 + √(Real.exp 60030 / 1000)) / (Real.exp 60030 / 1000) < 0.001 := by
  have he : (64000 : ℝ) < exp 15 := by
    have h := pow_le_exp_natCast 15
    norm_num at h
    exact lt_of_lt_of_le (by norm_num) h
  let s := √(exp 60030 / 1000)
  have hs : 2000 * exp 30000 < s := by
    unfold s
    rw [sqrt_div (exp_pos _).le, ← exp_half, lt_div_iff₀ (by positivity),
      show (60030 : ℝ) / 2 = 30000 + 15 by norm_num, exp_add, mul_comm 2000, mul_assoc]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt (by
      have : √(1000 : ℝ) ≤ 32 := by rw [sqrt_le_iff]; norm_num
      linarith) he) (exp_pos _)
  have h1 : 1 ≤ s := le_trans (by linarith [one_le_exp (by norm_num : (0 : ℝ) ≤ 30000)]) hs.le
  have hsq : s ^ 2 = exp 60030 / 1000 := sq_sqrt (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  conv_rhs => rw [← hsq]
  calc exp 30000 * (1 + s) ≤ exp 30000 * (2 * s) := by gcongr; linarith
    _ < 0.001 * s ^ 2 := by
      linear_combination 0.001 * mul_lt_mul_of_pos_right hs (one_pos.trans_le h1)

/-! ## Small indices -/

private noncomputable def scoreCost (s r : ℝ) := s ^ 2 * (r / s - log (1 + r / s))

private theorem hasDerivAt_scoreCost {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    HasDerivAt (scoreCost s) (r / (1 + r / s)) r := by
  have h := (hasDerivAt_id' r).div_const s
  have hp : 0 < 1 + r / s := by positivity
  convert (h.sub ((h.const_add 1).log hp.ne')).const_mul (s ^ 2) using 1
  · rfl
  · field_simp
    ring

/-- At a fixed threshold, the larger scale has a larger derivative and the same cost at zero. -/
private theorem scoreCost_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    scoreCost s 5 ≤ scoreCost t 5 := by
  have ht := hs.trans_le hst
  have hd := fun x (hx : 0 ≤ x) =>
    (hasDerivAt_scoreCost ht hx).sub (hasDerivAt_scoreCost hs hx)
  have hm : MonotoneOn (fun x => scoreCost t x - scoreCost s x) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hx' (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left hx' hs hst) _))
  have h := hm (Set.mem_Ici.mpr (le_refl 0))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 5)) (by norm_num)
  simpa [scoreCost, sub_nonneg] using h

/-- For thresholds above five the cost grows with slope at least `5/6`. -/
private theorem scoreCost_growth {s r : ℝ} (hs : 1 ≤ s) (hr : 5 ≤ r) :
    5 / 6 * (r - 5) ≤ scoreCost s r - scoreCost s 5 := by
  have hs' := one_pos.trans_le hs
  have hd := fun x (hx : x ∈ Set.Ici (5 : ℝ)) =>
    hasDerivAt_scoreCost hs' (le_trans (by norm_num) (Set.mem_Ici.mp hx))
  refine (convex_Ici (5 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    ?_ 5 (Set.mem_Ici.mpr le_rfl) r hr hr
  intro x hx
  have hx' : 5 ≤ x := interior_subset hx
  have hx0 : 0 ≤ x := by linarith
  rw [(hd x hx').deriv, le_div_iff₀ (by positivity)]
  linarith [div_le_self hx0 hs]

/-- A rational certificate for `exp x`, splitting the fractional part into two equal pieces. -/
private theorem exp_lower_bound (m : ℕ) {d x : ℝ} (hd : 0 ≤ 1 + d)
    (hx : (m : ℝ) + (d + d) ≤ x) : (2.718 : ℝ) ^ m * (1 + d) ^ 2 ≤ exp x := by
  have h : 1 + d ≤ exp d := by rw [add_comm]; exact add_one_le_exp _
  refine le_trans ?_ (exp_le_exp.mpr hx)
  rw [exp_add, exp_add, ← sq]
  exact mul_le_mul (pow_le_exp_natCast m) (pow_le_pow_left₀ hd h 2) (sq_nonneg _) (exp_pos _).le

/-- A single certificate bounds all terms between consecutive breakpoints. -/
private theorem scoreCost_bin {a b : ℕ} (c : ℝ) (m : ℕ) (d v : ℝ)
    (hc : 0 < c) (ha : c ^ 2 ≤ a) (hd : 0 ≤ 1 + d) (hm : (m : ℝ) + (d + d) ≤ 5 * c)
    (hv : 0 ≤ v) (hcert : (1 + 5 / c) ^ a ≤ v * (2.718 ^ m * (1 + d) ^ 2)) :
    ∑ k ∈ Ico a b, exp (-scoreCost (√k) 5) ≤ ((b - a : ℕ) : ℝ) * v := by
  have hs : c ≤ √a := le_sqrt_of_sq_le ha
  have hs' := hc.trans_le hs
  have hval : exp (-scoreCost (√a) 5) ≤ v := by
    have hmul : (a : ℝ) * (5 / √a) = 5 * √a := by
      conv_lhs => lhs; rw [← sq_sqrt (Nat.cast_nonneg a)]
      field_simp
    rw [scoreCost, sq_sqrt (Nat.cast_nonneg a), mul_sub, hmul, neg_sub, exp_sub,
      exp_natCast_mul, exp_log (by positivity), div_le_iff₀ (exp_pos _)]
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) hc hs) 1) a) ?_
    exact hcert.trans (mul_le_mul_of_nonneg_left
      (exp_lower_bound m hd (hm.trans (by gcongr))) hv)
  rw [← Nat.card_Ico, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun k hk => le_trans ?_ hval
  exact exp_le_exp.mpr (neg_le_neg (scoreCost_mono hs'
    (sqrt_le_sqrt (Nat.cast_le.mpr (mem_Ico.mp hk).1))))

private theorem sum_exp_neg_scoreCost_le :
    ∑ k ∈ Ico (1 : ℕ) 100, exp (-scoreCost (√k) 5) ≤ 0.18 := by
  have splitAt := fun {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) =>
    sum_Ico_consecutive (fun k : ℕ => exp (-scoreCost (√k) 5)) hab hbc
  rw [← splitAt (b := 25) (by norm_num) (by norm_num),
    ← splitAt (b := 16) (by norm_num) (by norm_num),
    ← splitAt (b := 9) (by norm_num) (by norm_num),
    ← splitAt (b := 4) (by norm_num) (by norm_num),
    ← splitAt (b := 2) (by norm_num) (by norm_num)]
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (scoreCost_bin 1 5 0 0.041 ?_ ?_ ?_ ?_ ?_ ?_)
    (scoreCost_bin 1.414 7 0.035 0.018 ?_ ?_ ?_ ?_ ?_ ?_))
    (scoreCost_bin 2 10 0 0.007 ?_ ?_ ?_ ?_ ?_ ?_))
    (scoreCost_bin 3 15 0 0.0022 ?_ ?_ ?_ ?_ ?_ ?_))
    (scoreCost_bin 4 20 0 0.00092 ?_ ?_ ?_ ?_ ?_ ?_))
    (scoreCost_bin 5 25 0 0.0005 ?_ ?_ ?_ ?_ ?_ ?_)) ?_ <;> norm_num

/-- Sum of the 99 upper-tail Chernoff bounds, with the common threshold decay factored out. -/
theorem small_score_upper_sum_le {r : ℝ} (hr : 5 ≤ r) :
    ∑ k ∈ Ico (1 : ℕ) 100, exp (-((k : ℝ) * (r / √k - log (1 + r / √k)))) ≤
      0.18 * exp (-(5 / 6 * (r - 5))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sum_exp_neg_scoreCost_le (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hs : 1 ≤ √(k : ℝ) := by
    apply le_sqrt_of_sq_le
    rw [one_pow]
    exact Nat.one_le_cast.mpr (mem_Ico.mp hk).1
  have h := scoreCost_growth hs hr
  rw [← exp_add, exp_le_exp]
  unfold scoreCost at *
  rw [sq_sqrt (Nat.cast_nonneg k)] at h ⊢
  linarith only [h]

/-! ## Bin parameters and integral budgets -/

/-- Twenty-four dyadic bins suffice up to the start of the large-index range. -/
theorem medium_score_bins_cover : exp 20 < 100 * (2 : ℝ) ^ 24 := by
  have h : exp 1 < 2.72 := exp_one_lt_d9.trans (by norm_num)
  have hpow := pow_lt_pow_left₀ h (exp_pos _).le (by norm_num : (20 : ℕ) ≠ 0)
  rw [exp_one_pow] at hpow
  norm_num at hpow
  exact hpow.trans (by norm_num)

/-- The square root of the first large bin's left endpoint exceeds `20000`. -/
theorem score_scale_le_exp_ten : (20000 : ℝ) ≤ exp 10 := by
  have h := pow_le_exp_natCast 10
  norm_num at h
  exact le_trans (by norm_num) h

/-- Uniform exponent for the dyadic bins, with normalized scale `1 ≤ u ≤ √2`. -/
theorem medium_score_exponent_le {u r : ℝ} (hu : 1 ≤ u) (hu' : u ≤ √2) (hr : 5 ≤ r) :
    7.9 + 3 * (r - 5) ≤ 3 * (r * u) - 0.3 - 3 ^ 2 * u ^ 2 / (2 * (1 - 0.3)) := by
  have hup : u ≤ 1.415 := hu'.trans (by rw [sqrt_le_iff]; norm_num)
  have hp := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hup)
  have hg := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)
  norm_num
  linarith only [hup, hp, hg]

/-- Gaussian exponent on a logarithmic bin of width `0.8`. -/
theorem large_score_exponent_le {u : ℝ} (hu : exp (-0.2) ≤ u) (hu' : u ≤ exp 0.2) :
    0.47 ≤ u - u ^ 2 / 1.998 - 0.001 / 25 := by
  have hlo : 0.8 ≤ u := by linarith [add_one_le_exp (-0.2)]
  have hhi : u ≤ 1.24 := by
    have h := exp_lower_bound 0 (d := -0.1) (x := -0.2) (by norm_num) (by norm_num)
    refine hu'.trans ?_
    rw [← neg_neg (0.2 : ℝ), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    norm_num at h
    linarith only [h]
  norm_num
  linarith only [hhi, mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

private theorem exp_neg_bound (m : ℕ) (d : ℝ) {x v : ℝ} (hd : 0 ≤ 1 + d)
    (hx : (m : ℝ) + (d + d) ≤ x) (hv : 0 ≤ v)
    (h : 1 ≤ (2.718 : ℝ) ^ m * (1 + d) ^ 2 * v) : exp (-x) ≤ v := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  rw [mul_comm v]
  exact h.trans (mul_le_mul_of_nonneg_right (exp_lower_bound m hd hx) hv)

/-- The two small-index contributions together cost less than `2.70`. -/
theorem small_score_integral_lt :
    (0.18 : ℝ) * (12 + 72 / 25) + 74 * (10 / 4.8) * exp (-(4.8 ^ 2 / 2)) < 2.70 := by
  have h : exp (-(4.8 ^ 2 / 2)) ≤ 1 / 55000 := by
    apply exp_neg_bound 11 0 <;> norm_num
  linarith only [h]

/-- The dyadic bins cost less than `0.07` in total. -/
theorem medium_score_integral_lt :
    (48 : ℝ) * exp (-7.9) * (10 / 3 + 2 / 9) < 0.07 := by
  have h : exp (-7.9) ≤ 1 / 2500 := by apply exp_neg_bound 8 (-0.05) <;> norm_num
  linarith only [h]

/-- The Gaussian and linear parts of the large-index integral together cost less than `1.1`. -/
theorem large_score_integral_lt :
    (152000 : ℝ) * (exp (-(0.47 * 27)) / 0.47 + exp (-188) * (40 / 16 + 2 / 16 ^ 2)) < 1.1 := by
  have hg : exp (-(0.47 * 27)) ≤ 1 / 310000 := by
    apply exp_neg_bound 13 (-0.155) <;> norm_num
  have hl : exp (-188) ≤ 1 / 400000000 := by apply exp_neg_bound 20 0 <;> norm_num
  norm_num at hg hl ⊢
  linarith only [hg, hl]

end Percolation.CrossingRate
