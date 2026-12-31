/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Scalar.Constants
public import Percolation.Tools.Analysis.AlternatingExp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.LinearCombination
public import Percolation.Influence.Clock.Step.DelayPrice
public import Percolation.Influence.HyperedgeClock.Clock.Freshness
public import Percolation.Influence.HyperedgeClock.Ordinary.BillIntegrals
public import Percolation.Influence.Clock.Step.Screen

/-!
# Affine loss bound for the hyperedge clock

For a bounded score, square a tangent bound for the exponential centered at `1/9`.
For large scores use the residual tail and Bernoulli's inequality. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real Finset

namespace Percolation.Influence.HyperedgeClock

private theorem exp_neg_ge_square {u : ℝ} (hu : u ≤ 2) :
    8948 / 10000 * (1 + (1 / 9 - u) / 2) ^ 2 ≤ exp (-u) := by
  have hc : (8948 / 10000 : ℝ) ≤ exp (-(1 / 9 : ℝ)) := by
    refine le_trans ?_ (alternating_exp_neg_bounds 2 (by norm_num : (0 : ℝ) ≤ 1 / 9)).1
    norm_num [sum_range_succ, Nat.factorial]
  have ht : 1 + (1 / 9 - u) / 2 ≤ exp ((1 / 9 - u) / 2) := by
    rw [add_comm]
    exact add_one_le_exp _
  refine (mul_le_mul hc (pow_le_pow_left₀ (by linarith only [hu]) ht 2)
    (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add]
  congr 1
  ring

private theorem miss_le_polynomial {x : ℝ} (hx : x ≤ 30) :
    hMissG x ≤ 2 * (1 - 8948 / 10000 * (1 + (1 / 9 -
      (9 / 8 * (hAParam * x + 4 / hW) + 61 / 48 * hC1Param)) / 2) ^ 2) := by
  rw [hMissG_apply, neg_mul, ← neg_add']
  gcongr
  apply exp_neg_ge_square
  unfold hAParam hW hC1Param
  linarith only [hx]

/-- Affine bound for the two-arm loss divided by the mean transfer factor. -/
theorem hyperedge_affine_small_le {x : ℝ} (hx0 : 0 ≤ x) (hx30 : x ≤ 30) :
    hMissG x / hTransASmall x ≤ (365 / 10000 : ℝ) + (915 / 10000 : ℝ) * x := by
  rw [hTransASmall_apply, div_le_iff₀ (exp_pos _)]
  refine (miss_le_polynomial hx30).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)))
  unfold hAParam hW hC1Param
  linear_combination (norm := (rw [← neg_nonneg]; ring_nf; positivity))
    11 / 10000 * sq_nonneg (x - 21 / 10)

private theorem tail_power_le {x : ℝ} (hx : 30 ≤ x) :
    (hAParam * x) ^ (1 / hW) ≤ 4 / 100 * x := by
  have hs : -1 ≤ hAParam * x - 1 := by unfold hAParam; linarith only [hx]
  have ht := rpow_one_add_le_one_add_mul_self hs (by norm_num [hW] : 0 ≤ 1 / hW)
    (by norm_num [hW])
  rw [add_sub_cancel] at ht
  unfold hAParam hW at *
  linarith only [ht, hx]

/-- On the residual tail the linear term alone pays for the loss. -/
theorem hyperedge_affine_large_le {x : ℝ} (hx30 : 30 ≤ x) :
    hMissG x / hTransALarge x ≤ (915 / 10000 : ℝ) * x := by
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx30
  have ha : 0 < hAParam * x := by unfold hAParam; positivity
  have hG : hMissG x ≤ 2 := by
    rw [hMissG_apply]
    exact (mul_le_of_le_one_right (by norm_num) (sub_le_self _ (exp_pos _).le))
  have hE : (98 / 100 : ℝ) ≤
      exp (-4 / hW - 1 / 10 ^ 6 - 1 / (hW + 1) - hC1Param / (2 * hW + 1)) := by
    refine le_trans ?_ (add_one_le_exp _)
    norm_num [hW, hC1Param]
  rw [hTransALarge_apply, rpow_neg ha.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine (mul_le_mul hG (tail_power_le hx30) (by positivity) (by norm_num)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (by positivity))
  linarith only [hx]

end Percolation.Influence.HyperedgeClock

/-! ### Numerical credit for a retimed observation -/

section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

open Clock

variable {E : Type*} {A : ArmTest E} {n b₀ l ξ x : ℝ}

/-- Prices for the two arms, before paying for the four units lost in promotion. -/
noncomputable def prices (n : ℝ) : DelayParameters where
  linear := hAParam
  quadratic := hC1Param
  shift := 4
  intercept := 365 / 10000
  slope := 915 / 10000
  penalty := hMissG
  credit x := exp (4 / hW) * (if x ≤ 30 then hTransASmall x else hTransALarge x)
  accepted x := x ≤ n ^ 2
  omitTail := 3 * log n

/-- Explicit hyperedge price vector. -/
theorem prices_def (n : ℝ) : prices n =
    ⟨hAParam, hC1Param, 4, 365 / 10000, 915 / 10000, hMissG,
      fun x => exp (4 / hW) * (if x ≤ 30 then hTransASmall x else hTransALarge x),
      (· ≤ n ^ 2), 3 * log n⟩ := rfl

/-- Exactly the scores at most `n²` receive credit. -/
@[simp] theorem prices_accepted (n x : ℝ) : (prices n).accepted x ↔ x ≤ n ^ 2 := Iff.rfl

/-- Acceptance is decided by a real comparison. -/
noncomputable instance instDecidablePredPricesAccepted (n : ℝ) :
    DecidablePred (prices n).accepted :=
  fun x => inferInstanceAs (Decidable (x ≤ n ^ 2))

/-- The accepted scores form a measurable half-line. -/
theorem measurableSet_prices_accepted (n : ℝ) : MeasurableSet {x | (prices n).accepted x} :=
  measurableSet_Iic

/-- The one-sided penalty is measurable. -/
@[fun_prop] theorem measurable_prices_penalty (n : ℝ) : Measurable (prices n).penalty := by
  change Measurable hMissG
  unfold hMissG
  fun_prop

/-- The one-sided penalty is nonnegative on the range of the score. -/
theorem prices_penalty_nonneg (n : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (prices n).penalty x := by
  change 0 ≤ hMissG x
  rw [hMissG_apply]
  refine mul_nonneg zero_le_two (sub_nonneg.mpr (exp_le_one_iff.mpr ?_))
  unfold hAParam hW hC1Param
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans
    (by positivity))

/-- The omitted time is nonnegative in the size range of the comparison. -/
theorem prices_omitTail_nonneg (hn : 10 ^ 5 ≤ n) : 0 ≤ (prices n).omitTail :=
  mul_nonneg (by norm_num) (log_nonneg (le_trans (by norm_num) hn))

/-- The last three logarithmic units cost at most nine ten-thousandths of the cutoff. -/
theorem prices_omitTail_le (hn : 10 ^ 5 ≤ n) :
    (prices n).omitTail ≤ 9 / 10000 * stepCutoff n := by
  change 3 * log n ≤ _
  rw [stepCutoff_def, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (log_nonneg (le_trans (by norm_num) hn))

/-! ### Prefix likelihood -/

/-- Even at the lower endpoint of the offset interval the arrival index is large enough
for the integrated score bound. -/
theorem hThresh_start (hl : 12 ≤ l) : 6000000 ≤ threshIdx hThresh l := by
  have h := exp_neg_age_le hl
  rw [exp_neg, ← one_div] at h
  have he := (one_div_le_one_div (exp_pos l) (by norm_num : (0 : ℝ) < 160000)).mp h
  rw [threshIdx_def, ← Nat.cast_le (α := ℝ), Nat.cast_ofNat]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [two_mul, exp_add]
  exact le_trans (by norm_num [hThresh])
    (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by norm_num) he) (sq_nonneg hThresh))

private theorem scaled_sqrt_le (hl : 12 ≤ l) :
    exp (-l) * √(threshIdx hThresh l) ≤ hAParam := by
  apply (sq_le_sq₀ (by positivity) (by norm_num [hAParam])).mp
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), threshIdx_def]
  refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (sq_nonneg _)).trans ?_
  rw [mul_add, mul_one, mul_left_comm, two_mul, exp_add, ← sq, ← mul_pow, ← exp_add,
    neg_add_cancel, exp_zero, one_pow, mul_one]
  exact (add_le_add_right (pow_le_pow_left₀ (exp_pos _).le (exp_neg_age_le hl) 2) _).trans
    (by norm_num [hAParam, hThresh])

private theorem thinning_le (hl : 12 ≤ l) (hξ : ξ ≤ 5 / 4) :
    ξ * exp (-l) ≤ 1 / 100000 :=
  (mul_le_mul hξ (exp_neg_age_le hl) (exp_pos _).le (by norm_num)).trans (by norm_num)

/-- The linear and quadratic prices bound the negative log likelihood at each multiplier,
including zero, with no restriction on the wait sequence. -/
theorem prices_neg_log_prefixLikelihood_le (n : ℝ) (hl : 12 ≤ l)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) (5 / 4)) (W : ℕ → ℝ) :
    -log (prefixLikelihood (ξ * exp (-l)) (waitSum (threshIdx hThresh l) W)
      (threshIdx hThresh l)) ≤
      ξ * (prices n).linear * score hThresh l W + (prices n).quadratic * ξ ^ 2 := by
  have hu := thinning_le hl hξ.2
  have hu₀ := mul_nonneg hξ.1 (exp_pos (-l)).le
  have ha : ξ * exp (-l) * √(threshIdx hThresh l) ≤ ξ * hAParam := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (scaled_sqrt_le hl) hξ.1
  have hk : 1 ≤ threshIdx hThresh l := le_trans (by norm_num) (hThresh_start hl)
  refine neg_log_prefixLikelihood_le hu₀ (hu.trans (by norm_num)) hk ha ?_
  refine (mul_le_mul (add_le_add_right hu _)
    (pow_le_pow_left₀ (mul_nonneg hu₀ (sqrt_nonneg _)) ha 2) (sq_nonneg _) (by norm_num)).trans ?_
  rw [mul_pow, mul_comm (ξ ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [prices, hC1Param, hAParam]) (sq_nonneg _)

/-- Pointwise lower bound for the prefix likelihood used in the one-sided miss estimate. -/
theorem prices_le_prefixLikelihood (n : ℝ) (hl : 12 ≤ l)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) (5 / 4)) (W : ℕ → ℝ) :
    exp (-(ξ * (prices n).linear * score hThresh l W + (prices n).quadratic * ξ ^ 2)) ≤
      prefixLikelihood (ξ * exp (-l)) (waitSum (threshIdx hThresh l) W) (threshIdx hThresh l) := by
  have h : 0 < 1 - ξ * exp (-l) :=
    sub_pos.mpr ((thinning_le hl hξ.2).trans_lt (by norm_num))
  have hlog := neg_le_neg (prices_neg_log_prefixLikelihood_le n hl hξ W)
  rw [neg_neg] at hlog
  refine (le_log_iff_exp_le ?_).mp hlog
  exact mul_pos (exp_pos _) (pow_pos h _)

private theorem prefix_fee (n : ℝ) (hl : 12 ≤ l) {y : ℝ} (hy : l ≤ y) (W : ℕ → ℝ) :
    retimingTest ((prices n).linear * score hThresh l W) (prices n).quadratic (y - l) ≤
      prefixLikelihood (exp (-y)) (waitSum (threshIdx hThresh l) W) (threshIdx hThresh l) := by
  have hξ : exp (-(y - l)) ∈ Set.Icc (0 : ℝ) (5 / 4) :=
    ⟨(exp_pos _).le, (exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hy))).trans
      (by norm_num)⟩
  have h := prices_le_prefixLikelihood n hl hξ W
  rw [← exp_add, show -(y - l) + -l = -y by ring, sq, ← exp_add,
    show -(y - l) + -(y - l) = -2 * (y - l) by ring] at h
  refine le_trans (le_of_eq ?_) h
  rw [retimingTest_apply]
  congr 1
  ring

private theorem prices_affine (x : ℝ) (hx : 0 ≤ x) :
    hMissG x * exp (4 / hW) ≤
      exp (4 / hW) * (if x ≤ 30 then hTransASmall x else hTransALarge x) *
        (365 / 10000 + 915 / 10000 * x) := by
  rw [mul_comm (hMissG x), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_comm]
  split
  · exact (div_le_iff₀ (show 0 < hTransASmall x from exp_pos _)).mp
      (hyperedge_affine_small_le hx ‹_›)
  · rename_i hlarge
    have hax : 0 < hAParam * x := mul_pos (by norm_num [hAParam])
      (lt_trans (by norm_num) (lt_of_not_ge hlarge))
    have ht : 0 < hTransALarge x := mul_pos (exp_pos _) (rpow_pos_of_pos hax _)
    exact (div_le_iff₀ ht).mp ((hyperedge_affine_large_le (lt_of_not_ge hlarge).le).trans
      (le_add_of_nonneg_left (by norm_num)))

/-- The affine comparison and the prefix bound hold for every arm with the prescribed
clock and threshold, starting anywhere above the lower age floor. -/
theorem prices_valid (ht : A.timing = timing n) (hh : A.threshold = hThresh) (hb : 12 ≤ b₀) :
    (prices n).Valid A b₀ where
  nonneg := by norm_num [prices, hAParam, hC1Param]
  upper x _ := by
    change hMissG x ≤ 2
    rw [hMissG_apply]
    exact mul_le_of_le_one_right zero_le_two (sub_le_self _ (exp_pos _).le)
  affine x hx _ := by rw [ht]; exact prices_affine x hx
  prefix_fee l hl y hy W := by
    rw [hh]
    exact prefix_fee n (hb.trans hl.1.le) hy W

/-! ### Credit on the early interval -/

private theorem clipping_bound (hn : 10 ^ 5 ≤ n) (hxn : x ≤ n ^ 2)
    {z : ℝ} (hz : z ≤ -(3 * log n)) :
    hAParam * x * exp z + hC1Param * exp (2 * z) ≤ 1 / 10 ^ 6 := by
  have hn₁ : 1 ≤ n := le_trans (by norm_num) hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have he : exp z ≤ 1 / n ^ 3 := by
    refine (exp_le_exp.mpr hz).trans_eq ?_
    rw [exp_neg, ← one_div, ← exp_log hn₀, ← exp_natCast_mul, Nat.cast_ofNat, log_exp]
  have he₂ : exp (2 * z) ≤ 1 / n := by
    have hlog := log_nonneg hn₁
    have hle : 2 * z ≤ -log n := by linarith only [hz, hlog]
    exact (exp_le_exp.mpr hle).trans_eq (by rw [exp_neg, exp_log hn₀, one_div])
  have ha : 0 ≤ hAParam := by norm_num [hAParam]
  have hc : 0 ≤ hC1Param := by norm_num [hC1Param]
  calc
    _ ≤ hAParam * n ^ 2 * (1 / n ^ 3) + hC1Param * (1 / n) := by gcongr
    _ = (hAParam + hC1Param) / n := by field_simp
    _ ≤ (hAParam + hC1Param) / 10 ^ 5 := div_le_div_of_nonneg_left (add_nonneg ha hc)
      (by norm_num) hn
    _ ≤ _ := by norm_num [hAParam, hC1Param]

private theorem prices_clipping (hn : 10 ^ 5 ≤ n) (he : (prices n).early (timing n) b₀ l)
    (hxn : (prices n).accepted x) :
    retimingError (timing n).cut b₀ l (hAParam * x) hC1Param ≤ 1 / 10 ^ 6 := by
  have hl : l ≤ b₀ + stepCutoff n - 3 * log n := he.2 (stepCutoff n) rfl
  exact clipping_bound hn hxn (z := l - b₀ - stepCutoff n) (by linarith only [hl])

private theorem credit_small (n : ℝ) (hx : x ≤ 30) :
    (prices n).credit x = exp (-(hAParam * x) / (hW + 1) - hC1Param / (2 * hW + 1) -
      1 / 10 ^ 6) := by
  simp only [prices, ite_eq_left hx, hTransASmall_apply, ← exp_add]
  congr 1
  ring

private theorem credit_large (n : ℝ) (hx : 30 < x) :
    (prices n).credit x = (hAParam * x) ^ (-1 / hW) *
      exp (-1 / (hW + 1) - hC1Param / (2 * hW + 1) - 1 / 10 ^ 6) := by
  simp only [prices, ite_eq_right hx.not_ge, hTransALarge_apply, ← mul_assoc, ← exp_add]
  rw [mul_comm, neg_div hW 1]
  congr 2
  ring

/-- The unshifted credit is paid by the remaining lifetime, including the terminal atom.
The path needs no assumptions about a network or the distribution of its word. -/
theorem prices_credit_le_endpoint {U : Speed E} {w : List (E × ℝ)} (hn : 10 ^ 5 ≤ n)
    (h : RegularSpeed (timing n) U w) (hl : (timing n).active b₀ l)
    (he : (prices n).early (timing n) b₀ l) (hx : 0 ≤ x) (hxn : (prices n).accepted x) :
    survival (timing n) U w b₀ l * (prices n).credit x ≤
      ∫ d, endpointWeight (timing n) U (b₀, d) w *
        (if l ≤ b₀ + d.1 then retimingTest ((prices n).linear * x) (prices n).quadratic
          (b₀ + d.1 - l) else 0) ∂durationBase (timing n).cut := by
  have hcut := fun H hc => (hl.2 H hc).le
  have herr := prices_clipping hn he hxn
  have hc : 0 ≤ hC1Param := by norm_num [hC1Param]
  rcases le_or_gt x 30 with hs | hs
  · rw [credit_small n hs]
    exact h.retiming_le_endpoint hl.1.le hcut (mul_nonneg (by norm_num [hAParam]) hx) hc herr
  · have ha : 1 ≤ hAParam * x := le_trans (by norm_num [hAParam])
      (mul_le_mul_of_nonneg_left hs.le (by norm_num [hAParam]))
    rw [credit_large n hs]
    exact h.retiming_large_le_endpoint hl.1.le hcut ha hc herr

/-- The hyperedge credit applies to every arm whose speed is regular on supported successful
words. Neither the threshold nor the speed on other words enters this comparison. -/
theorem prices_credited {r : E → ℝ} (hn : 10 ^ 5 ≤ n) (ht : A.timing = timing n)
    (hreg : ∀ w : List (E × ℝ), (∀ z ∈ w, z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r z.1) →
      A.event w ≠ 0 → RegularSpeed A.timing A.speed w) : A.Credited (prices n) r b₀ := by
  intro l hl he x hx hxn w hw hw₀
  have h := hreg w hw hw₀
  rw [ht] at h hl he ⊢
  refine (ENNReal.ofReal_le_ofReal (prices_credit_le_endpoint hn h hl he hx hxn)).trans ?_
  refine (Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
  refine lintegral_mono fun d => ?_
  split
  · exact (Real.eNorm_eq_ofReal
      (mul_nonneg (h.endpointWeight_nonneg _) (retimingTest_pos _ _ _).le)).le
  · simp only [mul_zero, eNorm_zero, le_refl]

end Percolation.Influence.HyperedgeClock

end

/-! ### Averaging the random disclosure multiplier -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

/-- First moment of the uniform observation multiplier. -/
private theorem mean_multiplier : (∫ ξ, ξ ∂offsetLaw 1 (5 / 4)) = 9 / 8 := by
  rw [integral_id_offsetLaw (by norm_num : (1 : ℝ) < 5 / 4)]
  norm_num

/-- Second moment of the uniform observation multiplier. -/
private theorem mean_multiplier_sq : (∫ ξ, ξ ^ 2 ∂offsetLaw 1 (5 / 4)) = 61 / 48 := by
  rw [integral_offsetLaw, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 5 / 4), integral_pow]
  norm_num

/-- Average the exponential price using its tangent at the mean exponent. -/
private theorem mean_exp_ge (A B : ℝ) :
    Real.exp (-(9 / 8 * A + 61 / 48 * B)) ≤
      ∫ ξ, Real.exp (-(ξ * A + B * ξ ^ 2)) ∂offsetLaw 1 (5 / 4) := by
  have hab : (1 : ℝ) < 5 / 4 := by norm_num
  have hprob : IsProbabilityMeasure (offsetLaw 1 (5 / 4)) := isProbabilityMeasure_offsetLaw hab
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f (offsetLaw 1 (5 / 4)) := by
    intro f hf
    have hI : IntegrableOn f (Set.Icc (1 : ℝ) (5 / 4)) := hf.integrableOn_Icc
    exact (integrable_offsetLaw_iff hab).mpr (hI.mono_set Set.Ioo_subset_Icc_self)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 9 / 8 * A + 61 / 48 * B := ⟨_, rfl⟩
  rw [← hm]
  have hexp : Integrable (fun ξ : ℝ => Real.exp (-(ξ * A + B * ξ ^ 2))) (offsetLaw 1 (5 / 4)) :=
    hint _ (by fun_prop)
  -- tangent line of `exp` at `m - g ξ`, transported to `exp (-g ξ)`
  have htan : ∀ ξ : ℝ, Real.exp (-m) * (1 + (m - (ξ * A + B * ξ ^ 2))) ≤
      Real.exp (-(ξ * A + B * ξ ^ 2)) := by
    intro ξ
    have h1 : 1 + (m - (ξ * A + B * ξ ^ 2)) ≤ Real.exp (m - (ξ * A + B * ξ ^ 2)) := by
      linarith [Real.add_one_le_exp (m - (ξ * A + B * ξ ^ 2))]
    have h2 : Real.exp (-(ξ * A + B * ξ ^ 2)) =
        Real.exp (-m) * Real.exp (m - (ξ * A + B * ξ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hlin : Integrable (fun ξ : ℝ => Real.exp (-m) * (1 + (m - (ξ * A + B * ξ ^ 2))))
      (offsetLaw 1 (5 / 4)) :=
    (hint _ (by fun_prop)).const_mul _
  have hA : Integrable (fun ξ : ℝ => A * ξ) (offsetLaw 1 (5 / 4)) :=
    (integrable_id_offsetLaw 1 (5 / 4)).const_mul A
  have hB : Integrable (fun ξ : ℝ => B * ξ ^ 2) (offsetLaw 1 (5 / 4)) :=
    (hint _ (by fun_prop)).const_mul B
  have hAB : Integrable (fun ξ : ℝ => A * ξ + B * ξ ^ 2) (offsetLaw 1 (5 / 4)) :=
    hA.add hB
  have hcomp : ∫ ξ, (1 + (m - (ξ * A + B * ξ ^ 2))) ∂offsetLaw 1 (5 / 4) = 1 := by
    have e : ∀ ξ : ℝ, (1 + (m - (ξ * A + B * ξ ^ 2))) = (1 + m) - (A * ξ + B * ξ ^ 2) :=
      fun ξ => by ring
    simp_rw [e]
    rw [integral_sub (integrable_const _) hAB, integral_add hA hB,
      integral_const_mul, integral_const_mul, integral_const, mean_multiplier,
      mean_multiplier_sq]
    simp only [probReal_univ, smul_eq_mul]
    rw [hm]
    ring
  have hlow : ∫ ξ, Real.exp (-m) * (1 + (m - (ξ * A + B * ξ ^ 2))) ∂offsetLaw 1 (5 / 4) =
      Real.exp (-m) := by
    rw [integral_const_mul, hcomp, mul_one]
  calc Real.exp (-m)
      = ∫ ξ, Real.exp (-m) * (1 + (m - (ξ * A + B * ξ ^ 2))) ∂offsetLaw 1 (5 / 4) := hlow.symm
    _ ≤ ∫ ξ, Real.exp (-(ξ * A + B * ξ ^ 2)) ∂offsetLaw 1 (5 / 4) :=
        integral_mono hlin hexp htan

/-- One-sided cost after averaging the multiplier on `[1, 5/4]`. -/
theorem discount_mean (n x : ℝ) :
    2 * (1 - ∫ ξ, (prices n).discount (timing n) ξ x ∂offsetLaw 1 (5 / 4)) ≤
      (prices n).penalty x := by
  have hd : ∀ ξ : ℝ, (prices n).discount (timing n) ξ x =
      Real.exp (-(ξ * (hAParam * x + 4 / hW) + hC1Param * ξ ^ 2)) := fun ξ => rfl
  have hp : (prices n).penalty x = 2 * (1 - Real.exp (-(9 / 8 : ℝ) * (hAParam * x + 4 / hW) -
      61 / 48 * hC1Param)) := by
    rw [show (prices n).penalty x = hMissG x from rfl, hMissG_apply]
  have hneg : -(9 / 8 * (hAParam * x + 4 / hW) + 61 / 48 * hC1Param) =
      -(9 / 8 : ℝ) * (hAParam * x + 4 / hW) - 61 / 48 * hC1Param := by ring
  have hmean := mean_exp_ge (hAParam * x + 4 / hW) hC1Param
  rw [hneg] at hmean
  simp only [hd]
  rw [hp]
  linarith

end Percolation.Influence.HyperedgeClock

end
