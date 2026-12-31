/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scalar.Transfer
public import Percolation.Influence.BondExponent.Scalar.Miss
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Percolation.Influence.BondExponent.Clock.Node
public import Percolation.Influence.BondExponent.Scan.SecondMoment
public import Percolation.Influence.Clock.Step.DelayPrice
public import Percolation.Influence.Clock.Step.Screen

/-!
# Affine loss bound for the bond clock

Complete the square on the bounded interval and use the log-score tail for larger scores.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open Real

namespace Percolation.Influence.BondExponent

private theorem discount_lower : 1 - 1 / bW ≤ exp (-(1 / bW)) := by
  rw [sub_eq_neg_add]
  exact add_one_le_exp _

private theorem affine_small {x : ℝ} (hx : 0 ≤ x) (hx25 : x ≤ 25) :
    0 < bTransA x ∧ bMissG x ≤ (315 / 10000 + 1017 / 10000 * x) *
      (exp (-(1 / bW)) * bTransA x) := by
  have hpos : 0 < 1 - bAParam * x / (1 + bW) - bC1Param / (1 + 2 * bW) := by
    unfold bW bAParam bC1Param
    linarith only [hx25]
  have h := bTransA_lower hx
  refine ⟨hpos.trans_le h, (bMissG_le_quadratic hx hx25).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul discount_lower h hpos.le (exp_pos _).le) (by positivity))
  unfold bW bAParam bC1Param
  linear_combination (norm := (rw [← neg_nonneg]; ring_nf; positivity))
    7 / 10000 * sq_nonneg (x - 11 / 5)

private theorem tail_power_le {x : ℝ} (hx : 25 ≤ x) :
    (bAParam * x) ^ (1 / bW) ≤ 45 / 1000 * x := by
  have hs : -1 ≤ bAParam * x - 1 := by unfold bAParam; linarith only [hx]
  have ht := rpow_one_add_le_one_add_mul_self hs (by norm_num [bW] : 0 ≤ 1 / bW)
    (by norm_num [bW])
  rw [add_sub_cancel] at ht
  unfold bAParam bW at *
  linarith only [ht, hx]

private theorem affine_large {x : ℝ} (hx : 25 ≤ x) :
    0 < bTransA x ∧ bMissG x ≤ (315 / 10000 + 1017 / 10000 * x) *
      (exp (-(1 / bW)) * bTransA x) := by
  have ha : 1 ≤ bAParam * x := by unfold bAParam; linarith only [hx]
  have ha₀ := zero_lt_one.trans_le ha
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hp : 0 < 1 - 1 / (1 + bW) - bC1Param / (1 + 2 * bW) := by norm_num [bW, bC1Param]
  have hr := rpow_pos_of_pos ha₀ (-(1 / bW))
  have h := bTransA_lower_tail ha
  refine ⟨(mul_pos hr hp).trans_le h, (bMissG_le_two x).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul discount_lower h (mul_pos hr hp).le (exp_pos _).le) (by positivity))
  rw [rpow_neg ha₀.le, inv_mul_eq_div, ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (tail_power_le hx) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  unfold bW bC1Param
  linarith only [hx₀]

/-- The two-arm loss, including the waiting-time discount and transfer, is affine-bounded. -/
theorem bond_affine_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (1 / bW) * bMissG x / bTransA x ≤
      (315 / 10000 : ℝ) + (1017 / 10000 : ℝ) * x := by
  obtain ⟨hpos, h⟩ := (le_total x 25).elim (affine_small hx) affine_large
  rw [div_le_iff₀ hpos, ← le_div_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg,
    mul_assoc, mul_comm (bTransA x)]
  exact h

end Percolation.Influence.BondExponent

/-! ### Numerical credit for a retimed observation -/

section

open MeasureTheory ProbabilityTheory Real Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

/-- The bond comparison accepts every score and omits no terminal interval. -/
noncomputable def prices : DelayParameters :=
  ⟨bAParam, bC1Param, 1, 315 / 10000, 1017 / 10000, bMissG, bTransA, fun _ => True, 0⟩

/-- Parameters of the uncensored delay comparison. -/
theorem prices_def : prices =
    ⟨bAParam, bC1Param, 1, 315 / 10000, 1017 / 10000, bMissG, bTransA, fun _ => True, 0⟩ := rfl

/-- Every score receives the full bond credit. -/
@[simp] theorem prices_accepted (x : ℝ) : prices.accepted x := trivial

/-- The doubled one-sided penalty is measurable in the score. -/
@[fun_prop] theorem measurable_prices_penalty : Measurable prices.penalty := by
  have hm : StronglyMeasurable fun z : ℝ × ℝ =>
      1 - exp (-z.2 * (bAParam * z.1 + 1 / bW) - bC1Param * z.2 ^ 2) := by fun_prop
  exact (hm.integral_prod_right' (ν := volume.restrict (Set.Ioo 0 1))).measurable.const_mul 2

/-- The penalty is nonnegative on the positive part of the wait score. -/
theorem prices_penalty_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ prices.penalty x := by
  change 0 ≤ bMissG x
  rw [bMissG_apply]
  refine mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioo fun ξ hξ => ?_)
  refine sub_nonneg.mpr (exp_le_one_iff.mpr ?_)
  rw [neg_mul, ← neg_add']
  have hξ₀ := hξ.1.le
  unfold bAParam bC1Param bW
  exact neg_nonpos.mpr (by positivity)

/-- The initial bond prefix is long enough for the exponential score bound. -/
theorem threshIdx_bL0 : 6000000 ≤ threshIdx bThresh bL0 := by
  rw [← Nat.cast_le (α := ℝ), threshIdx_def]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show 2 * bL0 = ((20 : ℕ) : ℝ) by norm_num [bL0]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_exp_natCast 20) (sq_nonneg _))
  norm_num [bThresh]

private theorem scaled_sqrt_le {l : ℝ} (ht : exp (-l) ≤ 1 / 20000) :
    exp (-l) * √(threshIdx bThresh l) ≤ bAParam := by
  have hk : (threshIdx bThresh l : ℝ) ≤ bThresh ^ 2 * exp (2 * l) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  apply le_of_sq_le_sq _ (by norm_num [bAParam])
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ exp (-l) ^ 2 * (bThresh ^ 2 * exp (2 * l) + 1) :=
      mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    _ = bThresh ^ 2 + exp (-l) ^ 2 := by
      rw [mul_add, mul_one, mul_left_comm (exp (-l) ^ 2) (bThresh ^ 2), sq (exp (-l)),
        ← exp_add, ← exp_add, show -l + -l + 2 * l = 0 by ring, exp_zero, mul_one]
    _ ≤ bThresh ^ 2 + (1 / 20000) ^ 2 := by gcongr
    _ ≤ bAParam ^ 2 := by norm_num [bThresh, bAParam]

/-- Likelihood lower bound for the retained prefix, including both endpoints of the
multiplier interval. The waits need not be nonnegative. -/
theorem prices_prefixLikelihood {l ξ : ℝ} (hl : bL0 ≤ l) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (W : ℕ → ℝ) :
    exp (-(ξ * prices.linear * score bThresh l W + prices.quadratic * ξ ^ 2)) ≤
      prefixLikelihood (ξ * exp (-l)) (waitSum (threshIdx bThresh l) W) (threshIdx bThresh l) := by
  have ht := (exp_le_exp.mpr (neg_le_neg hl)).trans exp_neg_bL0_le
  have hu := (mul_le_of_le_one_left (exp_pos (-l)).le hξ').trans ht
  have hu' : ξ * exp (-l) ≤ 1 / 4 := hu.trans (by norm_num)
  have hk : 1 ≤ threshIdx bThresh l := Nat.ceil_pos.mpr (by unfold bThresh; positivity)
  have ha : ξ * exp (-l) * √(threshIdx bThresh l) ≤ ξ * bAParam := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (scaled_sqrt_le ht) hξ
  have hc : (1 / 2 + ξ * exp (-l)) * (ξ * exp (-l) * √(threshIdx bThresh l)) ^ 2 ≤
      bC1Param * ξ ^ 2 := by
    calc
      _ ≤ (1 / 2 + 1 / 20000) * (ξ * bAParam) ^ 2 := by gcongr
      _ = ((1 / 2 + 1 / 20000) * bAParam ^ 2) * ξ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [bAParam, bC1Param]) (sq_nonneg _)
  have hp : 0 < 1 - ξ * exp (-l) := sub_pos.mpr (hu'.trans_lt (by norm_num))
  have hpos : 0 < prefixLikelihood (ξ * exp (-l)) (waitSum (threshIdx bThresh l) W)
      (threshIdx bThresh l) := mul_pos (exp_pos _) (pow_pos hp _)
  rw [← le_log_iff_exp_le hpos, neg_le]
  exact neg_log_prefixLikelihood_le (mul_nonneg hξ (exp_pos _).le) hu' hk ha hc

private theorem retiming_le_prefix {l y : ℝ} (hl : bL0 ≤ l) (hy : l ≤ y) (W : ℕ → ℝ) :
    retimingTest (prices.linear * score bThresh l W) prices.quadratic (y - l) ≤
      prefixLikelihood (exp (-y)) (waitSum (threshIdx bThresh l) W) (threshIdx bThresh l) := by
  have h := prices_prefixLikelihood hl (exp_pos (-(y - l))).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hy))) W
  rw [← exp_add, show -(y - l) + -l = -y by ring] at h
  refine le_trans (le_of_eq ?_) h
  rw [retimingTest_apply, show -2 * (y - l) = -(y - l) + -(y - l) by ring, exp_add]
  congr 1
  ring

private theorem bTransA_eq_retiming (x : ℝ) :
    bTransA x = ∫ y in Set.Ioi 0, 1 / bW * exp (-y / bW) *
      retimingTest (bAParam * x) bC1Param y := by
  simp only [bTransA_apply, retimingTest_apply, neg_mul]

private theorem bTransA_pos {x : ℝ} (hx : 0 ≤ x) : 0 < bTransA x := by
  rw [bTransA_eq_retiming]
  exact (exp_pos _).trans_le (retiming_le_integral (cut := none) (b := bL0) (l := bL0)
    (err := 0) (by norm_num [bW]) (mul_nonneg (by norm_num [bAParam]) hx)
    (by norm_num [bC1Param]) le_rfl)

/-- The bond affine estimate and the likelihood at a later observation give valid prices. -/
theorem prices_valid {E : Type*} {A : ArmTest E} (ht : A.timing = timing)
    (hh : A.threshold = bThresh) : prices.Valid A bL0 where
  nonneg := by norm_num [prices_def, bAParam, bC1Param]
  upper x _ := bMissG_le_two x
  affine x hx _ := by
    rw [ht]
    have h := (div_le_iff₀ (bTransA_pos hx)).mp (bond_affine_le hx)
    rw [mul_comm (exp _), mul_comm _ (bTransA x)] at h
    exact h
  prefix_fee l hl y hy W := by
    rw [hh]
    exact retiming_le_prefix hl.1.le hy W

/-- On any regular uncensored speed path with the bond budget, the physical residual
wait credits at least the full transfer integral. -/
theorem survival_mul_bTransA_le {E : Type*} {U : Speed E} {w : List (E × ℝ)}
    {b l x : ℝ} (h : RegularSpeed timing U w) (hl : b ≤ l) (hx : 0 ≤ x) :
    survival timing U w b l * bTransA x ≤
      ∫ d : ℝ × Bool, endpointWeight timing U (b, d) w *
        (if l ≤ b + d.1 then retimingTest (bAParam * x) bC1Param (b + d.1 - l) else 0)
        ∂durationBase timing.cut := by
  have ha := mul_nonneg (by norm_num [bAParam] : 0 ≤ bAParam) hx
  have hc : 0 ≤ bC1Param := by norm_num [bC1Param]
  rw [bTransA_eq_retiming]
  exact h.integral_residualTime_le hl (fun _ hcut => by cases hcut)
    (monotone_retimingTest ha hc) (fun y => (retimingTest_pos _ _ y).le)
    (retimingTest_le_one ha hc)

/-- The credit comparison needs regular speeds only on supported successful words.
It is independent of the graph, the initial offset and the threshold. -/
theorem prices_credited {E : Type*} {A : ArmTest E} {r : E → ℝ} {b : ℝ}
    (ht : A.timing = timing)
    (hreg : ∀ w : List (E × ℝ), (∀ z ∈ w, z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r z.1) →
      A.event w ≠ 0 → RegularSpeed A.timing A.speed w) : A.Credited prices r b := by
  intro l hl _ x hx _ w hw he
  have h := hreg w hw he
  rw [ht] at h ⊢
  refine (ENNReal.ofReal_le_ofReal (survival_mul_bTransA_le h hl.1.le hx)).trans
    ((Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans ?_))
  refine lintegral_mono fun d => ?_
  split
  · exact (Real.eNorm_eq_ofReal (mul_nonneg (h.endpointWeight_nonneg _)
      (retimingTest_pos _ _ _).le)).le
  · rw [mul_zero, eNorm_zero]

end Percolation.Influence.BondExponent

end

/-! ### Averaging the random disclosure multiplier -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.BondExponent

/-- The bond discount written out with the explicit exponent. -/
private theorem discount_eq (ξ x : ℝ) :
    prices.discount timing ξ x =
      Real.exp (-(ξ * (bAParam * x + 1 / bW) + bC1Param * ξ ^ 2)) := by
  change Real.exp (-(ξ * (bAParam * x + 1 / bW) + bC1Param * ξ ^ 2)) = _
  rfl

/-- The survival discount is bounded above by one for nonnegative scores. -/
theorem discount_le_one {ξ : ℝ} (hξ : 0 ≤ ξ) (x : ℝ) (hx : 0 ≤ x) :
    prices.discount timing ξ x ≤ 1 := by
  rw [discount_eq]
  refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (mul_nonneg hξ ?_) ?_))
  · unfold bAParam bW
    exact add_nonneg (mul_nonneg (by norm_num) hx) (by norm_num)
  · exact mul_nonneg (by unfold bC1Param; norm_num) (sq_nonneg ξ)

/-- Integrability of the discount, including at the endpoints. -/
private theorem discount_integrable (x : ℝ) :
    Integrable (fun ξ => prices.discount timing ξ x) (offsetLaw 0 1) := by
  refine (integrable_offsetLaw_iff zero_lt_one).mpr ?_
  have hc : Continuous fun ξ : ℝ => prices.discount timing ξ x := by
    simp only [discount_eq]
    fun_prop
  exact (hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self

/-- The averaged one-sided loss is the bond loss function. -/
theorem discount_mean (x : ℝ) :
    2 * (1 - ∫ ξ, prices.discount timing ξ x ∂offsetLaw 0 1) ≤ prices.penalty x := by
  have hint := (integrable_offsetLaw_iff zero_lt_one).mp (discount_integrable x)
  change 2 * (1 - ∫ ξ, prices.discount timing ξ x ∂offsetLaw 0 1) ≤ bMissG x
  rw [bMissG_apply, integral_offsetLaw, sub_zero, div_one, one_mul]
  have hfun : ∀ ξ : ℝ, 1 - Real.exp (-ξ * (bAParam * x + 1 / bW) - bC1Param * ξ ^ 2) =
      1 - prices.discount timing ξ x := by
    intro ξ
    rw [discount_eq]
    congr 2
    ring
  have hsub : ∫ ξ in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-ξ * (bAParam * x + 1 / bW) -
      bC1Param * ξ ^ 2)) = 1 - ∫ ξ in Set.Ioo (0 : ℝ) 1, prices.discount timing ξ x := by
    simp only [hfun]
    rw [integral_sub (integrableOn_const (by simp)) hint]
    simp only [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one,
      sub_zero, one_smul]
  rw [hsub]

end Percolation.Influence.BondExponent

end
