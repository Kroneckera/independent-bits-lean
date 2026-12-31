/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate
public import Percolation.Giant.Merger.ReserveFunction

/-!
# Paying for inverse marginal reserves

Use the square tail of the crossing rates twice: at threshold zero and along the curve
`exp (poincareLevel t)`. Integrating the latter estimate against `exp t` accounts for
the excess weight `poincareU - 1`. The expected cost of all positive crossings is at most
`10 ^ 6` times the total rate. See `GUIDE.md` §8.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory Set

namespace Percolation

/-! ### Layer representation of the reserve weight -/

private theorem le_log_poincareU_iff {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    t ≤ Real.log (poincareU v) ↔ poincareLevel t ≤ v := by
  have h : (poincareLevel t / 9800) ^ (3 / 5 : ℝ) ≤ (v / 9800) ^ (3 / 5 : ℝ) ↔
      poincareLevel t ≤ v := by
    have hlevel := poincareLevel_pos ht.le
    rw [Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num),
      div_le_div_iff_of_pos_right (by norm_num)]
  rw [rpow_poincareLevel_div ht.le] at h
  rw [← h, poincareU, Real.log_exp, mul_comm (5 / 2 : ℝ),
    ← div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 2), le_max_iff,
    or_iff_left (not_le.2 (by positivity : 0 < t / (5 / 2)))]
  constructor <;> intro hle <;> linarith only [hle]

-- A compactly supported layer on the positive half-line, including for `R ≤ 1`.
private noncomputable def reserveLayer (R : ℝ) : ℝ → ℝ :=
  (Iic (Real.log (poincareU (Real.posLog R)))).indicator Real.exp

private theorem integrableOn_reserveLayer (R : ℝ) : IntegrableOn (reserveLayer R) (Ioi 0) := by
  rw [reserveLayer, integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
    inter_comm, Ioi_inter_Iic]
  exact Real.continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integral_reserveLayer (R : ℝ) :
    ∫ t in Ioi (0 : ℝ), reserveLayer R t = poincareU (Real.posLog R) - 1 := by
  have hu := one_le_poincareU (Real.posLog R)
  rw [reserveLayer, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (Real.log_nonneg hu), integral_exp,
    Real.exp_log (zero_lt_one.trans_le hu), Real.exp_zero]

private theorem reserveLayer_eq {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    reserveLayer R t = if Real.exp (poincareLevel t) ≤ R then Real.exp t else 0 := by
  have hlevel := Real.one_lt_exp_iff.2 (poincareLevel_pos ht.le)
  have h : t ∈ Set.Iic (Real.log (poincareU (Real.posLog R))) ↔
      Real.exp (poincareLevel t) ≤ R := by
    rw [Set.mem_Iic, le_log_poincareU_iff Real.posLog_nonneg ht, Real.posLog_eq_log_max_one hR,
      Real.le_log_iff_exp_le (zero_lt_one.trans_le (le_max_left _ _)),
      le_max_iff, or_iff_right hlevel.not_ge]
  simp only [reserveLayer, Set.indicator_apply, h]

-- Keep the full linear and quadratic terms, rather than splitting the sum at rate one.
private theorem div_deriv_le {R : ℝ} (hR : 0 ≤ R) :
    (if 0 < R then R / (poincareC⁻¹ * poincareG R) else 0) ≤
      poincareC * (R + R ^ 2 + R ^ 2 * ∫ t in Ioi (0 : ℝ), reserveLayer R t) := by
  rw [integral_reserveLayer, mul_sub, mul_one, add_assoc, add_sub_cancel]
  rcases hR.eq_or_lt with h | h
  · subst R
    simp only [lt_self_iff_false, ↓reduceIte, sq, zero_mul, add_zero, mul_zero, le_refl]
  rw [ite_eq_left h, div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ poincareC_pos.le
  rcases le_or_gt R 1 with h₁ | h₁
  · rw [poincareG_of_le_one h₁, inv_one, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_poincareU _)))
  rw [poincareG_of_one_lt h₁, one_div, inv_inv, ← mul_assoc, ← sq,
    Real.posLog_eq_log (h₁.le.trans (le_abs_self _))]
  exact le_add_of_nonneg_left hR

/-! ### Summing over pairs and integrating the crossing tail -/

variable {V E : Type*} [Finite V] [Fintype E] {G : Network V E} {r : E → ℝ}

private noncomputable def layerCost (G : Network V E) (r : E → ℝ) (π : Setoid V) (t : ℝ) : ℝ :=
  ∑ P ∈ π.classPairs, G.crossingRate r π P ^ 2 * reserveLayer (G.crossingRate r π P) t

private theorem integrableOn_layerCost (G : Network V E) (r : E → ℝ) (π : Setoid V) :
    IntegrableOn (layerCost G r π) (Ioi 0) :=
  integrable_finsetSum _ fun _ _ => (integrableOn_reserveLayer _).const_mul _

private theorem layerCost_eq (hr : ∀ e, 0 ≤ r e) (π : Setoid V) {t : ℝ} (ht : 0 < t) :
    layerCost G r π t = Real.exp t * ∑ P ∈ π.classPairs with
      Real.exp (poincareLevel t) ≤ G.crossingRate r π P, G.crossingRate r π P ^ 2 := by
  rw [layerCost, sum_filter, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [reserveLayer_eq ht (G.crossingRate_nonneg hr π P)]
  split
  · exact mul_comm _ _
  · rw [mul_zero, mul_zero]

private theorem sum_div_deriv_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (π : Setoid V) :
    (∑ P ∈ π.classPairs, if 0 < G.crossingRate r π P then
        G.crossingRate r π P / (poincareC⁻¹ * poincareG (G.crossingRate r π P)) else 0) ≤
      poincareC * ((∑ e, r e) + (∑ P ∈ π.classPairs, G.crossingRate r π P ^ 2) +
        ∫ t in Ioi (0 : ℝ), layerCost G r π t) := by
  refine (sum_le_sum fun P _ => div_deriv_le (G.crossingRate_nonneg hr π P)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hG.sum_crossingRate_le hr π)
    le_rfl) ?_) poincareC_pos.le
  unfold layerCost
  rw [integral_finsetSum _ fun _ _ => (integrableOn_reserveLayer _).const_mul _]
  exact le_of_eq (sum_congr rfl fun _ _ => (integral_const_mul _ _).symm)

variable [DecidableEq E]

-- At the chosen threshold the square tail decays like `exp (-(3 / 2 + 2 * t))`.
-- Multiplication by the layer weight `exp t` leaves an integrable exponential.
private theorem bernExp_layerCost_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht : 0 < t) :
    bernExp (rateBias r) (fun ω => layerCost G r (G.conn ω) t) ≤
      32 * (∑ e, r e) * Real.exp (-(3 / 2)) * Real.exp (-t) := by
  have hlevel := Real.one_lt_exp_iff.2 (poincareLevel_pos ht.le)
  have h := hG.bernExp_sum_sq_crossingRate_le hr (Real.exp_pos (poincareLevel t)).le
  have hz : 0 ≤ 1.3 + 2 / 5 * t - 1 := by linarith only [ht]
  rw [Real.posLog_eq_log (hlevel.le.trans (le_abs_self _)), Real.log_exp,
    rpow_poincareLevel_div ht.le, max_eq_left hz] at h
  rw [bernExp_congr _ (fun ω => layerCost_eq (G := G) hr (G.conn ω) ht), bernExp_const_mul]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc _ _ (Real.exp (-t)), ← Real.exp_add]
  congr 2
  ring

private theorem bernExp_integral_layerCost (G : Network V E) (r : E → ℝ) :
    bernExp (rateBias r) (fun ω => ∫ t in Ioi (0 : ℝ), layerCost G r (G.conn ω) t) =
      ∫ t in Ioi (0 : ℝ), bernExp (rateBias r) (fun ω => layerCost G r (G.conn ω) t) := by
  unfold bernExp
  rw [integral_finsetSum _ fun _ _ => (integrableOn_layerCost _ _ _).const_mul _]
  exact sum_congr rfl fun _ _ => (integral_const_mul _ _).symm

private theorem bernExp_integral_layerCost_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) :
    bernExp (rateBias r) (fun ω => ∫ t in Ioi (0 : ℝ), layerCost G r (G.conn ω) t) ≤
      32 * (∑ e, r e) * Real.exp (-(3 / 2)) := by
  rw [bernExp_integral_layerCost]
  refine (integral_mono_of_nonneg ?_ ((integrableOn_exp_neg_Ioi 0).const_mul
    (32 * (∑ e, r e) * Real.exp (-(3 / 2)))) (ae_restrict_of_forall_mem measurableSet_Ioi
      fun _ ht => bernExp_layerCost_le hG hr ht)).trans_eq ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      bernExp_nonneg (isBias_rateBias hr) fun ω => ?_
    rw [layerCost_eq hr (G.conn ω) ht]
    exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-! ### Combining the three contributions -/

private theorem exp_neg_three_halves_le : Real.exp (-(3 / 2)) ≤ 0.23 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 5
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith only [h]

-- Factor off two powers of ten before estimating the numerical coefficient.
private theorem poincareC_mul_le :
    poincareC * (1 + 32 * (1 + Real.exp (-(3 / 2)))) ≤ (10 : ℝ) ^ 6 := by
  have hfactor : (24700 : ℝ) = 247 * 10 ^ 2 := by norm_num
  calc
    _ ≤ 24700 * (1 + 32 * (1 + (0.23 : ℝ))) := by
      gcongr
      · exact poincareC_lt.le
      · exact exp_neg_three_halves_le
    _ = 247 * (1 + 32 * (1 + (0.23 : ℝ))) * 10 ^ 2 := by rw [hfactor, mul_right_comm]
    _ ≤ (10 : ℝ) ^ 4 * 10 ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (10 : ℝ) ^ 6 := (pow_add (10 : ℝ) 4 2).symm

private theorem reserve_total_le {M : ℝ} (hM : 0 ≤ M) :
    poincareC * (M + 32 * M + 32 * M * Real.exp (-(3 / 2))) ≤ (10 : ℝ) ^ 6 * M := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right poincareC_mul_le hM)
  ring

/-- The expected sum of crossing rates divided by the marginal reserve is at most
`10 ^ 6` times the total edge rate. Only the bond condition and nonnegativity are needed. -/
theorem bernExp_sum_crossingRate_div_deriv_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) :
    bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs,
      if 0 < G.crossingRate r (G.conn ω) P then
        G.crossingRate r (G.conn ω) P / (poincareC⁻¹ * poincareG (G.crossingRate r (G.conn ω) P))
      else 0) ≤ (10 : ℝ) ^ 6 * ∑ e, r e := by
  have hsq := hG.bernExp_sum_sq_crossingRate_le_mul_sum hr
  refine (bernExp_mono (isBias_rateBias hr) fun ω => sum_div_deriv_le hG hr (G.conn ω)).trans ?_
  rw [bernExp_const_mul, bernExp_add, bernExp_add, bernExp_const]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsq)
    (bernExp_integral_layerCost_le hG hr)) poincareC_pos.le).trans
      (reserve_total_le (sum_nonneg fun e _ => hr e))

end Percolation
