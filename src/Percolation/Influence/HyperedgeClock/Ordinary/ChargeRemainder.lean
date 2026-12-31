/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ChargePointwise
public import Percolation.Influence.HyperedgeClock.Ordinary.IBP

/-!
# The remainder in the ordinary charge estimate

Select the count price according to the sign of the correction. The removed intensity
costs a decaying exponential. The stopping threshold pays for the terminal bonus and
the unit count correction over the whole age window. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock
open Real (exp)

namespace Percolation.Influence.HyperedgeClock

private theorem count_price_max {A D P W : ℝ} (hW : 0 ≤ W)
    (h : ∀ w, 0 ≤ w → w ≤ W → A + w * D ≤ P) :
    A + W * max (D + 1) 0 ≤ P + W := by
  rcases le_total 0 (D + 1) with hd | hd
  · rw [max_eq_left hd, mul_add, mul_one, ← add_assoc]
    exact add_le_add (h W hW le_rfl) le_rfl
  · have h₀ := h 0 le_rfl hW
    rw [zero_mul, add_zero] at h₀
    rw [max_eq_right hd, mul_zero, add_zero]
    exact h₀.trans (le_add_of_nonneg_right hW)

private theorem normalize_charge_bound {M X Y D T L : ℝ} (hm : 0 < M)
    (h : chargeCoeff * (X - Y) + 2 * exp (2 * L) * max (D + 1) 0 ≤
      chargeCoeff * (exp (-L) * M + hThresh ^ 2 * exp (2 * L)) + T + 2 * exp (2 * L)) :
    chargeCoeff * (1 / M * X - 1 / M * Y) + 2 / (M * exp (-2 * L)) * max (D + 1) 0 ≤
      chargeCoeff * exp (-L) + 3 * (exp (2 * L) / M) + 1 / M * T := by
  have hc : chargeCoeff * hThresh ^ 2 ≤ 1 := by norm_num [chargeCoeff, hThresh]
  have hb := mul_le_mul_of_nonneg_right hc (Real.exp_pos (2 * L)).le
  rw [neg_mul, Real.exp_neg (2 * L), div_eq_mul_inv 2, mul_inv, inv_inv]
  apply le_of_mul_le_mul_left _ hm
  field_simp
  linarith only [h, hb]

private theorem stopped_fraction_le {n L M : ℝ} (hM : stopThreshold n ≤ M)
    (hL : L ≤ 32 + stepCutoff n) : exp (2 * L) / M ≤ (1 / 160000 : ℝ) ^ 2 := by
  calc
    _ ≤ exp (2 * L) / stopThreshold n :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (stopThreshold_pos n) hM
    _ ≤ exp (-12) ^ 2 := by
      rw [stopThreshold, ← Real.exp_sub, sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hL])
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_age_le le_rfl) 2

/-- An integrable upper bound for the discarded terms, extended to the entire age ray. -/
noncomputable def chargeRemainder (L : ℝ) : ℝ :=
  (25 * (155 / 100000)) * exp (-L) + (3 * (1 / 160000) ^ 2) * hDens L

/-- The two parts of the remainder are the removed mass and the terminal corrections. -/
theorem chargeRemainder_apply (L : ℝ) : chargeRemainder L =
    (25 * (155 / 100000)) * exp (-L) + (3 * (1 / 160000) ^ 2) * hDens L := rfl

/-- The remainder can be integrated beyond the actual cutoff. -/
theorem chargeRemainder_nonneg (L : ℝ) : 0 ≤ chargeRemainder L := by
  have hd := hDens_pos L
  rw [chargeRemainder_apply]
  positivity

/-- The removed mass and the two terminal corrections cost at most `10⁻⁵` in total. -/
theorem chargeRemainder_integral : IntegrableOn chargeRemainder (Set.Ioi 12) ∧
    (∫ L in Set.Ioi 12, chargeRemainder L) ≤ 1 / 100000 := by
  have h₁ := (integrableOn_exp_neg_Ioi 12).const_mul (25 * (155 / 100000))
  have h₂ := integrableOn_hDens.const_mul (3 * (1 / 160000) ^ 2)
  refine ⟨h₁.add h₂, ?_⟩
  unfold chargeRemainder
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_exp_neg_Ioi,
    integral_hDens]
  have he := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 3 / 100)
    (by norm_num)
  linarith only [he, exp_neg_age_le (le_refl 12)]

private theorem density_charge_bound {M L T P : ℝ} (hL : 12 ≤ L)
    (hf : exp (2 * L) / M ≤ (1 / 160000 : ℝ) ^ 2)
    (hp : P ≤ chargeCoeff * exp (-L) + 3 * (exp (2 * L) / M) + 1 / M * T) :
    hDens L * P ≤ chargeRemainder L + 1 / M * (hDens L * T) := by
  have hd := (hDens_pos L).le
  refine (mul_le_mul_of_nonneg_left hp hd).trans ?_
  rw [mul_add, mul_add, ← mul_assoc, mul_left_comm (hDens L) (1 / M), chargeRemainder_apply]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · exact mul_le_mul_of_nonneg_right ((mul_le_mul (hDens_le hL) chargeCoeff_bounds.2
      chargeCoeff_bounds.1.le (by norm_num)).trans_eq (mul_comm _ _)) (Real.exp_pos _).le
  · rw [mul_comm (hDens L)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hd

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The upper integrand from integration by parts is covered by a deterministic remainder
and the mean positive likelihood excess over full-intensity atoms. -/
theorem uncensored_charge_pointwise_le (G : Network V E) (a b : V) (s : ClockState V E)
    (hs : ∀ e, 0 ≤ s.rate e) {n L : ℝ} (hM : stopThreshold n ≤ s.totalRate)
    (hL : L ∈ Set.Ioo (12 : ℝ) (32 + stepCutoff n)) :
    ordinaryIBPBound G a b s L ≤ chargeRemainder L + 1 / s.totalRate *
      (hDens L * markedPoissonExp s.rate
        (fun m π _ _ => ∑ k : Fin m, ordinaryAtomLoss G s L π k)) := by
  have hm := (stopThreshold_pos n).trans_le hM
  have h := count_price_max (by positivity : 0 ≤ 2 * exp (2 * L))
    (fun w hw hu => charge_count_price_le G s a b hs hL.1 hw hu)
  have hp := normalize_charge_bound hm h
  rw [ordinaryIBPBound_apply, ordinaryChargeGap_apply]
  simp only [chargeG, sub_zero, one_mul]
  exact density_charge_bound hL.1.le (stopped_fraction_le hM hL.2.le) hp

end Percolation.Influence.HyperedgeClock
