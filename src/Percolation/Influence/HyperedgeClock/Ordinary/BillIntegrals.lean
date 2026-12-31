/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.MarkFreeExp
public import Percolation.Influence.HyperedgeClock.Scalar.Constants
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrating the ordinary bill

The envelope has finite mass on the whole age ray. An atom sum need not be uniformly
bounded as a function of the placement. A uniform bound per atom suffices to integrate
the Poisson series term by term. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Real (exp exp_add exp_pos exp_neg exp_le_exp exp_le_one_iff exp_natCast_mul exp_one_gt_d9
  exp_bound_div_one_sub_of_interval)

namespace Percolation.Influence.HyperedgeClock

/-- The envelope is positive at every age. -/
theorem hDens_pos (L : ℝ) : 0 < hDens L := by unfold hDens hAlpha; positivity

private theorem dens_factor : hDens = fun L =>
    exp (3 / 100) * hAlpha * exp (hAlpha * 12) * exp (-hAlpha * L) := by
  funext L
  rw [hDens_apply, mul_assoc _ (exp (hAlpha * 12)), ← exp_add, show -hAlpha * (L - 12) =
    hAlpha * 12 + -hAlpha * L by ring]

/-- Integrability on the age ray, without truncating at the censoring cutoff. -/
theorem integrableOn_hDens : IntegrableOn hDens (Set.Ioi 12) := by
  rw [dens_factor]
  exact (integrableOn_exp_mul_Ioi (by norm_num [hAlpha] : -hAlpha < 0) 12).const_mul _

/-- The cost of replacing the averaged duration density by its envelope. -/
theorem integral_hDens : ∫ L in Set.Ioi 12, hDens L = exp (3 / 100) := by
  have ha : 0 < hAlpha := by norm_num [hAlpha]
  rw [dens_factor, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha), neg_mul,
    exp_neg, neg_div_neg_eq]
  field_simp

/-- A uniform density bound on the age ray. -/
theorem hDens_le {L : ℝ} (hL : 12 ≤ L) : hDens L ≤ 155 / 100000 := by
  have ha : 0 ≤ hAlpha := by norm_num [hAlpha]
  have he := exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 3 / 100) (by norm_num)
  rw [hDens_apply]
  refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hL)))).trans ?_
  exact (mul_le_mul_of_nonneg_right he ha).trans (by norm_num [hAlpha])

/-- The age floor makes even the dilated thinning parameter small. -/
theorem exp_neg_age_le {L : ℝ} (hL : 12 ≤ L) : exp (-L) ≤ 1 / 160000 := by
  have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 12
  rw [← exp_natCast_mul, mul_one, Nat.cast_ofNat] at h
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num)
    (h.trans (exp_le_exp.mpr hL)))

/-- A bounded payment against the envelope is integrable, with the same bound times
its mass. Only the values above the age floor enter the estimate. -/
theorem hDens_mul_bounds {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ L : ℝ, 12 < L → 0 ≤ f L ∧ f L ≤ C) :
    IntegrableOn (fun L => hDens L * f L) (Set.Ioi 12) ∧
      0 ≤ (∫ L in Set.Ioi 12, hDens L * f L) ∧
      (∫ L in Set.Ioi 12, hDens L * f L) ≤ exp (3 / 100) * C := by
  have hd : Measurable hDens := by unfold hDens; fun_prop
  have hi := integrableOn_hDens.mul_const C
  have hp L (hL : 12 < L) := mul_nonneg (hDens_pos L).le (hb L hL).1
  have hu L (hL : 12 < L) := mul_le_mul_of_nonneg_left (hb L hL).2 (hDens_pos L).le
  have hf : IntegrableOn (fun L => hDens L * f L) (Set.Ioi 12) := by
    refine hi.mono' (hd.mul hm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    rw [Real.norm_of_nonneg (hp L hL)]
    exact hu L hL
  refine ⟨hf, setIntegral_nonneg measurableSet_Ioi hp, ?_⟩
  exact (setIntegral_mono_on hf hi measurableSet_Ioi hu).trans_eq (by
    rw [integral_mul_const, integral_hDens])

variable {E : Type*} [Fintype E] {r : E → ℝ} {C : ℝ}

private theorem atom_sum_bounds (hr : ∀ e, 0 ≤ r e) (hC : 0 ≤ C)
    {f : ∀ m : ℕ, (Fin m → E) → Fin m → ℝ}
    (hb : ∀ m π k, 0 ≤ f m π k ∧ f m π k ≤ C) :
    0 ≤ markedPoissonExp r (fun m π _ _ => ∑ k, f m π k) ∧
      markedPoissonExp r (fun m π _ _ => ∑ k, f m π k) ≤ C * ∑ e, r e := by
  have hp m π := sum_nonneg (s := univ) fun k _ => (hb m π k).1
  refine ⟨markedPoissonExp_nonneg hr fun m π _ _ => hp m π, ?_⟩
  rw [← markedPoissonExp_atomCount, ← markedPoissonExp_const_mul]
  refine markedPoissonExp_le_of_summable hr hp (fun m π => ?_)
    (summable_poissonTerm_linear hr (C := C) fun m _ => ⟨by positivity, ?_⟩)
  · refine (sum_le_sum fun k _ => (hb m π k).2).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC

variable {f : ℝ → ∀ m : ℕ, (Fin m → E) → Fin m → ℝ}

private theorem measurable_atom_sum (r : E → ℝ)
    (hf : ∀ m π k, Measurable fun L => f L m π k) :
    Measurable fun L => markedPoissonExp r (fun m π _ _ => ∑ k, f L m π k) := by
  unfold markedPoissonExp
  refine Measurable.tsum fun m => ?_
  simp_rw [split_poissonTerm_free]
  exact measurable_const.mul (measurable_sum _ fun π _ =>
    measurable_const.mul (measurable_sum _ fun k _ => hf m π k))

private theorem integrate_term (r : E → ℝ)
    (hi : ∀ m π k, IntegrableOn (fun L => hDens L * f L m π k) (Set.Ioi 12)) (m : ℕ) :
    let F := fun L => hDens L * poissonTerm r (fun n π _ _ => ∑ k, f L n π k) m
    IntegrableOn F (Set.Ioi 12) ∧ (∫ L in Set.Ioi 12, F L) =
      poissonTerm r (fun n π _ _ => ∑ k, ∫ L in Set.Ioi 12, hDens L * f L n π k) m := by
  intro F
  let p := fun π : Fin m → E => ∏ j, r (π j)
  let c := exp (-∑ e, r e) / (m.factorial : ℝ)
  have he : F = fun L => c * ∑ π : Fin m → E, p π * ∑ k, hDens L * f L m π k := by
    funext L
    unfold F
    rw [split_poissonTerm_free, mul_left_comm, mul_sum]
    exact congrArg (c * ·) (sum_congr rfl fun π _ => by rw [mul_left_comm, mul_sum])
  have hs (π : Fin m → E) := integrable_finsetSum univ fun k _ => hi m π k
  have hw (π : Fin m → E) := (hs π).const_mul (p π)
  rw [he]
  refine ⟨(integrable_finsetSum univ fun π _ => hw π).const_mul c, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hw π), split_poissonTerm_free]
  exact congrArg (c * ·) (sum_congr rfl fun π _ => by
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => hi m π k)])

/-- Integrate a sum of bounded nonnegative atom payments under the full Poisson law.
The summable majorant for the integrated coefficients is linear in the placement size. -/
theorem integral_hDens_atomSum (hr : ∀ e, 0 ≤ r e) (hC : 0 ≤ C)
    (hf : ∀ m π k, Measurable fun L => f L m π k)
    (hb : ∀ L : ℝ, 12 < L → ∀ m π k, 0 ≤ f L m π k ∧ f L m π k ≤ C) :
    IntegrableOn (fun L => hDens L * markedPoissonExp r (fun m π _ _ => ∑ k, f L m π k))
      (Set.Ioi 12) ∧
    (∫ L in Set.Ioi 12, hDens L * markedPoissonExp r (fun m π _ _ => ∑ k, f L m π k)) =
      markedPoissonExp r (fun m π _ _ => ∑ k, ∫ L in Set.Ioi 12, hDens L * f L m π k) := by
  refine ⟨(hDens_mul_bounds (measurable_atom_sum r hf) (fun L hL =>
    atom_sum_bounds hr hC (hb L hL))).1, ?_⟩
  have hi m π k := hDens_mul_bounds (hf m π k) (fun L hL => hb L hL m π k)
  let F := fun m (L : ℝ) => hDens L * poissonTerm r (fun n π _ _ => ∑ k, f L n π k) m
  have ht := integrate_term (f := f) r (fun m π k => (hi m π k).1)
  have hs : Summable fun m => ∫ L in Set.Ioi 12, ‖F m L‖ := by
    refine (summable_poissonTerm_atomSum hr (mul_nonneg (exp_pos (3 / 100)).le hC)
      (f := fun m π k => ∫ L in Set.Ioi 12, hDens L * f L m π k)
      (fun m π k => (hi m π k).2)).congr fun m => ?_
    rw [← (ht m).2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    refine (Real.norm_of_nonneg (show 0 ≤ F m L from ?_)).symm
    unfold F
    rw [split_poissonTerm_free]
    exact mul_nonneg (hDens_pos L).le (mul_nonneg (by positivity) (sum_nonneg fun π _ =>
      mul_nonneg (prod_nonneg fun _ _ => hr _) (sum_nonneg fun k _ => (hb L hL m π k).1)))
  simp only [markedPoissonExp, ← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm (F := F) (fun m => (ht m).1) hs).symm.trans
    (tsum_congr fun m => (ht m).2)

end Percolation.Influence.HyperedgeClock
