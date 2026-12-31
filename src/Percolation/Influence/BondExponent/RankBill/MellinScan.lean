/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.ScanMeasurable
public import Percolation.Influence.BondExponent.Scalar.MellinHigh

/-!
# Mellin comparison for a single component scan

Truncation loses at most the kernel bound times the remaining age mass. Translating the age
by `log 120` recovers the ordinary likelihood from the enlarged one. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory
open Real (exp exp_pos exp_le_exp log)

namespace Percolation.Influence.BondExponent.RankBill

/-- The coefficient of the enlarged likelihood leaves room for the tail charge. -/
theorem payment_coeff_le : bC * (120 : ℝ) ^ bAlpha ≤ 2172 / 10000 := by
  have ht : log 120 ≤ log ((2 : ℝ) ^ 7) := Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow] at ht
  have h : log 120 * bAlpha ≤ 17 / 1000 := by
    unfold bAlpha
    push_cast at ht
    linarith only [ht, Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 120)]
  refine (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)))
    (by unfold bC; positivity : 0 ≤ bC)).trans ?_
  norm_num [bC]

private theorem tail_charge {Z : ℝ} (hZ : bZStar ≤ Z) :
    bL0 ≤ bondLongCutoff Z ∧ (∫ L in Set.Ioi (bondLongCutoff Z), bDens L) * 70 ≤ 1 / 10000 := by
  have hz : 40000 ≤ log Z := (Real.le_log_iff_exp_le
    (lt_of_lt_of_le (exp_pos _) hZ)).mpr hZ
  have h : 19994 ≤ bondLongCutoff Z := by rw [bondLongCutoff_def]; linarith only [hz]
  refine ⟨le_trans (by norm_num [bL0]) h, ?_⟩
  rw [integral_bDens_Ioi]
  have he : -bAlpha * (bondLongCutoff Z - bL0) ≤ -bL0 + -bL0 := by
    unfold bAlpha bL0
    linarith only [h]
  apply le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by norm_num : (0 : ℝ) ≤ 70))
  rw [Real.exp_add]
  have hm := mul_le_mul exp_neg_bL0_le exp_neg_bL0_le (exp_pos _).le (by norm_num)
  exact (mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 70)).trans (by norm_num)

private theorem mellin_radius {y : ℕ} (hy : bKStar ≤ y) : 5 / 100 ≤ exp (-10) * √y := by
  have hy' : (5 / 100 : ℝ) ^ 2 * exp 20 ≤ (y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hy)
  rw [show (20 : ℝ) = 10 + 10 by norm_num, Real.exp_add, ← sq, ← mul_pow] at hy'
  have hs := Real.sqrt_le_sqrt hy'
  rw [Real.sqrt_sq (by positivity)] at hs
  rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  exact hs

private theorem translate_density (L : ℝ) :
    bDens L = (120 : ℝ) ^ bAlpha * bDens (L + log 120) := by
  rw [bDens_apply, bDens_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 120),
    mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem translate_likelihood (f : ℝ → ℝ)
    (hi : IntegrableOn (fun L => bDens L * f (120 * exp (-L))) (Set.Ioi bL0))
    (hn : ∀ L ∈ Set.Ioi bL0, 0 ≤ f (120 * exp (-L))) :
    (∫ L in Set.Ioi bL0, bDens L * f (exp (-L))) ≤
      (120 : ℝ) ^ bAlpha * ∫ L in Set.Ioi bL0, bDens L * f (120 * exp (-L)) := by
  let d := log 120
  let g := fun L => bDens L * f (120 * exp (-L))
  have htr : (fun x => x + d) ⁻¹' Set.Ioi (bL0 + d) = Set.Ioi bL0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, add_lt_add_iff_right]
  have hshift := (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (MeasurableEquiv.addRight d).measurableEmbedding g (Set.Ioi (bL0 + d))
  rw [htr] at hshift
  have he (L : ℝ) : bDens L * f (exp (-L)) = (120 : ℝ) ^ bAlpha * g (L + d) := by
    have ht : 120 * exp (-(L + d)) = exp (-L) := by
      rw [neg_add_rev, Real.exp_add, ← mul_assoc, Real.exp_neg, Real.exp_log (by norm_num :
        (0 : ℝ) < 120), mul_inv_cancel₀ (by norm_num), one_mul]
    unfold g
    rw [ht, ← mul_assoc, ← translate_density]
  simp_rw [he]
  rw [integral_const_mul, hshift]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ?_ ?_) (by positivity)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun L hL =>
      mul_nonneg (dens_nonneg L) (hn L hL)
  · exact (Set.Ioi_subset_Ioi (le_add_of_nonneg_right
      (Real.log_pos (by norm_num : (1 : ℝ) < 120)).le)).eventuallySubset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) {r : E → ℝ} {n : ℕ}
  (π : Fin n → E) (s : Fin n → ℝ) (v : V)

/-- The enlarged likelihood, after paying its change of density, covers the ordinary one. -/
theorem scan_credit_le (hr : ∀ e, 0 ≤ r e) :
    (∫ L in Set.Ioi bL0, bDens L * bondScanLikelihood G eqv r π s v (exp (-L))) ≤
      (120 : ℝ) ^ bAlpha * ∫ L in Set.Ioi bL0,
        bDens L * bondScanLikelihood G eqv r π s v (120 * exp (-L)) := by
  refine translate_likelihood (bondScanLikelihood G eqv r π s v)
    ((likelihood_bound G eqv v hr (d := 120) (by norm_num [Set.mem_Icc])).integrable π s) ?_
  exact fun L hL => (bondScanLikelihood_mem_Icc G eqv hr π s v (by positivity)
    (tilt_lt_one hL le_rfl).le).1

/-- The enlarged likelihood has nonnegative age integral, even for a zero-rate placement. -/
theorem scan_payment_nonneg (hr : ∀ e, 0 ≤ r e) :
    0 ≤ ∫ L in Set.Ioi bL0, bDens L * bondScanLikelihood G eqv r π s v (120 * exp (-L)) :=
  integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun L hL =>
    mul_nonneg (dens_nonneg L) (bondScanLikelihood_mem_Icc G eqv hr π s v (by positivity)
      (tilt_lt_one hL le_rfl).le).1)

/-- The Mellin estimate restricted to short ages, with a uniform additive tail allowance. -/
theorem scan_excess_le (hr : ∀ e, 0 ≤ r e) {Z : ℝ} (hZ : bZStar ≤ Z)
    (hy : bKStar ≤ bondCompRank G eqv π v) :
    (∫ L in Set.Ioc bL0 (bondLongCutoff Z), bDens L *
      (bKernel (exp (-L) * √(bondCompRank G eqv π v)) *
        (bondScanLikelihood G eqv r π s v (exp (-L)) - 1))) ≤
      bC * (120 : ℝ) ^ bAlpha * (∫ L in Set.Ioi bL0,
        bDens L * bondScanLikelihood G eqv r π s v (120 * exp (-L))) + 1 / 10000 := by
  obtain ⟨hc, ht⟩ := tail_charge hZ
  have hi := (excess_bound G eqv v hr).integrable π s
  have hm := bond_mellin_le (bKStar_pos.trans_le hy) (bondScanRate G eqv r π s v)
    (mellin_radius hy)
  rw [← intervalIntegral.integral_of_le hc, ← intervalIntegral.integral_Ioi_sub_Ioi hi hc,
    sub_eq_add_neg]
  refine add_le_add ?_ ?_
  · simpa only [bondScanLikelihood_def, mul_assoc] using hm
  rw [← integral_neg]
  refine le_trans ?_ ht
  rw [← integral_mul_const]
  refine setIntegral_mono_on (hi.mono_set (Set.Ioi_subset_Ioi hc)).neg
    ((integrableOn_bDens_Ioi _).mul_const _) measurableSet_Ioi fun L hL => ?_
  have hL' := Set.Ioi_subset_Ioi hc hL
  have he := (exp_le_exp.mpr (neg_le_neg (le_of_lt hL'))).trans exp_neg_bL0_le
  have hΛ := (bondScanLikelihood_mem_Icc G eqv hr π s v (exp_pos _).le
    (he.trans (by norm_num))).1
  rw [← mul_neg, ← mul_neg, neg_sub]
  refine mul_le_mul_of_nonneg_left ?_ (dens_nonneg L)
  exact (mul_le_of_le_one_right (kernel_mem _).1 (sub_le_self _ hΛ)).trans (kernel_mem _).2

end Percolation.Influence.BondExponent.RankBill
