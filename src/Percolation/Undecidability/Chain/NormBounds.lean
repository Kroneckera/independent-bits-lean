/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.HarrisComparison
public import Percolation.Undecidability.Chain.StageCosts

/-!
# Summable bounds for stage norms

The sum of weak rates bounds the product of the comparison norms. The pair cost and
the total break probability then control the two errors and both break norms.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Bounds on the five quantities needed to compare the products of the stage laws. -/
structure StageNormBounds (C : SerialChain (Fin 6)) (h ρ K : ℝ) : Prop where
  /-- Simultaneous independent hit weights have bounded product. -/
  prod_le : ∏ z, stageHNorm h (C.stages z).compIntactWeight ≤ K
  /-- Each factor of this product is at least one. -/
  one_le : ∀ z, 1 ≤ stageHNorm h (C.stages z).compIntactWeight
  /-- Excluding breaks and decorrelating the hits costs order `ρ`. -/
  intact_error : ∑ z, stageHNorm h
    ((C.stages z).trueIntactWeight - (C.stages z).compIntactWeight) ≤ K * ρ
  /-- The total weighted mass of both break laws is of order `ρ`. -/
  breaks : ∑ z, (stageHNorm h (C.stages z).trueBreakWeight +
    stageHNorm h (C.stages z).compBreakWeight) ≤ K * ρ
  /-- Erasing the free pairs costs only order `ρ^(7/4)`. -/
  break_error : ∑ z, stageHNorm h
    ((C.stages z).trueBreakWeight - (C.stages z).compBreakWeight) ≤ K * ρ ^ (7 / 4 : ℝ)

variable {C : SerialChain (Fin 6)} {h ρ K : ℝ}

private theorem generating_factor (hh : 0 < h) (hh1 : h ≤ 1) (C : SerialChain (Fin 6))
    (z : Fin C.len) (i : Fin 4) :
    1 + (h⁻¹ - 1) * (C.stages z).hitProb (weakProbe i) ∈
      Set.Icc 1 (Real.exp (stageRateM C h z i)) := by
  have ht : 0 ≤ (C.stages z).hitProb (weakProbe i) := bernProb_nonneg (C.stages z).isBias _
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((one_le_inv₀ hh).mpr hh1)) ht), ?_⟩
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [stageRateM, div_eq_inv_mul, add_comm 1]
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) ht) le_rfl

private theorem comp_intact_product (hh : 0 < h) (hh1 : h ≤ 1)
    (hl : ∀ i, chainLambda C h i ≤ 2 + K) :
    ∏ z, stageHNorm h (C.stages z).compIntactWeight ≤ Real.exp (4 * (2 + K)) := by
  have hs : ∑ i, chainLambda C h i ≤ 4 * (2 + K) := by
    refine (sum_le_sum (s := univ) fun i _ => hl i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  simp_rw [stageHNorm_compIntactWeight_eq, chainLambda, Real.exp_sum]
  rw [prod_comm]
  exact prod_le_prod₀ (fun i _ => prod_nonneg fun z _ =>
    zero_le_one.trans (generating_factor hh hh1 C z i).1)
    (fun i _ => prod_le_prod₀ (fun z _ => zero_le_one.trans (generating_factor hh hh1 C z i).1)
      fun z _ => (generating_factor hh hh1 C z i).2)

private theorem of_cost_bounds (hh : 0 < h) (hh1 : h ≤ 1) (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (hk : 0 < K) (hc : ∑ z, pairCost (C.stages z) h ≤ K * ρ ^ (7 / 4 : ℝ))
    (hd : ∑ z, (C.stages z).breakProb ≤ ρ) (hl : ∀ i, chainLambda C h i ≤ 2 + K) :
    StageNormBounds C h ρ (2 * (Real.exp (4 * (2 + K)) + 4 * K) + 4 * K) := by
  let M := Real.exp (4 * (2 + K))
  let U := M + 4 * K
  have hm : 0 < M := Real.exp_pos _
  have hu : 0 < U := by unfold U; positivity
  have h1 (z) : 1 ≤ stageHNorm h (C.stages z).compIntactWeight := by
    rw [stageHNorm_compIntactWeight_eq]
    exact one_le_prod₀ fun i _ => (generating_factor hh hh1 C z i).1
  have hprod := comp_intact_product hh hh1 hl
  have he : ∑ z, stageHNorm h
      (uncondIntactWeight (C.stages z) - (C.stages z).compIntactWeight) ≤
      4 * K * ρ ^ (7 / 4 : ℝ) := by
    refine (sum_le_sum (s := univ) fun z _ => (stage_pair_errors C z hh hh1).1).trans ?_
    rw [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have hb : ∑ z, stageHNorm h ((C.stages z).trueBreakWeight - (C.stages z).compBreakWeight) ≤
      4 * K * ρ ^ (7 / 4 : ℝ) := by
    refine (sum_le_sum (s := univ) fun z _ => (stage_pair_errors C z hh hh1).2).trans ?_
    rw [← mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by norm_num)
  have ht : ρ ^ (7 / 4 : ℝ) ≤ ρ := by
    conv_rhs => rw [← Real.rpow_one ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have hU (z : Fin C.len) : stageHNorm h (uncondIntactWeight (C.stages z)) ≤ U := by
    refine (stageHNorm_le_add_sub hh _ (C.stages z).compIntactWeight).trans (add_le_add ?_ ?_)
    · refine le_trans ?_ hprod
      simpa only [prod_singleton] using prod_le_prod_of_subset_of_one_le₀
        (f := fun w => stageHNorm h (C.stages w).compIntactWeight) (subset_univ {z})
        (fun _ _ => stageHNorm_nonneg hh _) (fun w _ _ => h1 w)
    · refine le_trans ?_ (he.trans (mul_le_of_le_one_right (by positivity) (ht.trans hr1)))
      exact single_le_sum (f := fun w => stageHNorm h
        (uncondIntactWeight (C.stages w) - (C.stages w).compIntactWeight))
        (fun _ _ => stageHNorm_nonneg hh _) (mem_univ z)
  have hn : ∑ z, stageHNorm h (C.stages z).compBreakWeight ≤ U * ρ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hu.le)
    rw [mul_sum]
    exact sum_le_sum fun z _ => (stage_break_harris hh hh1 _).trans
      (mul_le_mul_of_nonneg_right (hU z) (bernProb_nonneg (C.stages z).isBias _))
  have hkr := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * K by positivity)
  refine ⟨hprod.trans (by change M ≤ 2 * U + 4 * K; unfold U; linarith only [hm, hk]), h1,
    ?_, ?_, hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Real.rpow_nonneg hr.le _))⟩
  · have htri (z : Fin C.len) := stageHNorm_add_le hh
      ((C.stages z).trueIntactWeight - uncondIntactWeight (C.stages z))
      (uncondIntactWeight (C.stages z) - (C.stages z).compIntactWeight)
    simp only [sub_add_sub_cancel, stageHNorm_trueIntact_sub_uncond_eq] at htri
    refine (sum_le_sum (s := univ) fun z _ => htri z).trans ?_
    rw [sum_add_distrib]
    refine (add_le_add hn (he.trans hkr)).trans ?_
    change U * ρ + 4 * K * ρ ≤ (2 * U + 4 * K) * ρ
    linarith only [mul_nonneg hu.le hr.le]
  · rw [sum_add_distrib]
    have htri := sum_le_sum (s := univ) fun z _ => stageHNorm_le_add_sub hh
      (C.stages z).trueBreakWeight (C.stages z).compBreakWeight
    rw [sum_add_distrib] at htri
    change _ ≤ (2 * U + 4 * K) * ρ
    linarith only [htri, hn, hb, hkr]

/-- The norm bounds hold with absolute constants on a sufficiently small scale. -/
theorem sum_stageHNorm_bounds :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ},
      chainLawEight C = μ → StageHyp μ a → StageNormBounds C (scaleH μ) (ratioRho μ) K := by
  obtain ⟨a, K, ha, hk, hcost⟩ := stage_costs
  refine ⟨min a 1, 2 * (Real.exp (4 * (2 + K)) + 4 * K) + 4 * K,
    lt_min ha one_pos, by positivity, ?_⟩
  intro C μ hC H
  obtain ⟨hc, _, hl, _⟩ := hcost hC (H.mono (min_le_left _ _))
  have hr := H.rho_pos
  have hr1 := H.rho_le.trans (min_le_right a 1)
  refine of_cost_bounds H.scale_pos (pow_le_one₀ hr.le hr1) hr hr1 hk hc
    (sum_breakProb_le_rho hC H.massA_pos) (fun i => ?_)
  have h1 := (div_le_iff₀ H.scale_pos).mpr (H.weak_hit_le i)
  have h2 := mul_le_of_le_one_right hk.le
    (Real.rpow_le_one hr.le hr1 (show (0 : ℝ) ≤ 7 / 4 by norm_num))
  linarith only [(abs_le.mp (hl i)).2, h1, h2]

end Percolation.BondChain
