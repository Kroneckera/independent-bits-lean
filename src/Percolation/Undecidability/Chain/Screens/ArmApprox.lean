/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ArmBounds
public import Percolation.Undecidability.Chain.Screens.LayerSums
public import Percolation.Undecidability.Chain.Screens.ReverseLaw

/-!
# The one-break approximation in either direction

See `GUIDE.md` §10. After dividing by the weak degree, the first-layer error and the
tail cost the same uniform precision for either direction of the chain.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

private theorem arm_layer_estimate (ctx : ScreenCtx) (D : SerialChain (Fin 6))
    (hσ : 0 < D.sigma) (B : Finset (Fin 4)) (T : Finset (Fin 2))
    (jOpt : Option (Fin 4)) (hjB : ∀ j, jOpt = some j → j ∉ B)
    (hdiff : chainHNorm D (scaleH ctx.μ) (D.trueLayer 1 - D.compLayer 1) ≤
      ctx.C₃ * ratioRho ctx.μ ^ (7 / 4 : ℝ))
    (htail : ∑ k ∈ Ico 2 (D.len + 1), (chainHNorm D (scaleH ctx.μ) (D.trueLayer k) +
      chainHNorm D (scaleH ctx.μ) (D.compLayer k)) ≤ ctx.C₃ * ratioRho ctx.μ ^ 2)
    (hnorm : |D.aStar * D.sigma / massO ctx.μ - 1| ≤ ctx.C₃ * ratioRho ctx.μ ^ (2 / 3 : ℝ))
    (hS_bd : 0 ≤ chainAvg D (fun s => armLComp D (scaleH ctx.μ) s B T jOpt) ∧
      chainAvg D (fun s => armLComp D (scaleH ctx.μ) s B T jOpt) ≤
        2 * ctx.armBound / massA ctx.μ) :
    let d := B.card + if jOpt.isSome then 1 else 0
    |lawProb (chainLawEight D) (screenArmLeftEvent B T jOpt) / (massO ctx.μ * scaleH ctx.μ ^ d) -
      chainAvg D (fun s => armLComp D (scaleH ctx.μ) s B T jOpt)| ≤
      2 * ctx.C₃ * (1 + ctx.armBound) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by
  classical
  intro d
  set E := screenArmLeftEvent B T jOpt
  set E_r : Set (Fin D.len → StageOutcome (Fin 6)) :=
    {r | (StageOutcome.projectChain r).map terminalEquiv ∈ E}
  have hd_mem : ∀ r ∈ E_r, d ≤ recordWeakCount D r := fun r hr =>
    screenArmLeftEvent_weakCount D hjB hr
  have hlaw := lawProb_chainLawEight_eq_sum_trueLayer (C := D) rfl E
  have hrange : Finset.range (D.len + 1) =
      {0} ∪ ({1} ∪ Finset.Ico 2 (D.len + 1)) := by
    have hlen := D.len_pos
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hdisj0 : Disjoint ({0} : Finset ℕ) ({1} ∪ Finset.Ico 2 (D.len + 1)) := by
    simp [Finset.mem_Ico]
  have hdisj1 : Disjoint ({1} : Finset ℕ) (Finset.Ico 2 (D.len + 1)) := by
    simp [Finset.mem_Ico]
  have h0_eq : (∑ r : Fin D.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        D.trueLayer 0 r else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · by_cases hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 0
      · exfalso
        exact hr.1 ((map_terminalEquiv_apply _ (.inl false) (.inl true)).2
          (projectChain_zero_breaks_rel_anchors hcard))
      · simp [SerialChain.trueLayer, hcard]
    · rfl
  have h1_split :
      (∑ r : Fin D.len → StageOutcome (Fin 6),
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then D.trueLayer 1 r else 0) =
      (∑ r : Fin D.len → StageOutcome (Fin 6),
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then D.compLayer 1 r else 0) +
      (∑ r : Fin D.len → StageOutcome (Fin 6),
        if r ∈ E_r then (D.trueLayer 1 - D.compLayer 1) r else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (if r ∈ E_r then _ else 0) =
      (if r ∈ E_r then _ else 0) + (if r ∈ E_r then _ else 0)
    split_ifs <;> simp
  have h1_comp := sum_compLayer1_screenArmLeft_eq D ctx.h_pos hσ B T jOpt hjB
  have h1_err : |∑ r, if r ∈ E_r then (D.trueLayer 1 - D.compLayer 1) r else 0| ≤
      scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ)) :=
    (abs_sum_le_pow_mul_chainHNorm D ctx.h_pos ctx.h_le_one _ E_r d hd_mem).trans
      (mul_le_mul_of_nonneg_left hdiff (pow_nonneg ctx.h_pos.le _))
  have htail_err : |∑ k ∈ Finset.Ico 2 (D.len + 1),
      ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        D.trueLayer k r else 0| ≤
      scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ 2) := by
    calc _ ≤ ∑ k ∈ Finset.Ico 2 (D.len + 1),
            |∑ r, if r ∈ E_r then D.trueLayer k r else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 2 (D.len + 1),
            scaleH ctx.μ ^ d * (chainHNorm D (scaleH ctx.μ) (D.trueLayer k) +
              chainHNorm D (scaleH ctx.μ) (D.compLayer k)) :=
          Finset.sum_le_sum fun k _ =>
            (abs_sum_le_pow_mul_chainHNorm D ctx.h_pos ctx.h_le_one _ E_r d hd_mem).trans
              (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right (chainHNorm_nonneg D ctx.h_pos _))
                (pow_nonneg ctx.h_pos.le _))
      _ = scaleH ctx.μ ^ d * ∑ k ∈ Finset.Ico 2 (D.len + 1),
            (chainHNorm D (scaleH ctx.μ) (D.trueLayer k) +
              chainHNorm D (scaleH ctx.μ) (D.compLayer k)) := (Finset.mul_sum _ _ _).symm
      _ ≤ scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ 2) :=
          mul_le_mul_of_nonneg_left (htail) (pow_nonneg ctx.h_pos.le _)
  rw [hlaw, hrange, Finset.sum_union hdisj0, Finset.sum_union hdisj1, Finset.sum_singleton,
    Finset.sum_singleton, h0_eq, zero_add, h1_split, h1_comp]
  set S_avg := chainAvg D (fun s => armLComp D (scaleH ctx.μ) s B T jOpt)
  set D1 := ∑ r, if r ∈ E_r then (D.trueLayer 1 - D.compLayer 1) r else 0
  set D2 := ∑ k ∈ Finset.Ico 2 (D.len + 1),
    ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then D.trueLayer k r else 0
  have hhd_pos : 0 < scaleH ctx.μ ^ d := pow_pos ctx.h_pos d
  have hsplit : (D.aStar * D.sigma * scaleH ctx.μ ^ d * S_avg + D1 + D2) /
      (massO ctx.μ * scaleH ctx.μ ^ d) - S_avg =
      (D.aStar * D.sigma / massO ctx.μ - 1) * S_avg +
      D1 / (massO ctx.μ * scaleH ctx.μ ^ d) + D2 / (massO ctx.μ * scaleH ctx.μ ^ d) := by
    field_simp [ctx.hW.massO_pos.ne', hhd_pos.ne']; ring
  change |(D.aStar * D.sigma * scaleH ctx.μ ^ d * S_avg + D1 + D2) /
      (massO ctx.μ * scaleH ctx.μ ^ d) - S_avg| ≤ _
  rw [hsplit]
  have hterm1 : |(D.aStar * D.sigma / massO ctx.μ - 1) * S_avg| ≤
      2 * ctx.C₃ * ctx.armBound * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by
    rw [abs_mul, abs_of_nonneg hS_bd.1]
    calc |D.aStar * D.sigma / massO ctx.μ - 1| * S_avg
        ≤ (ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ)) * (2 * ctx.armBound / massA ctx.μ) :=
          mul_le_mul hnorm hS_bd.2 hS_bd.1
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = 2 * ctx.C₃ * ctx.armBound * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by ring
  have hterm2 : |D1 / (massO ctx.μ * scaleH ctx.μ ^ d)| ≤
      ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by
    rw [abs_div, abs_of_pos (mul_pos ctx.hW.massO_pos hhd_pos)]
    calc |D1| / (massO ctx.μ * scaleH ctx.μ ^ d)
        ≤ (scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ))) /
            (massO ctx.μ * scaleH ctx.μ ^ d) :=
          div_le_div_of_nonneg_right h1_err (mul_pos ctx.hW.massO_pos hhd_pos).le
      _ = ctx.C₃ * ((ratioRho ctx.μ) ^ (7 / 4 : ℝ) / ratioRho ctx.μ) / massA ctx.μ := by
          rw [ctx.O_eq]; field_simp [ctx.hW.massA_pos.ne', ctx.ρ_pos.ne', hhd_pos.ne']
      _ = ctx.C₃ * (ratioRho ctx.μ) ^ (3 / 4 : ℝ) / massA ctx.μ := by
          congr 2
          rw [div_eq_iff ctx.ρ_pos.ne', ← Real.rpow_add_one ctx.ρ_pos.ne']
          congr 1; norm_num
      _ ≤ ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ctx.rpow_three_fourths_le_two_thirds ctx.bounds.hC₃.le)
            ctx.hW.massA_pos.le
  have hterm3 : |D2 / (massO ctx.μ * scaleH ctx.μ ^ d)| ≤
      ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by
    rw [abs_div, abs_of_pos (mul_pos ctx.hW.massO_pos hhd_pos)]
    calc |D2| / (massO ctx.μ * scaleH ctx.μ ^ d)
        ≤ (scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ 2)) /
            (massO ctx.μ * scaleH ctx.μ ^ d) :=
          div_le_div_of_nonneg_right htail_err (mul_pos ctx.hW.massO_pos hhd_pos).le
      _ = ctx.C₃ * ratioRho ctx.μ / massA ctx.μ := by
          rw [ctx.O_eq]; field_simp [ctx.hW.massA_pos.ne', ctx.ρ_pos.ne', hhd_pos.ne']
      _ ≤ ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ctx.rho_le_rpow_two_thirds
                ctx.bounds.hC₃.le) ctx.hW.massA_pos.le
  calc |(D.aStar * D.sigma / massO ctx.μ - 1) * S_avg +
          D1 / (massO ctx.μ * scaleH ctx.μ ^ d) + D2 / (massO ctx.μ * scaleH ctx.μ ^ d)|
      ≤ |(D.aStar * D.sigma / massO ctx.μ - 1) * S_avg +
          D1 / (massO ctx.μ * scaleH ctx.μ ^ d)| + |D2 / (massO ctx.μ * scaleH ctx.μ ^ d)| :=
        abs_add_le _ _
    _ ≤ |(D.aStar * D.sigma / massO ctx.μ - 1) * S_avg| +
          |D1 / (massO ctx.μ * scaleH ctx.μ ^ d)| + |D2 / (massO ctx.μ * scaleH ctx.μ ^ d)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * ctx.C₃ * ctx.armBound * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ +
          ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ +
          ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = 2 * ctx.C₃ * (1 + ctx.armBound) *
          (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by ring

/-- Replace an observed left arm by its first comparison layer. -/
theorem screenArmLeft_approx (ctx : ScreenCtx) (B : Finset (Fin 4))
    (T : Finset (Fin 2))
    (jOpt : Option (Fin 4)) (hjB : ∀ j, jOpt = some j → j ∉ B) :
    let d := B.card + if jOpt.isSome then 1 else 0
    |lawProb ctx.μ (screenArmLeftEvent B T jOpt) / (massO ctx.μ * scaleH ctx.μ ^ d) -
      chainAvg ctx.C (fun s => armLComp ctx.C (scaleH ctx.μ) s B T jOpt)| ≤
      2 * ctx.C₃ * (1 + ctx.armBound) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by
  have he := ctx.arm_layer_estimate ctx.C ctx.bounds.hsigma_pos B T jOpt hjB ctx.bounds.hdiff1
    (ctx.bounds.htail 2 (by decide)) ctx.bounds.hnorm1 (ctx.chainAvg_armLComp_bounds B T jOpt hjB)
  rw [ctx.hC] at he
  exact he

/-- Apply the left-arm estimate to the reflected law, keeping the original scales. -/
theorem screenArmRight_approx (ctx : ScreenCtx) (K : Finset (Fin 4))
    (T : Finset (Fin 2))
    (jOpt : Option (Fin 4)) (hjK : ∀ j, jOpt = some j → j ∉ K) :
    let d := K.card + if jOpt.isSome then 1 else 0
    |lawProb ctx.μ (screenArmRightEvent K T jOpt) / (massO ctx.μ * scaleH ctx.μ ^ d) -
      chainAvg ctx.C (fun t => armRComp ctx.C (scaleH ctx.μ) t K T jOpt)| ≤
      2 * ctx.C₃ * (1 + ctx.armBound) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ := by
  have ha : chainAvg ctx.C.reverse (fun s => armLComp ctx.C.reverse (scaleH ctx.μ) s K T jOpt) =
      chainAvg ctx.C (fun t => armRComp ctx.C (scaleH ctx.μ) t K T jOpt) := by
    symm
    unfold chainAvg
    refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin ctx.C.len)) _ _ fun t => ?_
    refine congrArg (· * armRComp ctx.C (scaleH ctx.μ) t K T jOpt) ?_
    change stageWeightPi ctx.C t = stageWeightPi ctx.C.reverse t.rev
    unfold stageWeightPi
    rw [alpha_reverse, sigma_reverse]
  have he := ctx.arm_layer_estimate ctx.C.reverse
      (by rw [sigma_reverse]; exact ctx.bounds.hsigma_pos)
    K T jOpt hjK (by rw [firstError_reverse]; exact ctx.bounds.hdiff1)
    (by simp only [layerNorm_reverse]; exact ctx.bounds.htail 2 (by decide))
    (by rw [aStar_reverse, sigma_reverse]; exact ctx.bounds.hnorm1)
    (by rw [ha]; exact ctx.chainAvg_armRComp_bounds K T jOpt hjK)
  rw [ha, lawProb_arm_reverse, ctx.hC] at he
  exact he

end ScreenCtx

end Percolation.BondChain.Screens
