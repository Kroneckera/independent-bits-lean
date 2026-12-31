/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ArmApprox

/-!
# Error of the forward triangle

See `GUIDE.md` §10. A free middle triple excludes the first two layers. On all higher
layers the weak incidence count pays for every factor in the normalization, including the
repeated exterior probe in the merged case.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

private theorem screenForward_layer_split (ctx : ScreenCtx) {j : Fin 4}
    {B K : Finset (Fin 4)} (hV : ValidExt j B K) :
    ∃ D1 D2 : ℝ,
      lawProb ctx.μ (screenForwardEvent j B K) =
        -(ctx.C.aStar * ctx.C.sigma ^ 2 * scaleH ctx.μ ^ (B.card + K.card + 1) *
          chainOrdAvg ctx.C (screenCompP ctx.C (scaleH ctx.μ) j B K)) + D1 + D2 ∧
      |D1| ≤ scaleH ctx.μ ^ (B.card + K.card + 1) *
        (ctx.C₃ * (ratioRho ctx.μ) ^ (11 / 4 : ℝ)) ∧
      |D2| ≤ scaleH ctx.μ ^ (B.card + K.card + 1) * (ctx.C₃ * (ratioRho ctx.μ) ^ 3) := by
  classical
  set d := B.card + K.card + 1
  set E := screenForwardEvent j B K
  set E_r : Set (Fin ctx.C.len → StageOutcome (Fin 6)) :=
    {r | (StageOutcome.projectChain r).map terminalEquiv ∈ E ∧
      HasDisjBreaks r ∧ ∃ z, (r z).isBroken = true}
  have hd_mem : ∀ r ∈ E_r, d ≤ recordWeakCount ctx.C r := fun r hr =>
    screenForwardEvent_weakCount ctx.C hr.2.1 hr.2.2 hV hr.1
  have hlaw := lawProb_chainLawEight_eq_sum_trueLayer ctx.hC E
  have hle1_eq : ∀ k ≤ 1, (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
      if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r else 0) =
      0 := fun k hk => by
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with hr
    · by_cases hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = k
      · exact absurd hr (screenForwardEvent_le1_notMem (hcard.le.trans hk) j B K)
      · simp [SerialChain.trueLayer, hcard]
    · rfl
  have hrange_split : ∀ f : ℕ → ℝ, (∀ k ≤ 1, f k = 0) →
      (∑ k ∈ Finset.range (ctx.C.len + 1), f k) =
        (if 2 < ctx.C.len + 1 then f 2 else 0) + ∑ k ∈ Finset.Ico 3 (ctx.C.len + 1), f k := by
    intro f hf
    by_cases h2 : 2 < ctx.C.len + 1
    · rw [ite_eq_left h2]
      have hset : Finset.range (ctx.C.len + 1) =
          {0, 1} ∪ ({2} ∪ Finset.Ico 3 (ctx.C.len + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd1 : Disjoint ({0, 1} : Finset ℕ) ({2} ∪ Finset.Ico 3 (ctx.C.len + 1)) := by
        simp [Finset.mem_Ico]
      have hd2 : Disjoint ({2} : Finset ℕ) (Finset.Ico 3 (ctx.C.len + 1)) := by
        simp [Finset.mem_Ico]
      have h01 : (0 : ℕ) ≠ 1 := by decide
      rw [hset, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_pair h01,
        hf 0 (by omega), hf 1 (by omega), zero_add, zero_add, Finset.sum_singleton]
    · rw [ite_eq_right h2]
      have hIco : Finset.Ico 3 (ctx.C.len + 1) = ∅ := by
        ext k; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hIco, Finset.sum_empty, add_zero]
      exact Finset.sum_eq_zero fun k hk => hf k (by rw [Finset.mem_range] at hk; omega)
  have hL2_eq_if_small : ¬(2 < ctx.C.len + 1) →
      (∑ r : Fin ctx.C.len → StageOutcome (Fin 6),
        if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer 2 r else 0) =
      0 := by
    intro hle
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs
    · have hne : (Finset.univ.filter fun z => (r z).isBroken = true).card ≠ 2 := by
        have h1 : (Finset.univ.filter fun z => (r z).isBroken = true).card ≤ ctx.C.len :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        omega
      simp [SerialChain.trueLayer, hne]
    · rfl
  have hlaw2 : lawProb ctx.μ E =
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.trueLayer 2 r else 0) +
      ∑ k ∈ Finset.Ico 3 (ctx.C.len + 1),
        ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r
          else 0 := by
    rw [hlaw, hrange_split _ hle1_eq]
    by_cases h2 : 2 < ctx.C.len + 1
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, hL2_eq_if_small h2]
  have h2_split :
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.trueLayer 2 r else 0) =
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.compLayer 2 r else 0) +
      (∑ r, if r ∈ E_r then (ctx.C.trueLayer 2 - ctx.C.compLayer 2) r else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hE : (StageOutcome.projectChain r).map terminalEquiv ∈ E
    · by_cases hhd : HasDisjBreaks r
      · by_cases hbr : ∃ z, (r z).isBroken = true
        · have hr : r ∈ E_r := ⟨hE, hhd, hbr⟩; simp [hE, hr]
        · push Not at hbr
          have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card ≠ 2 := by
            have hf : (Finset.univ.filter fun z => (r z).isBroken = true) = ∅ := by
              ext z; simp [hbr z]
            rw [hf, Finset.card_empty]; omega
          have hr : r ∉ E_r := fun h => by obtain ⟨z, hz⟩ := h.2.2; exact hbr z hz
          simp [hE, hr, SerialChain.trueLayer, SerialChain.compLayer, hcard]
      · have hr : r ∉ E_r := fun h => hhd h.2.1
        rw [trueLayer_eq_zero_of_not_hasDisjBreaks ctx.C 2 hhd,
          compLayer_eq_zero_of_not_hasDisjBreaks ctx.C 2 hhd]
        simp [hE, hr]
    · have hr : r ∉ E_r := fun h => hE h.1; simp [hE, hr]
  have htail_restrict : ∀ k ∈ Finset.Ico 3 (ctx.C.len + 1),
      (∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then ctx.C.trueLayer k r
        else 0) =
      ∑ r, if r ∈ E_r then ctx.C.trueLayer k r else 0 := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Ico.1 hk).1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hE : (StageOutcome.projectChain r).map terminalEquiv ∈ E
    · by_cases hhd : HasDisjBreaks r
      · by_cases hbr : ∃ z, (r z).isBroken = true
        · have hr : r ∈ E_r := ⟨hE, hhd, hbr⟩; simp [hE, hr]
        · push Not at hbr
          have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card ≠ k := by
            have hf : (Finset.univ.filter fun z => (r z).isBroken = true) = ∅ := by
              ext z; simp [hbr z]
            rw [hf, Finset.card_empty]; omega
          have hr : r ∉ E_r := fun h => by obtain ⟨z, hz⟩ := h.2.2; exact hbr z hz
          simp [hE, hr, SerialChain.trueLayer, hcard]
      · have hr : r ∉ E_r := fun h => hhd h.2.1
        rw [trueLayer_eq_zero_of_not_hasDisjBreaks ctx.C k hhd]; simp [hE, hr]
    · have hr : r ∉ E_r := fun h => hE h.1; simp [hE, hr]
  refine ⟨∑ r, if r ∈ E_r then (ctx.C.trueLayer 2 - ctx.C.compLayer 2) r else 0,
    ∑ k ∈ Finset.Ico 3 (ctx.C.len + 1),
      ∑ r, if (StageOutcome.projectChain r).map terminalEquiv ∈ E then
        ctx.C.trueLayer k r else 0,
    ?_, ?_, ?_⟩
  · rw [hlaw2, h2_split, sum_compLayer2_screenForward_eq ctx.C ctx.h_pos ctx.bounds.hsigma_pos hV]
    rfl
  · convert (abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one
      (ctx.C.trueLayer 2 - ctx.C.compLayer 2) E_r d hd_mem).trans
      (mul_le_mul_of_nonneg_left ctx.bounds.hdiff2 (pow_nonneg ctx.h_pos.le _)) using 2
    exact Finset.sum_congr rfl fun r _ => by by_cases h : r ∈ E_r <;> simp [h]
  · rw [Finset.sum_congr rfl htail_restrict]
    calc _ ≤ ∑ k ∈ Finset.Ico 3 (ctx.C.len + 1),
            |∑ r, if r ∈ E_r then ctx.C.trueLayer k r else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 3 (ctx.C.len + 1),
            scaleH ctx.μ ^ d * (chainHNorm ctx.C (scaleH ctx.μ) (ctx.C.trueLayer k) +
              chainHNorm ctx.C (scaleH ctx.μ) (ctx.C.compLayer k)) :=
          Finset.sum_le_sum fun k _ => by
            convert (abs_sum_le_pow_mul_chainHNorm ctx.C ctx.h_pos ctx.h_le_one
              (ctx.C.trueLayer k) E_r d hd_mem).trans
              (mul_le_mul_of_nonneg_left
                (le_add_of_nonneg_right (chainHNorm_nonneg ctx.C ctx.h_pos (ctx.C.compLayer k)))
                (pow_nonneg ctx.h_pos.le _)) using 2
            exact Finset.sum_congr rfl fun r _ => by by_cases h : r ∈ E_r <;> simp [h]
      _ = scaleH ctx.μ ^ d * ∑ k ∈ Finset.Ico 3 (ctx.C.len + 1),
            (chainHNorm ctx.C (scaleH ctx.μ) (ctx.C.trueLayer k) +
              chainHNorm ctx.C (scaleH ctx.μ) (ctx.C.compLayer k)) := (Finset.mul_sum _ _ _).symm
      _ ≤ scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ 3) :=
          mul_le_mul_of_nonneg_left (ctx.bounds.htail 3 le_rfl) (pow_nonneg ctx.h_pos.le _)

private theorem abs_chainOrdAvg_screenCompP_le (ctx : ScreenCtx) {j : Fin 4}
    {B K : Finset (Fin 4)} (hjB : j ∉ B) (hjK : j ∉ K) :
    |chainOrdAvg ctx.C (screenCompP ctx.C (scaleH ctx.μ) j B K)| ≤
      96 * ctx.armBound ^ 2 / (massA ctx.μ) ^ 2 := by
  refine ctx.toNeutralCtx.abs_chainOrdAvg_le
    (screenCompP ctx.C (scaleH ctx.μ) j B K) _ ?_ ?_
  · exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  · exact fun _ _ _ hs ht => ctx.abs_screenCompP_le hs ht hjB hjK

/-- Approximate the middle-triple row by the negative forward comparison triangle. -/
theorem screenForward_approx (ctx : ScreenCtx) {j : Fin 4}
    {B K : Finset (Fin 4)} (hV : ValidExt j B K) :
    |screenForward ctx.μ j B K +
      chainOrdAvg ctx.C (screenCompP ctx.C (scaleH ctx.μ) j B K)| ≤
      ctx.C₃ * (2 + 96 * ctx.armBound ^ 2) * Real.sqrt (ratioRho ctx.μ) := by
  set d := B.card + K.card + 1
  set S_ord := chainOrdAvg ctx.C (screenCompP ctx.C (scaleH ctx.μ) j B K)
  obtain ⟨D1, D2, hlaw_eq, h2_err, htail_err⟩ := ctx.screenForward_layer_split hV
  have hS_ord_bd := ctx.abs_chainOrdAvg_screenCompP_le hV.1 hV.2.1
  rw [screenForward, hlaw_eq]
  have hhd_pos : 0 < scaleH ctx.μ ^ d := pow_pos ctx.h_pos d
  have hden_pos : 0 < massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d :=
    mul_pos (mul_pos ctx.hW.massO_pos ctx.ρ_pos) hhd_pos
  have hsplit :
      (-(ctx.C.aStar * ctx.C.sigma ^ 2 * scaleH ctx.μ ^ d * S_ord) + D1 + D2) /
          (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d) + S_ord =
      -(ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ratioRho ctx.μ) - 1) * S_ord +
      D1 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d) +
      D2 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d) := by
    field_simp [ctx.hW.massO_pos.ne', ctx.ρ_pos.ne', hhd_pos.ne']; ring
  rw [hsplit]
  have hA_inv_le : 1 / massA ctx.μ ≤ 1 / (massA ctx.μ) ^ 2 := by
    rw [div_le_div_iff₀ ctx.hW.massA_pos (sq_pos_of_pos ctx.hW.massA_pos)]
    nlinarith only [ctx.hW.massA_pos, ctx.massA_le_one]
  have h1_bd : |-(ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ratioRho ctx.μ) - 1) * S_ord| ≤
      ctx.C₃ * (96 * ctx.armBound ^ 2) * Real.sqrt (ratioRho ctx.μ) := by
    rw [abs_mul, abs_neg]
    calc |ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ratioRho ctx.μ) - 1| * |S_ord|
        ≤ (ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ)) *
            (96 * ctx.armBound ^ 2 / (massA ctx.μ) ^ 2) :=
          mul_le_mul ctx.bounds.hnorm2 hS_ord_bd (abs_nonneg _)
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = ctx.C₃ * (96 * ctx.armBound ^ 2) *
            ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2) := by ring
      _ ≤ ctx.C₃ * (96 * ctx.armBound ^ 2) * Real.sqrt (ratioRho ctx.μ) :=
          mul_le_mul_of_nonneg_left ctx.rpow_two_thirds_div_A_sq_le_sqrt_rho
            (mul_nonneg ctx.bounds.hC₃.le (mul_nonneg (by norm_num) (sq_nonneg _)))
  have h2_bd : |D1 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)| ≤
      ctx.C₃ * Real.sqrt (ratioRho ctx.μ) := by
    rw [abs_div, abs_of_pos hden_pos]
    calc |D1| / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)
        ≤ (scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ (11 / 4 : ℝ))) /
            (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d) :=
          div_le_div_of_nonneg_right h2_err hden_pos.le
      _ = ctx.C₃ * ((ratioRho ctx.μ) ^ (11 / 4 : ℝ) / (ratioRho ctx.μ) ^ 2) *
            (1 / massA ctx.μ) := by
          rw [ctx.O_eq]; field_simp [ctx.hW.massA_pos.ne', ctx.ρ_pos.ne', hhd_pos.ne']
      _ = ctx.C₃ * (ratioRho ctx.μ) ^ (3 / 4 : ℝ) * (1 / massA ctx.μ) := by
          congr 2
          rw [div_eq_iff (sq_pos_of_pos ctx.ρ_pos).ne', ← Real.rpow_natCast (ratioRho ctx.μ) 2,
            ← Real.rpow_add ctx.ρ_pos]
          congr 1; norm_num
      _ ≤ ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) * (1 / (massA ctx.μ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ctx.rpow_three_fourths_le_two_thirds
              ctx.bounds.hC₃.le)
            hA_inv_le (div_nonneg zero_le_one ctx.hW.massA_pos.le)
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = ctx.C₃ * ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2) := by ring
      _ ≤ ctx.C₃ * Real.sqrt (ratioRho ctx.μ) :=
          mul_le_mul_of_nonneg_left ctx.rpow_two_thirds_div_A_sq_le_sqrt_rho ctx.bounds.hC₃.le
  have h3_bd : |D2 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)| ≤
      ctx.C₃ * Real.sqrt (ratioRho ctx.μ) := by
    rw [abs_div, abs_of_pos hden_pos]
    calc |D2| / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)
        ≤ (scaleH ctx.μ ^ d * (ctx.C₃ * (ratioRho ctx.μ) ^ 3)) /
            (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d) :=
          div_le_div_of_nonneg_right htail_err hden_pos.le
      _ = ctx.C₃ * ratioRho ctx.μ * (1 / massA ctx.μ) := by
          rw [ctx.O_eq]; field_simp [ctx.hW.massA_pos.ne', ctx.ρ_pos.ne', hhd_pos.ne']
      _ ≤ ctx.C₃ * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) * (1 / (massA ctx.μ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ctx.rho_le_rpow_two_thirds ctx.bounds.hC₃.le)
            hA_inv_le (div_nonneg zero_le_one ctx.hW.massA_pos.le)
            (mul_nonneg ctx.bounds.hC₃.le (Real.rpow_nonneg ctx.ρ_pos.le _))
      _ = ctx.C₃ * ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2) := by ring
      _ ≤ ctx.C₃ * Real.sqrt (ratioRho ctx.μ) :=
          mul_le_mul_of_nonneg_left ctx.rpow_two_thirds_div_A_sq_le_sqrt_rho ctx.bounds.hC₃.le
  calc _ ≤ |-(ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ratioRho ctx.μ) - 1) * S_ord +
          D1 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)| +
          |D2 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)| := abs_add_le _ _
    _ ≤ |-(ctx.C.aStar * ctx.C.sigma ^ 2 / (massO ctx.μ * ratioRho ctx.μ) - 1) * S_ord| +
          |D1 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)| +
          |D2 / (massO ctx.μ * ratioRho ctx.μ * scaleH ctx.μ ^ d)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ctx.C₃ * (96 * ctx.armBound ^ 2) * Real.sqrt (ratioRho ctx.μ) +
          ctx.C₃ * Real.sqrt (ratioRho ctx.μ) + ctx.C₃ * Real.sqrt (ratioRho ctx.μ) :=
        add_le_add (add_le_add h1_bd h2_bd) h3_bd
    _ = ctx.C₃ * (2 + 96 * ctx.armBound ^ 2) * Real.sqrt (ratioRho ctx.μ) := by ring

end ScreenCtx

end Percolation.BondChain.Screens
