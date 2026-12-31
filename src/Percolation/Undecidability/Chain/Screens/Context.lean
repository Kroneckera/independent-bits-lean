/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Permission

/-!
# Uniform scales for screen estimates

See `GUIDE.md` §10. The scale separation bounds the losses from dividing by the anchor
mass. The stage, layer and profile estimates each enter as one proposition.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- Neutral estimates used to pay for the nonempty screen permissions. -/
structure ProfileBounds (C : SerialChain (Fin 6)) (μ : Setoid (Fin 8) → ℝ) (y Cw : ℝ) : Prop where
  /-- Weak activities are calibrated to one. -/
  hlam_one : ∀ i : Fin 4, |chainLambda C (scaleH μ) i - 1| ≤ Cw * y
  /-- Nonnegative deficits and unit interval profiles. -/
  hdef_rng : ∀ i : Fin 4, ∀ s : Fin C.len, 0 < stageWeightPi C s →
    0 ≤ deficitE C (scaleH μ) i s ∧ normProfile C (scaleH μ) i s ∈ Set.Icc (0 : ℝ) 1
  /-- The cumulative profiles are increasing on the support. -/
  hprof_mono : ∀ i : Fin 4, ∀ s t : Fin C.len,
    0 < stageWeightPi C s → 0 < stageWeightPi C t → s ≤ t →
    normProfile C (scaleH μ) i s ≤ normProfile C (scaleH μ) i t
  /-- Mean break deficits. -/
  hdef_avg : ∀ i : Fin 4, chainAvg C (deficitE C (scaleH μ) i) ≤ Cw * Real.sqrt (ratioRho μ)
  /-- Mean absolute oriented covariances. -/
  hcov_avg : ∀ i j : Fin 4, i ≠ j → ∀ u v : Bool,
    chainAvg C (fun s => |localOrientCov C (scaleH μ) s i j u v|) ≤ Cw * Real.sqrt y
  /-- Neutral loss controls a mean increment. -/
  hord1_loss : ∀ i : Fin 4,
    chainOrdAvg C (fun s t => normProfile C (scaleH μ) i t - normProfile C (scaleH μ) i s) ≤
      weakLoss μ i + Cw * y

/-- The neutral estimates supplemented by the two screen calibrations and profile bounds. -/
structure ScreenCtx extends NeutralCtx where
  /-- Error constant for neutral profiles. -/
  Cw : ℝ
  /-- The profile constant is positive. -/
  hC_w : 0 < Cw
  /-- The all-miss reference product is comparable to the anchor mass. -/
  hy_c3 : C₃ * y ≤ 1 / 2
  /-- Cost of replacing the observed miss probabilities by the stage products. -/
  hq_diff : ∀ i : Fin 6, |probeMissProb μ i - C.qHat i| ≤
    C₁ * scaleH μ ^ weakWeight i * ratioRho μ ^ (7 / 4 : ℝ)
  /-- Error of the all-miss reference product. -/
  haStar_diff : |C.aStar - massA μ| ≤ C₃ * ratioRho μ
  /-- Profile estimates and the neutral loss inequality. -/
  profiles : ProfileBounds C μ y Cw

namespace ScreenCtx

/-- The reference ratio is at most the calibration error. -/
theorem rho_le_y (ctx : ScreenCtx) : ratioRho ctx.μ ≤ ctx.y := by
  have h1 : ctx.y ^ 2 ≤ ctx.y := by nlinarith only [ctx.hW.y_pos, ctx.hW.y_lt_one.le]
  exact ctx.ρ_le_y2.trans h1

/-- The quartic scale is bounded by the reference ratio. -/
theorem h_le_rho (ctx : ScreenCtx) : scaleH ctx.μ ≤ ratioRho ctx.μ := by
  rw [scaleH]
  calc (ratioRho ctx.μ) ^ 4 ≤ (ratioRho ctx.μ) ^ 1 :=
        pow_le_pow_of_le_one ctx.ρ_pos.le ctx.ρ_le_one (by omega)
    _ = ratioRho ctx.μ := pow_one _

/-- The discrete mass is the anchor mass times the reference ratio. -/
theorem O_eq (ctx : ScreenCtx) : massO ctx.μ = massA ctx.μ * ratioRho ctx.μ := by
  rw [ratioRho]; field_simp [ctx.hW.massA_pos.ne']

private theorem aStar_ge_half_A (ctx : ScreenCtx) : massA ctx.μ / 2 ≤ ctx.C.aStar := by
  have hA100 : (massA ctx.μ) ^ 100 ≤ massA ctx.μ := by
    calc (massA ctx.μ) ^ 100 ≤ (massA ctx.μ) ^ 1 :=
          pow_le_pow_of_le_one ctx.hW.massA_pos.le ctx.massA_le_one (by omega)
      _ = massA ctx.μ := pow_one _
  have hρA : ratioRho ctx.μ ≤ ctx.y * massA ctx.μ := by
    have hy2 : ctx.y ^ 2 ≤ ctx.y := by nlinarith only [ctx.hW.y_pos, ctx.hW.y_lt_one.le]
    calc ratioRho ctx.μ ≤ ctx.y ^ 2 * (massA ctx.μ) ^ 100 := ctx.hW.rho_le_pow
      _ ≤ ctx.y * massA ctx.μ := mul_le_mul hy2 hA100 (pow_nonneg
          ctx.hW.massA_pos.le _) ctx.hW.y_pos.le
  have hC3ρ : ctx.C₃ * ratioRho ctx.μ ≤ massA ctx.μ / 2 := by
    calc ctx.C₃ * ratioRho ctx.μ ≤ ctx.C₃ * (ctx.y * massA ctx.μ) :=
          mul_le_mul_of_nonneg_left hρA ctx.bounds.hC₃.le
      _ = (ctx.C₃ * ctx.y) * massA ctx.μ := by ring
      _ ≤ (1 / 2) * massA ctx.μ := mul_le_mul_of_nonneg_right ctx.hy_c3 ctx.hW.massA_pos.le
      _ = massA ctx.μ / 2 := by ring
  linarith only [hC3ρ, (abs_le.1 ctx.haStar_diff).1]

/-- Control the inverse all-miss weight by the observed anchor mass. -/
theorem inv_aStar_le (ctx : ScreenCtx) : (ctx.C.aStar)⁻¹ ≤ 2 / massA ctx.μ := by
  have hhalf : 0 < massA ctx.μ / 2 := half_pos ctx.hW.massA_pos
  have h1 := inv_anti₀ hhalf ctx.aStar_ge_half_A
  simpa [inv_div] using h1

/-- The calibration absorbs two inverse anchor masses at the square-root scale. -/
theorem sqrt_rho_div_A_sq_le_y (ctx : ScreenCtx) :
    Real.sqrt (ratioRho ctx.μ) / (massA ctx.μ) ^ 2 ≤ ctx.y := by
  have hA4 : (massA ctx.μ) ^ 100 ≤ (massA ctx.μ) ^ 4 :=
    pow_le_pow_of_le_one ctx.hW.massA_pos.le ctx.massA_le_one (by omega)
  have hsq : ratioRho ctx.μ ≤ (ctx.y * (massA ctx.μ) ^ 2) ^ 2 := by
    calc ratioRho ctx.μ ≤ ctx.y ^ 2 * (massA ctx.μ) ^ 100 := ctx.hW.rho_le_pow
      _ ≤ ctx.y ^ 2 * (massA ctx.μ) ^ 4 := mul_le_mul_of_nonneg_left hA4 (sq_nonneg _)
      _ = (ctx.y * (massA ctx.μ) ^ 2) ^ 2 := by ring
  have hrt : Real.sqrt (ratioRho ctx.μ) ≤ ctx.y * (massA ctx.μ) ^ 2 := by
    calc Real.sqrt (ratioRho ctx.μ)
        ≤ Real.sqrt ((ctx.y * (massA ctx.μ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ctx.y * (massA ctx.μ) ^ 2 :=
          Real.sqrt_sq (mul_nonneg ctx.hW.y_pos.le (sq_nonneg _))
  exact (div_le_iff₀ (sq_pos_of_pos ctx.hW.massA_pos)).2 hrt

/-- Two inverse anchor masses still leave a square-root gain. -/
theorem rpow_two_thirds_div_A_sq_le_sqrt_rho (ctx : ScreenCtx) :
    (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2 ≤ Real.sqrt (ratioRho ctx.μ) := by
  have hA12 : (massA ctx.μ) ^ 100 ≤ (massA ctx.μ) ^ 12 :=
    pow_le_pow_of_le_one ctx.hW.massA_pos.le ctx.massA_le_one (by omega)
  have hρ12 : ratioRho ctx.μ ≤ (massA ctx.μ) ^ 12 := by
    have hy1 : ctx.y ^ 2 ≤ 1 := by nlinarith only [ctx.hW.y_pos, ctx.hW.y_lt_one.le]
    calc ratioRho ctx.μ ≤ ctx.y ^ 2 * (massA ctx.μ) ^ 100 := ctx.hW.rho_le_pow
      _ ≤ 1 * (massA ctx.μ) ^ 12 := mul_le_mul hy1 hA12 (pow_nonneg
          ctx.hW.massA_pos.le _) zero_le_one
      _ = (massA ctx.μ) ^ 12 := one_mul _
  have h16 : (ratioRho ctx.μ) ^ (1 / 6 : ℝ) ≤ (massA ctx.μ) ^ 2 := by
    have h1 := Real.rpow_le_rpow ctx.ρ_pos.le hρ12 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (massA ctx.μ) 12, ← Real.rpow_mul ctx.hW.massA_pos.le] at h1
    have hexp : ((12 : ℕ) : ℝ) * (1 / 6 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast] at h1
    exact h1
  have hsplit : (ratioRho ctx.μ) ^ (2 / 3 : ℝ) =
      (ratioRho ctx.μ) ^ (1 / 6 : ℝ) * Real.sqrt (ratioRho ctx.μ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ctx.ρ_pos]
    congr 1; norm_num
  rw [hsplit, mul_div_right_comm]
  calc (ratioRho ctx.μ) ^ (1 / 6 : ℝ) / (massA ctx.μ) ^ 2 * Real.sqrt (ratioRho ctx.μ)
      ≤ 1 * Real.sqrt (ratioRho ctx.μ) :=
        mul_le_mul_of_nonneg_right ((div_le_one (sq_pos_of_pos ctx.hW.massA_pos)).2 h16)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (ratioRho ctx.μ) := one_mul _

/-- Relax the three-quarter error to the common two-thirds exponent. -/
theorem rpow_three_fourths_le_two_thirds (ctx : ScreenCtx) :
    (ratioRho ctx.μ) ^ (3 / 4 : ℝ) ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)

/-- The reference ratio is bounded by its two-thirds power. -/
theorem rho_le_rpow_two_thirds (ctx : ScreenCtx) :
    ratioRho ctx.μ ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) := by
  calc ratioRho ctx.μ = (ratioRho ctx.μ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (ratioRho ctx.μ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)

/-- The one-break error scale is at most the reference ratio. -/
theorem rpow_seven_fourths_le_rho (ctx : ScreenCtx) :
    (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ ratioRho ctx.μ := by
  calc (ratioRho ctx.μ) ^ (7 / 4 : ℝ) ≤ (ratioRho ctx.μ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ctx.ρ_pos ctx.ρ_le_one (by norm_num)
    _ = ratioRho ctx.μ := Real.rpow_one _

/-- A normalized one-break error retains at least a square-root gain. -/
theorem rpow_seven_fourths_div_A_sq_le_sqrt_rho (ctx : ScreenCtx) :
    (ratioRho ctx.μ) ^ (7 / 4 : ℝ) / (massA ctx.μ) ^ 2 ≤ Real.sqrt (ratioRho ctx.μ) :=
  (div_le_div_of_nonneg_right (ctx.rpow_seven_fourths_le_rho.trans ctx.rho_le_rpow_two_thirds)
    (sq_nonneg _)).trans ctx.rpow_two_thirds_div_A_sq_le_sqrt_rho

/-- Each single-stage activity lies between zero and two. -/
theorem stageRateM_bounds (ctx : ScreenCtx) (z : Fin ctx.C.len) (i : Fin 4) :
    0 ≤ stageRateM ctx.C (scaleH ctx.μ) z i ∧ stageRateM ctx.C (scaleH ctx.μ) z i ≤ 2 := by
  have hnn : 0 ≤ stageRateM ctx.C (scaleH ctx.μ) z i :=
    div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le
  have hle : stageRateM ctx.C (scaleH ctx.μ) z i ≤ chainLambda ctx.C (scaleH ctx.μ) i := by
    rw [chainLambda]
    exact Finset.single_le_sum (f := fun w => stageRateM ctx.C (scaleH ctx.μ) w i)
      (fun w _ => div_nonneg (bernProb_nonneg (ctx.C.stages w).isBias _) ctx.h_pos.le)
      (Finset.mem_univ z)
  exact ⟨hnn, hle.trans ((ctx.lambda_bounds i).2.trans (by norm_num))⟩

/-- The normalized comparison hit probability lies between zero and three. -/
theorem one_sub_qHat_div_h_bounds (ctx : ScreenCtx) (j : Fin 4) :
    0 ≤ (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ ∧
    (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ ≤ 3 := by
  have hnn : 0 ≤ (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ :=
    div_nonneg (sub_nonneg.2 (qHat_le_one ctx.C _)) ctx.h_pos.le
  have hq := ctx.hq_diff (weakProbe j)
  simp only [weakWeight_weakProbe, pow_one, probeMissProb] at hq
  have hp : probeHitProb ctx.μ (weakProbe j) / scaleH ctx.μ ≤ 2 := by
    linarith only [(abs_le.1 (ctx.hW.weak_activity j)).2, ctx.hW.y_lt_one.le]
  have hdiff : |(1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ -
      probeHitProb ctx.μ (weakProbe j) / scaleH ctx.μ| ≤
      ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by
    have heq : (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ -
        probeHitProb ctx.μ (weakProbe j) / scaleH ctx.μ =
        ((1 - probeHitProb ctx.μ (weakProbe j)) - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ := by
      ring
    rw [heq, abs_div, abs_of_pos ctx.h_pos, div_le_iff₀ ctx.h_pos]
    calc |(1 - probeHitProb ctx.μ (weakProbe j)) - ctx.C.qHat (weakProbe j)|
        ≤ ctx.C₁ * scaleH ctx.μ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := hq
      _ = ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) * scaleH ctx.μ := by ring
  refine ⟨hnn, ?_⟩
  linarith only [hp, (abs_le.1 hdiff).2, ctx.bounds.hC1_rho]

/-- Replacing a weak miss probability costs a one-break error after normalization. -/
theorem qHat_weak_div_diff_le (ctx : ScreenCtx) (j : Fin 4) :
    |(1 - probeMissProb ctx.μ (weakProbe j)) / scaleH ctx.μ -
      (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ| ≤
      ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by
  have hq := ctx.hq_diff (weakProbe j)
  simp only [weakWeight_weakProbe, pow_one] at hq
  have heq : (1 - probeMissProb ctx.μ (weakProbe j)) / scaleH ctx.μ -
      (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ =
      -(probeMissProb ctx.μ (weakProbe j) - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ := by ring
  rw [heq, neg_div, abs_neg, abs_div, abs_of_pos ctx.h_pos, div_le_iff₀ ctx.h_pos]
  calc |probeMissProb ctx.μ (weakProbe j) - ctx.C.qHat (weakProbe j)|
      ≤ ctx.C₁ * scaleH ctx.μ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := hq
    _ = ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) * scaleH ctx.μ := by ring

/-- The screen miss product changes by at most three times the single-screen error. -/
theorem prod_missProb_screen_diff_le (ctx : ScreenCtx) (T : Finset (Fin 2)) :
    |(∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) -
      ctx.C.qHatSet (T.image screenProbe)| ≤
      3 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by
  have hq_sc : ∀ sc : Fin 2,
      |probeMissProb ctx.μ (screenProbe sc) - ctx.C.qHat (screenProbe sc)| ≤
      ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := fun sc => by
    have h1 := ctx.hq_diff (screenProbe sc)
    simpa [weakWeight_screenProbe] using h1
  have hQ_abs : ∀ sc : Fin 2, |probeMissProb ctx.μ (screenProbe sc)| ≤ 2 := fun sc => by
    have h1 := abs_le.1 (hq_sc sc)
    have h2 : 0 ≤ ctx.C.qHat (screenProbe sc) := (ctx.C.qHat_pos _).le
    have h3 : ctx.C.qHat (screenProbe sc) ≤ 1 := qHat_le_one ctx.C _
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2, h3, ctx.bounds.hC1_rho]
  have hqHat_eq : ctx.C.qHatSet (T.image screenProbe) =
      ∏ sc ∈ T, ctx.C.qHat (screenProbe sc) := by
    rw [SerialChain.qHatSet, Finset.prod_image (fun a _ b _ h => screenProbe_injective h)]
  rw [hqHat_eq]
  have hT_cases : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
    · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
  have hrnn : 0 ≤ ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) :=
    mul_nonneg ctx.bounds.hC₁.le (Real.rpow_nonneg ctx.ρ_pos.le _)
  rcases hT_cases with rfl | rfl | rfl | rfl
  · simp; linarith only [hrnn]
  · simp only [Finset.prod_singleton]; linarith only [hrnn, hq_sc 0]
  · simp only [Finset.prod_singleton]; linarith only [hrnn, hq_sc 1]
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Finset.prod_pair h01]
    set a := probeMissProb ctx.μ (screenProbe 0)
    set b := probeMissProb ctx.μ (screenProbe 1)
    set a' := ctx.C.qHat (screenProbe 0)
    set b' := ctx.C.qHat (screenProbe 1)
    have hsplit : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
    rw [hsplit]
    calc |(a - a') * b + a' * (b - b')|
        ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
      _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
      _ ≤ (ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ)) * 2 +
            1 * (ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ)) := by
          refine add_le_add (mul_le_mul (hq_sc 0) (hQ_abs 1) (abs_nonneg _) hrnn)
            (mul_le_mul (by rw [abs_of_pos (ctx.C.qHat_pos _)]; exact qHat_le_one ctx.C _)
              (hq_sc 1) (abs_nonneg _) zero_le_one)
      _ = 3 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by ring

end ScreenCtx

end Percolation.BondChain.Screens
