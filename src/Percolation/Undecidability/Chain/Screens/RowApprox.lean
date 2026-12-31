/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ForwardApprox

/-!
# Replacing the observed row by a comparison sum

See `GUIDE.md` §10. Separate perturbation estimates for the four arm coefficients and the
miss probabilities control the bilinear error. The two-break term removes the forward
triangle exactly in the comparison sum.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

namespace ScreenCtx

private theorem screenBilin_sum_bilin {ι : Type*} (S : Finset ι) (h q : ℝ)
    (a a' b b' : ι → ℝ) :
    screenBilin h q (∑ s ∈ S, a s) (∑ s ∈ S, a' s) (∑ t ∈ S, b t) (∑ t ∈ S, b' t) =
      ∑ s ∈ S, ∑ t ∈ S, screenBilin h q (a s) (a' s) (b t) (b' t) := by
  have hmul : ∀ f g : ι → ℝ, (∑ s ∈ S, f s) * (∑ t ∈ S, g t) =
      ∑ s ∈ S, ∑ t ∈ S, f s * g t := fun f g => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
  unfold screenBilin
  have h1 : (1 - q) / h * (∑ s ∈ S, a s) * (∑ t ∈ S, b t) =
      ∑ s ∈ S, ∑ t ∈ S, (1 - q) / h * a s * b t := by
    rw [mul_assoc, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h2 : q * ((∑ s ∈ S, a' s) * (∑ t ∈ S, b t) +
      (∑ s ∈ S, a s) * (∑ t ∈ S, b' t) +
      h * (∑ s ∈ S, a' s) * (∑ t ∈ S, b' t)) =
      ∑ s ∈ S, ∑ t ∈ S, q * (a' s * b t + a s * b' t + h * a' s * b' t) := by
    rw [mul_assoc h, hmul a' b, hmul a b', hmul a' b', Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h1, h2]
  simp_rw [← Finset.sum_sub_distrib]

private theorem screenBilin_perturb_bound
    {h Q q QT qT U U' V V' u u' v v' M δ ε : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqh0 : 0 ≤ (1 - q) / h) (hqh3 : (1 - q) / h ≤ 3)
    (hQ_diff : |Q - q| ≤ ε) (hQh_diff : |(1 - Q) / h - (1 - q) / h| ≤ ε)
    (hQT_diff : |QT - qT| ≤ 3 * ε) (hQT4 : |QT| ≤ 4) (hQ2 : |Q| ≤ 2)
    (hlamQ4 : |(1 - Q) / h| ≤ 4)
    (hM0 : 0 ≤ M) (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hu0 : 0 ≤ u) (huM : u ≤ M) (hu'0 : 0 ≤ u') (hu'M : u' ≤ M)
    (hv0 : 0 ≤ v) (hvM : v ≤ M) (hv'0 : 0 ≤ v') (hv'M : v' ≤ M)
    (hU : |U - u| ≤ δ) (hU' : |U' - u'| ≤ δ) (hV : |V - v| ≤ δ) (hV' : |V' - v'| ≤ δ) :
    |QT * screenBilin h Q U U' V V' - qT * screenBilin h q u u' v v'| ≤
      34 * ε * M ^ 2 + 80 * (M * δ) + 40 * δ ^ 2 := by
  have hprod_err : ∀ a b a₀ b₀ : ℝ, |a - a₀| ≤ δ → |b - b₀| ≤ δ →
      0 ≤ a₀ → a₀ ≤ M → 0 ≤ b₀ → b₀ ≤ M →
      |a * b - a₀ * b₀| ≤ 2 * M * δ + δ ^ 2 := by
    intro a b a₀ b₀ ha hb ha0 haM hb0 hbM
    have hsp : a * b - a₀ * b₀ =
        (a - a₀) * b₀ + a₀ * (b - b₀) + (a - a₀) * (b - b₀) := by ring
    rw [hsp]
    calc _ ≤ |(a - a₀) * b₀ + a₀ * (b - b₀)| + |(a - a₀) * (b - b₀)| := abs_add_le _ _
      _ ≤ |(a - a₀) * b₀| + |a₀ * (b - b₀)| + |(a - a₀) * (b - b₀)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |a - a₀| * |b₀| + |a₀| * |b - b₀| + |a - a₀| * |b - b₀| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ δ * M + M * δ + δ * δ := by
          rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
          exact add_le_add (add_le_add (mul_le_mul ha hbM hb0 hδ0)
            (mul_le_mul haM hb (abs_nonneg _) hM0)) (mul_le_mul ha hb (abs_nonneg _) hδ0)
      _ = 2 * M * δ + δ ^ 2 := by ring
  have hUV := hprod_err U V u v hU hV hu0 huM hv0 hvM
  have hU'V := hprod_err U' V u' v hU' hV hu'0 hu'M hv0 hvM
  have hUV' := hprod_err U V' u v' hU hV' hu0 huM hv'0 hv'M
  have hU'V' := hprod_err U' V' u' v' hU' hV' hu'0 hu'M hv'0 hv'M
  have hsum3_le : u' * v + u * v' + h * u' * v' ≤ 3 * M ^ 2 := by
    have ha : u' * v ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hu'M hvM hv0 hM0
    have hb : u * v' ≤ M ^ 2 := by rw [sq]; exact mul_le_mul huM hv'M hv'0 hM0
    have hc : h * u' * v' ≤ M ^ 2 := by
      rw [mul_assoc, sq]
      calc h * (u' * v') ≤ 1 * (M * M) :=
            mul_le_mul hh1 (mul_le_mul hu'M hv'M hv'0 hM0) (mul_nonneg hu'0 hv'0) zero_le_one
        _ = M * M := one_mul _
    linarith only [ha, hb, hc]
  have hsum3_nn : 0 ≤ u' * v + u * v' + h * u' * v' :=
    add_nonneg (add_nonneg (mul_nonneg hu'0 hv0) (mul_nonneg hu0 hv'0))
      (mul_nonneg (mul_nonneg hh0.le hu'0) hv'0)
  have hbil_u : |screenBilin h q u u' v v'| ≤ 6 * M ^ 2 := by
    unfold screenBilin
    have h1 : 0 ≤ (1 - q) / h * u * v := mul_nonneg (mul_nonneg hqh0 hu0) hv0
    have h2 : (1 - q) / h * u * v ≤ 3 * M ^ 2 := by
      rw [mul_assoc, sq]
      exact mul_le_mul hqh3 (mul_le_mul huM hvM hv0 hM0) (mul_nonneg hu0 hv0) (by norm_num)
    have h3 : 0 ≤ q * (u' * v + u * v' + h * u' * v') := mul_nonneg hq0 hsum3_nn
    have h4 : q * (u' * v + u * v' + h * u' * v') ≤ 3 * M ^ 2 :=
      (mul_le_mul hq1 hsum3_le hsum3_nn zero_le_one).trans_eq (one_mul _)
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
  set E0 := 2 * M * δ + δ ^ 2
  have hbil_err : |screenBilin h Q U U' V V' - screenBilin h q u u' v v'| ≤
      4 * ε * M ^ 2 + 10 * E0 := by
    have hsp : screenBilin h Q U U' V V' - screenBilin h q u u' v v' =
        ((1 - Q) / h - (1 - q) / h) * (u * v) + ((1 - Q) / h) * (U * V - u * v) -
        (Q - q) * (u' * v + u * v' + h * u' * v') -
        Q * ((U' * V - u' * v) + (U * V' - u * v') + h * (U' * V' - u' * v')) := by
      unfold screenBilin; ring
    rw [hsp]
    have ht1 : |((1 - Q) / h - (1 - q) / h) * (u * v)| ≤ ε * M ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hu0 hv0), sq]
      exact mul_le_mul hQh_diff (mul_le_mul huM hvM hv0 hM0) (mul_nonneg hu0 hv0) hε0
    have ht2 : |((1 - Q) / h) * (U * V - u * v)| ≤ 4 * E0 := by
      rw [abs_mul]; exact mul_le_mul hlamQ4 hUV (abs_nonneg _) (by norm_num)
    have ht3 : |(Q - q) * (u' * v + u * v' + h * u' * v')| ≤ 3 * ε * M ^ 2 := by
      rw [abs_mul, abs_of_nonneg hsum3_nn]
      exact (mul_le_mul hQ_diff hsum3_le hsum3_nn hε0).trans_eq (by ring)
    have ht4 : |Q * ((U' * V - u' * v) + (U * V' - u * v') + h * (U' * V' - u' * v'))| ≤
        6 * E0 := by
      rw [abs_mul]
      have hin : |(U' * V - u' * v) + (U * V' - u * v') + h * (U' * V' - u' * v')| ≤ 3 * E0 := by
        calc _ ≤ |(U' * V - u' * v) + (U * V' - u * v')| + |h * (U' * V' - u' * v')| :=
              abs_add_le _ _
          _ ≤ |U' * V - u' * v| + |U * V' - u * v'| + |h| * |U' * V' - u' * v'| := by
              rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
          _ ≤ E0 + E0 + 1 * E0 :=
              add_le_add (add_le_add hU'V hUV')
                (mul_le_mul (by rw [abs_of_pos hh0]; exact hh1) hU'V' (abs_nonneg _) zero_le_one)
          _ = 3 * E0 := by ring
      exact (mul_le_mul hQ2 hin (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have htri : ∀ x₁ x₂ x₃ x₄ : ℝ,
        |x₁ + x₂ - x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := by
      intro x₁ x₂ x₃ x₄
      calc _ ≤ |x₁ + x₂ - x₃| + |x₄| := abs_sub _ _
        _ ≤ |x₁ + x₂| + |x₃| + |x₄| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    calc _ ≤ _ := htri _ _ _ _
      _ ≤ ε * M ^ 2 + 4 * E0 + 3 * ε * M ^ 2 + 6 * E0 :=
          add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      _ = 4 * ε * M ^ 2 + 10 * E0 := by ring
  have hcomb : QT * screenBilin h Q U U' V V' - qT * screenBilin h q u u' v v' =
      (QT - qT) * screenBilin h q u u' v v' +
      QT * (screenBilin h Q U U' V V' - screenBilin h q u u' v v') := by ring
  rw [hcomb]
  have hp1 : |(QT - qT) * screenBilin h q u u' v v'| ≤ 18 * ε * M ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hQT_diff hbil_u (abs_nonneg _) (mul_nonneg (by norm_num) hε0)).trans_eq
      (by ring)
  have hp2 : |QT * (screenBilin h Q U U' V V' - screenBilin h q u u' v v')| ≤
      16 * ε * M ^ 2 + 40 * E0 := by
    rw [abs_mul]
    exact (mul_le_mul hQT4 hbil_err (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  calc _ ≤ |(QT - qT) * screenBilin h q u u' v v'| +
          |QT * (screenBilin h Q U U' V V' - screenBilin h q u u' v v')| := abs_add_le _ _
    _ ≤ 18 * ε * M ^ 2 + (16 * ε * M ^ 2 + 40 * E0) := add_le_add hp1 hp2
    _ = 34 * ε * M ^ 2 + 80 * (M * δ) + 40 * δ ^ 2 := by dsimp only [E0]; ring

private theorem screenRow_term_approx_scale (ctx : ScreenCtx) :
    let M := 2 * ctx.armBound / massA ctx.μ
    let δ := 2 * ctx.C₃ * (1 + ctx.armBound) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ
    let ε := ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ)
    34 * ε * M ^ 2 + 80 * (M * δ) + 40 * δ ^ 2 ≤
      (136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
        160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ) := by
  intro M δ ε
  have hr23_le1 : (ratioRho ctx.μ) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one ctx.ρ_pos.le ctx.ρ_le_one (by norm_num)
  have hM2_r74 : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) * M ^ 2 ≤
      4 * ctx.armBound ^ 2 * Real.sqrt (ratioRho ctx.μ) := by
    have heq : (ratioRho ctx.μ) ^ (7 / 4 : ℝ) * M ^ 2 =
        4 * ctx.armBound ^ 2 * ((ratioRho ctx.μ) ^ (7 / 4 : ℝ) / (massA ctx.μ) ^ 2) := by
      dsimp only [M]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left ctx.rpow_seven_fourths_div_A_sq_le_sqrt_rho
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hMδ : M * δ ≤ 4 * ctx.C₃ * (1 + ctx.armBound) ^ 2 * Real.sqrt (ratioRho ctx.μ) := by
    have heq : M * δ = 4 * ctx.C₃ * (ctx.armBound * (1 + ctx.armBound)) *
        ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2) := by dsimp only [M, δ]; ring
    rw [heq]
    have hab : ctx.armBound * (1 + ctx.armBound) ≤ (1 + ctx.armBound) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (add_nonneg zero_le_one ctx.armBound_pos.le)
    calc _ ≤ 4 * ctx.C₃ * (1 + ctx.armBound) ^ 2 *
            ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab
              (by linarith only [ctx.bounds.hC₃]))
            (div_nonneg (Real.rpow_nonneg ctx.ρ_pos.le _) (sq_nonneg _))
      _ ≤ 4 * ctx.C₃ * (1 + ctx.armBound) ^ 2 * Real.sqrt (ratioRho ctx.μ) :=
          mul_le_mul_of_nonneg_left ctx.rpow_two_thirds_div_A_sq_le_sqrt_rho
            (mul_nonneg (mul_nonneg (by norm_num) ctx.bounds.hC₃.le) (sq_nonneg _))
  have hδ2 :
      δ ^ 2 ≤ 4 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2 * Real.sqrt (ratioRho ctx.μ) := by
    have heq : δ ^ 2 = 4 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2 *
        ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) *
          ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2)) := by
      dsimp only [δ]; ring
    rw [heq]
    have hprod : (ratioRho ctx.μ) ^ (2 / 3 : ℝ) *
        ((ratioRho ctx.μ) ^ (2 / 3 : ℝ) / (massA ctx.μ) ^ 2) ≤ Real.sqrt (ratioRho ctx.μ) :=
      (mul_le_mul hr23_le1 ctx.rpow_two_thirds_div_A_sq_le_sqrt_rho
        (div_nonneg (Real.rpow_nonneg ctx.ρ_pos.le _) (sq_nonneg _)) zero_le_one).trans_eq
        (one_mul _)
    exact mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  calc 34 * ε * M ^ 2 + 80 * (M * δ) + 40 * δ ^ 2
      = 34 * ctx.C₁ * ((ratioRho ctx.μ) ^ (7 / 4 : ℝ) * M ^ 2) +
          80 * (M * δ) + 40 * δ ^ 2 := by dsimp only [ε]; ring
    _ ≤ 34 * ctx.C₁ * (4 * ctx.armBound ^ 2 * Real.sqrt (ratioRho ctx.μ)) +
          80 * (4 * ctx.C₃ * (1 + ctx.armBound) ^ 2 * Real.sqrt (ratioRho ctx.μ)) +
          40 * (4 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2 * Real.sqrt (ratioRho ctx.μ)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM2_r74
            (by linarith only [ctx.bounds.hC₁]))
          (mul_le_mul_of_nonneg_left hMδ (by norm_num)))
          (mul_le_mul_of_nonneg_left hδ2 (by norm_num))
    _ = (136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
          160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ) := by ring

private theorem screenRow_term_approx (ctx : ScreenCtx) {j : Fin 4} {B K : Finset (Fin 4)}
    (hjB : j ∉ B) (hjK : j ∉ K) (T : Finset (Fin 2)) :
    |(∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) *
        screenBilin (scaleH ctx.μ) (probeMissProb ctx.μ (weakProbe j))
          (screenArmLeft ctx.μ B T) (screenArmLeftPrime ctx.μ j B T)
          (screenArmRight ctx.μ K T) (screenArmRightPrime ctx.μ j K T) -
      ctx.C.qHatSet (T.image screenProbe) *
        screenBilin (scaleH ctx.μ) (ctx.C.qHat (weakProbe j))
          (chainAvg ctx.C fun s => armLComp ctx.C (scaleH ctx.μ) s B T none)
          (chainAvg ctx.C fun s => armLComp ctx.C (scaleH ctx.μ) s B T (some j))
          (chainAvg ctx.C fun t => armRComp ctx.C (scaleH ctx.μ) t K T none)
          (chainAvg ctx.C fun t => armRComp ctx.C (scaleH ctx.μ) t K T (some j))| ≤
      (136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
        160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ) := by
  set h := scaleH ctx.μ
  set M := 2 * ctx.armBound / massA ctx.μ
  set δ := 2 * ctx.C₃ * (1 + ctx.armBound) * (ratioRho ctx.μ) ^ (2 / 3 : ℝ) / massA ctx.μ
  set ε := ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ)
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg (by norm_num) ctx.armBound_pos.le) ctx.hW.massA_pos.le
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      ctx.bounds.hC₃.le)
    (by linarith only [ctx.armBound_pos])) (Real.rpow_nonneg ctx.ρ_pos.le _)) ctx.hW.massA_pos.le
  have hε0 : 0 ≤ ε := mul_nonneg ctx.bounds.hC₁.le (Real.rpow_nonneg ctx.ρ_pos.le _)
  have hu := ctx.chainAvg_armLComp_bounds B T none (fun _ h => by cases h)
  have hu' := ctx.chainAvg_armLComp_bounds B T (some j) (fun _ h => by cases h; exact hjB)
  have hv := ctx.chainAvg_armRComp_bounds K T none (fun _ h => by cases h)
  have hv' := ctx.chainAvg_armRComp_bounds K T (some j) (fun _ h => by cases h; exact hjK)
  have hQj_q : |probeMissProb ctx.μ (weakProbe j) - ctx.C.qHat (weakProbe j)| ≤ ε := by
    have h1 := ctx.hq_diff (weakProbe j)
    simp only [weakWeight_weakProbe, pow_one] at h1
    calc _ ≤ ctx.C₁ * h * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := h1
      _ ≤ ctx.C₁ * 1 * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ctx.h_le_one ctx.bounds.hC₁.le)
            (Real.rpow_nonneg ctx.ρ_pos.le _)
      _ = ε := by dsimp only [ε]; ring
  have hQ2 : |probeMissProb ctx.μ (weakProbe j)| ≤ 2 := by
    have h1 := abs_le.1 hQj_q
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, ctx.bounds.hC1_rho,
        ctx.C.qHat_pos (weakProbe j),
      qHat_le_one ctx.C (weakProbe j)]
  have hlamQ4 : |(1 - probeMissProb ctx.μ (weakProbe j)) / h| ≤ 4 := by
    have h1 := abs_le.1 (ctx.qHat_weak_div_diff_le j)
    have h2 := ctx.one_sub_qHat_div_h_bounds j
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, ctx.bounds.hC1_rho]
  have hQT4 : |∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)| ≤ 4 := by
    have h1 := abs_le.1 (ctx.prod_missProb_screen_diff_le T)
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, ctx.bounds.hC1_rho,
      ctx.C.qHatSet_pos (T.image screenProbe), qHatSet_le_one ctx.C (T.image screenProbe)]
  have hU : |screenArmLeft ctx.μ B T -
      chainAvg ctx.C (fun s => armLComp ctx.C (scaleH ctx.μ) s B T none)| ≤ δ := by
    have h1 := ctx.screenArmLeft_approx B T none (fun _ h => by cases h)
    dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
    exact h1
  have hU' : |screenArmLeftPrime ctx.μ j B T -
      chainAvg ctx.C (fun s => armLComp ctx.C (scaleH ctx.μ) s B T (some j))| ≤ δ := by
    have h1 := ctx.screenArmLeft_approx B T (some j) (fun _ h => by cases h; exact hjB)
    dsimp only [Option.isSome_some, ↓reduceIte] at h1
    exact h1
  have hV : |screenArmRight ctx.μ K T -
      chainAvg ctx.C (fun t => armRComp ctx.C (scaleH ctx.μ) t K T none)| ≤ δ := by
    have h1 := ctx.screenArmRight_approx K T none (fun _ h => by cases h)
    dsimp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
    exact h1
  have hV' : |screenArmRightPrime ctx.μ j K T -
      chainAvg ctx.C (fun t => armRComp ctx.C (scaleH ctx.μ) t K T (some j))| ≤ δ := by
    have h1 := ctx.screenArmRight_approx K T (some j) (fun _ h => by cases h; exact hjK)
    dsimp only [Option.isSome_some, ↓reduceIte] at h1
    exact h1
  have hQT_diff : |(∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) -
      ctx.C.qHatSet (T.image screenProbe)| ≤ 3 * ε := by
    have h1 := ctx.prod_missProb_screen_diff_le T
    rwa [mul_assoc] at h1
  have hbase := screenBilin_perturb_bound ctx.h_pos ctx.h_le_one
    (ctx.C.qHat_pos (weakProbe j)).le (qHat_le_one ctx.C (weakProbe j))
    (ctx.one_sub_qHat_div_h_bounds j).1 (ctx.one_sub_qHat_div_h_bounds j).2
    hQj_q (ctx.qHat_weak_div_diff_le j) hQT_diff hQT4 hQ2 hlamQ4
    hM0 hδ0 hε0 hu.1 hu.2 hu'.1 hu'.2 hv.1 hv.2 hv'.1 hv'.2 hU hU' hV hV'
  exact hbase.trans ctx.screenRow_term_approx_scale

/-- Uniform error constant for the comparison of the three observed terms. -/
noncomputable def layerErrConst (ctx : ScreenCtx) : ℝ :=
  ctx.C₃ * (2 + 96 * ctx.armBound ^ 2) +
  4 * (136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
    160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2)

/-- After forward cancellation only diagonal and reverse comparison pairs remain. -/
theorem screenRow_approx_compSum (ctx : ScreenCtx) {j : Fin 4} {B K : Finset (Fin 4)}
    (hV : ValidExt j B K) :
    |screenRow ctx.μ j B K -
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t ≤ s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          screenCompP ctx.C (scaleH ctx.μ) j B K s t else 0| ≤
      ctx.layerErrConst * Real.sqrt (ratioRho ctx.μ) := by
  set h := scaleH ctx.μ
  have hbil_sum :
      (∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * ctx.C.qHatSet (T.image screenProbe) *
        screenBilin h (ctx.C.qHat (weakProbe j))
          (chainAvg ctx.C fun s => armLComp ctx.C h s B T none)
          (chainAvg ctx.C fun s => armLComp ctx.C h s B T (some j))
          (chainAvg ctx.C fun t => armRComp ctx.C h t K T none)
          (chainAvg ctx.C fun t => armRComp ctx.C h t K T (some j))) =
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        stageWeightPi ctx.C s * stageWeightPi ctx.C t * screenCompP ctx.C h j B K s t := by
    have hT : ∀ T : Finset (Fin 2),
        (-1 : ℝ) ^ T.card * ctx.C.qHatSet (T.image screenProbe) *
          screenBilin h (ctx.C.qHat (weakProbe j))
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T none)
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T (some j))
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T none)
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T (some j)) =
        ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            ((-1 : ℝ) ^ T.card * ctx.C.qHatSet (T.image screenProbe) *
              screenBilin h (ctx.C.qHat (weakProbe j))
                (armLComp ctx.C h s B T none) (armLComp ctx.C h s B T (some j))
                (armRComp ctx.C h t K T none) (armRComp ctx.C h t K T (some j))) := by
      intro T
      unfold chainAvg
      rw [screenBilin_sum_bilin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold screenBilin; ring
    simp_rw [hT]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum]
    rfl
  have hsub_tri :
      (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        stageWeightPi ctx.C s * stageWeightPi ctx.C t * screenCompP ctx.C h j B K s t) -
      chainOrdAvg ctx.C (screenCompP ctx.C h j B K) =
      ∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
        if t ≤ s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
          screenCompP ctx.C h j B K s t else 0 := by
    unfold chainOrdAvg
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s < t
    · simp [hst, not_le_of_gt hst]
    · simp [hst, le_of_not_gt hst]
  have hdecomp :
      screenRow ctx.μ j B K -
        (∑ s : Fin ctx.C.len, ∑ t : Fin ctx.C.len,
          if t ≤ s then stageWeightPi ctx.C s * stageWeightPi ctx.C t *
            screenCompP ctx.C h j B K s t else 0) =
      (screenForward ctx.μ j B K + chainOrdAvg ctx.C (screenCompP ctx.C h j B K)) +
      ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card *
        ((∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) *
          screenBilin h (probeMissProb ctx.μ (weakProbe j))
            (screenArmLeft ctx.μ B T) (screenArmLeftPrime ctx.μ j B T)
            (screenArmRight ctx.μ K T) (screenArmRightPrime ctx.μ j K T) -
        ctx.C.qHatSet (T.image screenProbe) *
          screenBilin h (ctx.C.qHat (weakProbe j))
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T none)
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T (some j))
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T none)
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T (some j))) := by
    rw [← hsub_tri, ← hbil_sum, screenRow]
    have hsum_sub :
        (∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card *
          (∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) *
          screenBilin h (probeMissProb ctx.μ (weakProbe j))
            (screenArmLeft ctx.μ B T) (screenArmLeftPrime ctx.μ j B T)
            (screenArmRight ctx.μ K T) (screenArmRightPrime ctx.μ j K T)) -
        (∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * ctx.C.qHatSet (T.image screenProbe) *
          screenBilin h (ctx.C.qHat (weakProbe j))
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T none)
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T (some j))
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T none)
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T (some j))) =
        ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card *
          ((∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) *
            screenBilin h (probeMissProb ctx.μ (weakProbe j))
              (screenArmLeft ctx.μ B T) (screenArmLeftPrime ctx.μ j B T)
              (screenArmRight ctx.μ K T) (screenArmRightPrime ctx.μ j K T) -
          ctx.C.qHatSet (T.image screenProbe) *
            screenBilin h (ctx.C.qHat (weakProbe j))
              (chainAvg ctx.C fun s => armLComp ctx.C h s B T none)
              (chainAvg ctx.C fun s => armLComp ctx.C h s B T (some j))
              (chainAvg ctx.C fun t => armRComp ctx.C h t K T none)
              (chainAvg ctx.C fun t => armRComp ctx.C h t K T (some j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => by ring
    linarith only [hsum_sub]
  rw [hdecomp]
  have hsum_bd :
      |∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card *
        ((∏ sc ∈ T, probeMissProb ctx.μ (screenProbe sc)) *
          screenBilin h (probeMissProb ctx.μ (weakProbe j))
            (screenArmLeft ctx.μ B T) (screenArmLeftPrime ctx.μ j B T)
            (screenArmRight ctx.μ K T) (screenArmRightPrime ctx.μ j K T) -
        ctx.C.qHatSet (T.image screenProbe) *
          screenBilin h (ctx.C.qHat (weakProbe j))
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T none)
            (chainAvg ctx.C fun s => armLComp ctx.C h s B T (some j))
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T none)
            (chainAvg ctx.C fun t => armRComp ctx.C h t K T (some j)))| ≤
      4 * ((136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
        160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ)) := by
    calc _ ≤ ∑ T : Finset (Fin 2), |(-1 : ℝ) ^ T.card * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T : Finset (Fin 2),
            (136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
              160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ) := by
          refine Finset.sum_le_sum fun T _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact ctx.screenRow_term_approx hV.1 hV.2.1 T
      _ = 4 * ((136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
            160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          norm_num
  calc _ ≤ |screenForward ctx.μ j B K + chainOrdAvg ctx.C (screenCompP ctx.C h j B K)| +
          |∑ T : Finset (Fin 2), _| := abs_add_le _ _
    _ ≤ ctx.C₃ * (2 + 96 * ctx.armBound ^ 2) * Real.sqrt (ratioRho ctx.μ) +
          4 * ((136 * ctx.C₁ * ctx.armBound ^ 2 + 320 * ctx.C₃ * (1 + ctx.armBound) ^ 2 +
            160 * ctx.C₃ ^ 2 * (1 + ctx.armBound) ^ 2) * Real.sqrt (ratioRho ctx.μ)) :=
        add_le_add (ctx.screenForward_approx hV) hsum_bd
    _ = ctx.layerErrConst * Real.sqrt (ratioRho ctx.μ) := by
        unfold layerErrConst; ring

end ScreenCtx

end Percolation.BondChain.Screens
