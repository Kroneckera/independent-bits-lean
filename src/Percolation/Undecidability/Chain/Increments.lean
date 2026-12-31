/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.OfDiscrete
public import Percolation.Undecidability.Chain.Witness.Main

/-!
# Simultaneous extraction of increments and realization of step profiles

See `GUIDE.md` §10. Break weights put the neutral and screened readings on the same
probability space. Conversely, a path with spokes approximates prescribed equal-grid profiles
and auxiliary coordinates while remaining on the anchor face.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- **Simultaneous extraction**:
for sufficiently small `y > 0`, if `μ ∈ bondLaws (Fin 8)` has `massO μ > 0`, `massA μ > 0`,
`massZ μ = 0`, and `∀ e ∈ baseResidualList μ, |e| ≤ y²`, then there exist four `IsStepProfile`
functions `x : Fin 4 → ℝ → ℝ` simultaneously matching `H_B`, `M_{ijl}`, `K^j_{il}`, and
`R^j_{B, 0}` (as well as `orderedInc1 (x i) ≤ L_i + C √y`) to additive error `C √y`. -/
theorem extract_weighted_increments :
    ∃ (y₀ C_ext : ℝ), 0 < y₀ ∧ 0 < C_ext ∧
      ∀ {μ : Setoid (Fin 8) → ℝ} {y : ℝ},
        μ ∈ bondLaws (Fin 8) → 0 < massO μ → 0 < massA μ → massZ μ = 0 →
        0 < y → y ≤ y₀ → (∀ e ∈ baseResidualList μ, |e| ≤ y ^ 2) →
        ∃ x : Fin 4 → ℝ → ℝ, (∀ i, IsStepProfile (x i)) ∧
          (∀ B : Finset (Fin 4), B.Nonempty →
            |leftRow μ B - ∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t| ≤ C_ext * Real.sqrt y) ∧
          (∀ i : Fin 4, orderedInc1 (x i) ≤ weakLoss μ i + C_ext * Real.sqrt y) ∧
          (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
            |middleRow μ {i, j, l} - orderedInc3 (x i) (x j) (x l)| ≤ C_ext * Real.sqrt y) ∧
          (∀ j i l : Fin 4, j ≠ i → j ≠ l → i ≠ l →
            |contrastRow μ j i l - primitiveContrast (x j) (fun t => x i t - x l t)| ≤
              C_ext * Real.sqrt y) ∧
          (∀ j : Fin 4, ∀ B : Finset (Fin 4), j ∉ B →
            |screenRow μ j B ∅ - weightedInc x j B| ≤ C_ext * Real.sqrt y) := by
  obtain ⟨y₁, C₁, hy₁, hC₁, hneutral⟩ := weak_rows_neutral
  obtain ⟨y₂, C₂, hy₂, hC₂, hscreen⟩ := screen_rows_contrast_and_weighted
  refine ⟨min (min y₁ y₂) (1 / 2), max C₁ C₂, by positivity, by positivity, ?_⟩
  intro μ y hμ hO hA hZ hy0 hy_le hD
  have hy1 : y < 1 := by
    have : y ≤ 1 / 2 := hy_le.trans (min_le_right _ _)
    exact this.trans_lt (by norm_num)
  have hy_y1 : y ≤ y₁ := hy_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy_y2 : y ≤ y₂ := hy_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hW, hLR⟩ := weakHyp_of_baseResidualList_le hy0 hy1 hO hA hZ hD
  obtain ⟨C, hC⟩ := exists_serialChain_fin8 hμ hO hA hZ
  obtain ⟨hσ, -, h_rng, h_mono, -, -, hH, hL, hM⟩ := hneutral hC hW hy_y1
  have hS := fun j => hscreen hC hW hy_y2 j (hLR j)
  let w : Fin C.len → ℝ := stageWeightPi C
  let v : Fin 4 → Fin C.len → ℝ := normProfile C (scaleH μ)
  have hw0 : ∀ s, 0 ≤ w s := stageWeightPi_nonneg C hσ
  have hw1 : ∑ s, w s = 1 := sum_stageWeightPi C hσ
  obtain ⟨hx_step, hx_prod, hx_inc1, hx_inc3, hx_con, hx_wt⟩ :=
    stepProfileOfDiscrete_spec hw0 hw1 (fun i s hs => (h_rng i s hs).2) h_mono
  have hy_le_sqrt : y ≤ Real.sqrt y := by
    rw [Real.le_sqrt hy0.le hy0.le]
    simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hy1.le hy0.le
  refine ⟨fun i => stepProfileOfDiscrete w (v i), hx_step, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [hx_prod B]
    exact (hH B hB).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro i
    rw [hx_inc1 i]
    have h1 := hL i
    dsimp only [chainOrdAvg] at h1
    have hC1_le : C₁ * y ≤ max C₁ C₂ * Real.sqrt y :=
      mul_le_mul (le_max_left _ _) hy_le_sqrt hy0.le (by positivity)
    exact h1.trans (add_le_add_right hC1_le _)
  · intro i j l hij hil hjl
    rw [hx_inc3 i j l]
    exact (hM i j l hij hil hjl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro j i l hji hjl hil
    rw [hx_con j i l]
    exact ((hS j).1 i l hji.symm hjl.symm hil).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · intro j B hjB
    rw [hx_wt j B]
    exact ((hS j).2 B hjB).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- **Equal-grid step-profile witnesses**:
for any equal-grid discrete profiles `prof : Fin 4 → Fin k → ℝ` (`k ≥ 1`, nondecreasing in `[0, 1]`,
mean `1 / 2`), and any `(uStar, vStar) ∈ [0, 1]^9`, finite bond networks on the zero face attain
the exact Lebesgue integrals of the corresponding equal-grid step profiles `x i` and auxiliary
limits `(uStar, vStar)` to arbitrary accuracy `ε > 0` with `𝒟 → 0`. -/
theorem exists_stepProfile_witness {k : ℕ} (hk : 0 < k)
    (prof : Fin 4 → Fin k → ℝ)
    (h_rng : ∀ i z, prof i z ∈ Set.Icc (0 : ℝ) 1)
    (h_mono : ∀ i, Monotone (prof i))
    (h_mean : ∀ i, (∑ z : Fin k, prof i z) / (k : ℝ) = 1 / 2)
    (uStar : Fin 8 → ℝ) (hu : ∀ idx, uStar idx ∈ Set.Icc (0 : ℝ) 1)
    (vStar : ℝ) (hv : vStar ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    let w : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
    let x : Fin 4 → ℝ → ℝ := fun i => stepProfileOfDiscrete w (prof i)
    ∃ μ ∈ bondLaws (Fin 8),
      0 < massO μ ∧ 0 < massA μ ∧ massZ μ = 0 ∧
      (∀ e ∈ baseResidualList μ, |e| < ε) ∧
      (∀ B : Finset (Fin 4), B.Nonempty →
        |leftRow μ B - ∫ t in (0 : ℝ)..1, ∏ i ∈ B, x i t| < ε) ∧
      (∀ i : Fin 4, |weakLoss μ i - orderedInc1 (x i)| < ε) ∧
      (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
        |middleRow μ {i, j, l} - orderedInc3 (x i) (x j) (x l)| < ε) ∧
      (∀ j i l : Fin 4, j ≠ i → j ≠ l → i ≠ l →
        |contrastRow μ j i l - primitiveContrast (x j) (fun t => x i t - x l t)| < ε) ∧
      (∀ j : Fin 4, ∀ B : Finset (Fin 4), j ∉ B →
        |screenRow μ j B ∅ - weightedInc x j B| < ε) ∧
      (∀ idx : Fin 8, |auxU μ idx - uStar idx| < ε) ∧
      |auxV μ - vStar| < ε := by
  intro w x
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hw0 : ∀ s : Fin k, 0 ≤ w s := fun _ => inv_nonneg.2 hkpos.le
  have hw1 : ∑ _s : Fin k, w _s = 1 := by
    simp [w, hkpos.ne']
  obtain ⟨_, hx_prod, hx_inc1, hx_inc3, hx_con, hx_wt⟩ :=
    stepProfileOfDiscrete_spec hw0 hw1 (fun i s _ => h_rng i s) (fun i _ _ _ _ hst => h_mono i hst)
  obtain ⟨μ, hμ, hO, hA, hZ, hD, hH, hM, hL, hK, hR, hU, hV⟩ :=
    exists_spokePath_witness hk prof h_rng h_mono h_mean uStar hu vStar hv hε
  have hsum1 (f : Fin k → ℝ) : ∑ s : Fin k, w s * f s = (∑ s : Fin k, f s) / (k : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hsum2 (g : Fin k → Fin k → ℝ) :
      (∑ s : Fin k, ∑ t : Fin k, if s < t then w s * w t * g s t else 0) =
        (∑ s : Fin k, ∑ t : Fin k, if s < t then g s t else 0) / (k : ℝ) ^ 2 := by
    have hfactor : ∀ s t : Fin k,
        (if s < t then w s * w t * g s t else 0) =
          ((k : ℝ) ^ 2)⁻¹ * (if s < t then g s t else 0) := fun s t => by
      split_ifs <;> simp [w, sq]
    simp_rw [hfactor, ← Finset.mul_sum, div_eq_inv_mul]
  refine ⟨μ, hμ, hO, hA, hZ, hD, ?_, ?_, ?_, ?_, ?_, hU, hV⟩
  · intro B hB; rw [hx_prod, hsum1]; exact hH B hB
  · intro i; rw [hx_inc1, hsum2]; exact hL i
  · intro i j l hij hil hjl; rw [hx_inc3, hsum2]; exact hM i j l hij hil hjl
  · intro j i l hji hjl hil; rw [hx_con, hsum2, ← neg_div]; exact hK j i l hji hjl hil
  · intro j B hjB; rw [hx_wt, hsum2]; exact hR j B hjB

end Percolation.BondChain
