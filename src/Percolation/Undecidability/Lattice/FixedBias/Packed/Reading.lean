/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.AxialRatio

/-!
# Accuracy of a packed coordinate

Compare the shifted and unshifted transverse responses at the same station. Their
common Hessian factor cancels, leaving an error controlled by the size of the mark.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- The station distance is comparable to the common scale. -/
private theorem station_distance {j : Fin d} {y : Site d} {t : ℝ} (ht : 0 < t)
    (hy : ‖t⁻¹ • siteVec y - Pi.single j 1‖ ≤ 1 / 8) :
    7 / 8 * t ≤ supNorm y ∧ (supNorm y : ℝ) ≤ 9 / 8 * t := by
  have h := (abs_norm_sub_norm_le (t⁻¹ • siteVec y) (Pi.single j 1)).trans hy
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, norm_siteVec, inv_mul_eq_div,
    Pi.norm_single, norm_one] at h
  constructor
  · exact (le_div_iff₀ ht).mp (by linarith only [(abs_le.mp h).1])
  · exact (div_le_iff₀ ht).mp (by linarith only [(abs_le.mp h).2])

/-- The same transverse estimate controls the reference reading and every shifted reading.
Both have the Hessian at the original station, so no angular error survives in their ratio. -/
private theorem abs_shifted_reading_sub_le (E : KernelExpansion d K)
    {k : Fin d} {y X : Site d} {t : ℝ} (hyk : y k = 0) (ht : 0 < t)
    (hy : 7 / 8 * t ≤ supNorm y) (hX : 1 + (supNorm X : ℝ) ≤ t / (32 * E.scale)) :
    let H := iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single k 1, Pi.single k 1]
    |1 - K (y - X + step k) / K (y - X) - H / 2 * (1 - 2 * (X k : ℝ))| ≤
      20 * E.scale ^ 2 * (1 + (supNorm X : ℝ)) ^ 2 / t ^ 2 := by
  intro H
  have hs := E.scale_pos
  have hsmall : 1 + |(y k : ℝ)| + supNorm X ≤ supNorm y / (16 * E.scale) := by
    rw [hyk, Int.cast_zero, abs_zero, add_zero, le_div_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 32 * E.scale)).mp hX, hy, ht]
  have hb := E.abs_div_transverse_step_sub_one_add_le 1 hsmall
  simp only [one_smul, Units.val_one, Int.cast_one, one_mul, Pi.sub_apply, hyk, zero_sub,
    Int.cast_neg, Int.cast_zero, abs_zero, add_zero] at hb
  rw [show ∀ x a : ℝ, 1 - x - H / 2 * (1 - 2 * a) = -(x - 1 + H * (-a + 1 / 2)) by
    intros; ring, abs_neg]
  refine hb.trans ?_
  calc _ ≤ 14 * E.scale ^ 2 * (1 + (supNorm X : ℝ)) ^ 2 / (7 / 8 * t) ^ 2 := by gcongr
    _ = (14 / (7 / 8) ^ 2) * E.scale ^ 2 * (1 + (supNorm X : ℝ)) ^ 2 / t ^ 2 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- A sufficiently remote station has a nonvanishing reference response. -/
private theorem reference_reading_lower (E : KernelExpansion d K) {k : Fin d} {y : Site d}
    {t : ℝ} (hyk : y k = 0) (ht : 160 * E.scale ^ 3 ≤ t)
    (hlo : 7 / 8 * t ≤ supNorm y) (hhi : (supNorm y : ℝ) ≤ 9 / 8 * t)
    (h0 : |1 - K (y + step k) / K y -
      iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single k 1, Pi.single k 1] / 2| ≤
        20 * E.scale ^ 2 / t ^ 2) :
    1 / (8 * E.scale * t) ≤ 1 - K (y + step k) / K y := by
  have hs := E.scale_pos
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hy : 0 < ‖siteVec y‖ := by rw [norm_siteVec]; linarith only [hlo, ht']
  have hH := inv_mul_norm_le_hessian E (norm_pos_iff.mp hy) (k := k) (by simp [hyk])
  have hl : 1 / (2 * E.scale * t) ≤ (E.scale * ‖siteVec y‖)⁻¹ := by
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [norm_siteVec, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hhi, ht']) hs.le
  have herr : 20 * E.scale ^ 2 / t ^ 2 ≤ 1 / (8 * E.scale * t) := by
    field_simp
    linarith only [ht]
  have heq : 1 / (2 * E.scale * t) = 4 * (1 / (8 * E.scale * t)) := by ring
  linarith only [heq, hl.trans hH, (abs_le.mp h0).1, herr]

/-- Accuracy of the coordinate obtained by dividing the shifted response by the reference
response. The error is quadratic in the size of the mark and inversely proportional to `t`. -/
theorem reading_accuracy_bound (E : KernelExpansion d K) {j k : Fin d} {y X : Site d} {t : ℝ}
    (hyk : y k = 0) (ht : 160 * E.scale ^ 3 ≤ t)
    (hy_close : ‖t⁻¹ • (fun a => (y a : ℝ)) - Pi.single j 1‖ ≤ 1 / 8)
    (hX_small : 1 + (supNorm X : ℝ) ≤ t / (32 * E.scale)) :
    let q0 : ℝ := 1 - K (y + step k) / K y
    let qX : ℝ := 1 - K (y - X + step k) / K (y - X)
    1 / (8 * E.scale * t) ≤ q0 ∧
    |(1 / 2 : ℝ) * (1 - qX / q0) - (X k : ℝ)| ≤
      240 * E.scale ^ 3 * (1 + (supNorm X : ℝ)) ^ 2 / t := by
  have hsc := E.scale_pos
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨hlo, hhi⟩ := station_distance ht_pos hy_close
  have hz : 1 + (supNorm (0 : Site d) : ℝ) ≤ t / (32 * E.scale) := by
    simpa using (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (supNorm X))) hX_small)
  have hq0_err := abs_shifted_reading_sub_le E hyk ht_pos hlo hz
  simp only [sub_zero, Pi.zero_apply, Int.cast_zero, mul_zero, mul_one, supNorm_zero,
    Nat.cast_zero, add_zero, one_pow] at hq0_err
  have hq0_lo := reference_reading_lower E hyk ht hlo hhi hq0_err
  have hqX_err := abs_shifted_reading_sub_le E hyk ht_pos hlo hX_small
  set Hy := iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single k 1, Pi.single k 1]
  set q0 : ℝ := 1 - K (y + step k) / K y
  set qX : ℝ := 1 - K (y - X + step k) / K (y - X)
  set S : ℝ := 1 + (supNorm X : ℝ)
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hS_le_sq : S ≤ S ^ 2 := by simpa [sq] using le_mul_of_one_le_right (by positivity) hS1
  have hXk_le := abs_apply_le_supNorm X k
  refine ⟨hq0_lo, ?_⟩
  have hq0_pos : 0 < q0 := lt_of_lt_of_le (by positivity) hq0_lo
  have halg : (1 / 2 : ℝ) * (1 - qX / q0) - (X k : ℝ) =
      ((1 - 2 * (X k : ℝ)) * (q0 - Hy / 2) -
        (qX - Hy / 2 * (1 - 2 * (X k : ℝ)))) / (2 * q0) := by
    field_simp; ring
  rw [halg, abs_div, abs_of_pos (by positivity : 0 < 2 * q0)]
  have h12 : |1 - 2 * (X k : ℝ)| ≤ 2 * S := by
    have h := abs_sub (1 : ℝ) (2 * (X k : ℝ))
    rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    dsimp only [S]; linarith only [h, hXk_le]
  have hnum : |(1 - 2 * (X k : ℝ)) * (q0 - Hy / 2) -
      (qX - Hy / 2 * (1 - 2 * (X k : ℝ)))| ≤ 60 * E.scale ^ 2 * S ^ 2 / t ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul h12 hq0_err (abs_nonneg _) (by positivity)) hqX_err).trans ?_
    calc _ = 40 * E.scale ^ 2 * S / t ^ 2 + 20 * E.scale ^ 2 * S ^ 2 / t ^ 2 := by ring
      _ ≤ 40 * E.scale ^ 2 * S ^ 2 / t ^ 2 + 20 * E.scale ^ 2 * S ^ 2 / t ^ 2 := by gcongr
      _ = _ := by ring
  have hden : 1 / (4 * E.scale * t) ≤ 2 * q0 := by
    calc 1 / (4 * E.scale * t) = 2 * (1 / (8 * E.scale * t)) := by ring
      _ ≤ 2 * q0 := mul_le_mul_of_nonneg_left hq0_lo two_pos.le
  calc _ ≤ (60 * E.scale ^ 2 * S ^ 2 / t ^ 2) / (1 / (4 * E.scale * t)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 240 * E.scale ^ 3 * S ^ 2 / t := by field_simp; ring

end Percolation.Lattice.Packed
