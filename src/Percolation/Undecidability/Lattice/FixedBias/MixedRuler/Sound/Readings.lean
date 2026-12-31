/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Arithmetic

/-!
# Rounding the readings and forcing their signs

Outline: `GUIDE.md` §10.17. The errors in the numerator and the common denominator cancel
to first order. The reward cannot be positive if any recovered coordinate points away
from the second anchor.
-/

@[expose] public section

namespace Percolation.Lattice.MixedRuler

variable {d : ℕ} {K : Site d → ℝ}

/-- Multiplication by a sign preserves the absolute error. -/
private theorem abs_oriented_error {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {h W n R : ℝ}
    (herr : |h - (σ : ℝ) * W / n| ≤ R) : |h * (σ : ℝ) - W / n| ≤ R := by
  rcases hσ with rfl | rfl
  · simpa using herr
  · rw [← abs_neg]
    simpa [neg_sub, sub_eq_add_neg, add_comm, neg_div] using herr

/-- The half-step correction costs at most a factor of two. -/
private theorem abs_half_shift_le {a e B : ℝ} (he : |e| = 1) (ha : |a| ≤ B) (hB : 1 ≤ B) :
    |e * a + 1 / 2| ≤ 2 * B := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, he, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [ha, hB]

/-- The reference reading is close to the integer offset determined by the two signs. -/
theorem abs_reference_error_le (E : KernelExpansion d K)
    {C₁ C₂ cW CW B₀ : ℝ} (hC₁2 : 2 ≤ C₁) (hC₂2 : 2 ≤ C₂) (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW)
    (hB₀ : 1 ≤ B₀) {ke : Fin d} {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    {y : Site d} {h : ℝ} (hn_ge : C₂ ≤ (supNorm y : ℝ))
    (hyke : |(y ke : ℝ)| ≤ B₀ * (supNorm y : ℝ) ^ (1 / 4 : ℝ))
    (h3_zero : |(K (y + ε • step ke) / K y - 1) +
      ((supNorm y : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec y)
        ![Pi.single ke 1, Pi.single ke 1] / (supNorm y : ℝ)) *
        ((ε : ℝ) * (y ke : ℝ) + 1 / 2)| ≤ C₂ / (supNorm y : ℝ) ^ (3 / 2 : ℝ))
    (hh_lo : (2 * cW / 3) / (supNorm y : ℝ) ≤ |h|)
    (hh_approx : |h - ((ε * δ : ℤ) : ℝ) * ((supNorm y : ℝ) *
        iteratedFDeriv ℝ 2 E.norm (siteVec y)
          ![Pi.single ke 1, Pi.single ke 1]) / (supNorm y : ℝ)| ≤
      C₁ * (2 * CW) ^ (3 / 2 : ℝ) / (supNorm y : ℝ) ^ (3 / 2 : ℝ)) :
    let n : ℝ := (supNorm y : ℝ)
    let σ : ℤ := ε * δ
    let z0 : ℤ := if σ = 1 then -(ε * y ke) else ε * y ke + 1
    let r0 : ℝ := 1 / 2 + (K (y + ε • step ke) - K y) / (K y * h)
    let C_num : ℝ := C₂ * (1 + B₀) ^ 2 + C₂ + 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) +
      (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2)
    |r0 - (z0 : ℝ)| ≤ (C_num / (2 * cW / 3)) * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) := by
  intro n σ z0 r0 C_num
  let eR : Fin d → ℝ := Pi.single ke 1
  set W : ℝ := n * iteratedFDeriv ℝ 2 E.norm (siteVec y) ![eR, eR]
  set du : ℝ := K (y + ε • step ke) / K y - 1
  set A : ℝ := (ε : ℝ) * (y ke : ℝ) + 1 / 2
  have hn1 : 1 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have hL1 : 1 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn1]
  have h1_le_L2 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ hL1
  have hh_ne : h ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hh_lo)
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [σ]
  have hε_abs : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> simp
  have hσh_err : |h * (σ : ℝ) - W / n| ≤ C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ) :=
    abs_oriented_error hσ_cases hh_approx
  have hn54_le_32 : n ^ (5 / 4 : ℝ) ≤ n ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn54_eq : n ^ (5 / 4 : ℝ) = n * n ^ (1 / 4 : ℝ) := by
    rw [show n * n ^ (1 / 4 : ℝ) = n ^ (1 : ℝ) * n ^ (1 / 4 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hn_pos]; norm_num
  have hn32_div14 : n ^ (1 / 4 : ℝ) / n ^ (3 / 2 : ℝ) = 1 / n ^ (5 / 4 : ℝ) := by
    have hsplit : n ^ (3 / 2 : ℝ) = n ^ (1 / 4 : ℝ) * n ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsplit]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
  have hA_abs : |A| ≤ 2 * B₀ * n ^ (1 / 4 : ℝ) := by
    rw [mul_assoc]
    exact abs_half_shift_le hε_abs hyke
      (one_le_mul_of_one_le_of_one_le hB₀ (Real.one_le_rpow hn1 (by norm_num)))
  have hz0_real : (z0 : ℝ) = 1 / 2 - (σ : ℝ) * A := by
    rcases hσ_cases with h1 | h1 <;> simp only [z0, h1, ↓reduceIte, A] <;> push_cast <;> ring
  have hdiff : r0 - (z0 : ℝ) = (du + h * (σ : ℝ) * A) / h := by
    rw [hz0_real]; simp only [r0, du]; field_simp [(E.pos y).ne', hh_ne]; ring
  have hnum_le : |du + h * (σ : ℝ) * A| ≤ C_num * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) := by
    have hsplit : du + h * (σ : ℝ) * A = (du + (W / n) * A) + (h * (σ : ℝ) - W / n) * A := by ring
    rw [hsplit]
    have ht1 : |du + (W / n) * A| ≤ C₂ / n ^ (5 / 4 : ℝ) :=
      h3_zero.trans (div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hn_pos _)
        hn54_le_32)
    have ht2 : |(h * (σ : ℝ) - W / n) * A| ≤
        2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (5 / 4 : ℝ) := by
      rw [abs_mul]
      calc |h * (σ : ℝ) - W / n| * |A|
          ≤ (C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ)) * (2 * B₀ * n ^ (1 / 4 : ℝ)) :=
            mul_le_mul hσh_err hA_abs (abs_nonneg _) (by positivity)
        _ = 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) * (n ^ (1 / 4 : ℝ) / n ^ (3 / 2 : ℝ)) := by ring
        _ = 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (5 / 4 : ℝ) := by rw [hn32_div14]; ring
    have hC_sub : C₂ + 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) ≤ C_num := by
      have hp1 : 0 ≤ C₂ * (1 + B₀) ^ 2 := by positivity
      have hp2 : 0 ≤ (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) := by positivity
      simp only [C_num]; linarith
    calc |(du + (W / n) * A) + (h * (σ : ℝ) - W / n) * A|
        ≤ |du + (W / n) * A| + |(h * (σ : ℝ) - W / n) * A| := abs_add_le _ _
      _ ≤ (C₂ + 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ)) / n ^ (5 / 4 : ℝ) := by
          rw [add_div]; exact add_le_add ht1 ht2
      _ ≤ C_num / n ^ (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hC_sub (Real.rpow_nonneg hn_pos.le _)
      _ ≤ C_num * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_le_L2)
            (Real.rpow_nonneg hn_pos.le _)
  rw [hdiff, abs_div]
  calc |du + h * (σ : ℝ) * A| / |h|
      ≤ (C_num * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ)) / ((2 * cW / 3) / n) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hh_lo
    _ = (C_num / (2 * cW / 3)) * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) := by
        rw [hn54_eq]; field_simp [hcW_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']

private theorem abs_relative_step_le {C₂ CW B₀ n W Di Ai : ℝ}
    (hC₂_nn : 0 ≤ C₂) (hB₀_nn : 0 ≤ B₀) (hW_pos : 0 < W) (hW_hi : W ≤ CW) (hn1 : 1 ≤ n)
    (hAi_abs : |Ai| ≤ 3 * B₀ * (1 + Real.log n) * n ^ (1 / 4 : ℝ))
    (h3_i : |Di + (W / n) * Ai| ≤ C₂ * (1 + B₀) ^ 2 * (1 + Real.log n) ^ 2 / n ^ (3 / 2 : ℝ)) :
    |Di| ≤ (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) := by
  have hn_pos : 0 < n := by linarith only [hn1]
  have hCW : 0 < CW := hW_pos.trans_le hW_hi
  have hL1 : 1 ≤ 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
  have hL_le_sq : 1 + Real.log n ≤ (1 + Real.log n) ^ 2 := le_self_pow₀ hL1 two_ne_zero
  have hn34_le_32 : n ^ (3 / 4 : ℝ) ≤ n ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  rw [show Di = (Di + (W / n) * Ai) - (W / n) * Ai by ring]
  have ht1 : |Di + (W / n) * Ai| ≤
      C₂ * (1 + B₀) ^ 2 * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) :=
    h3_i.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos _)
      hn34_le_32)
  have ht2 : |(W / n) * Ai| ≤ 3 * CW * B₀ * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) := by
    rw [abs_mul, abs_of_pos (div_pos hW_pos hn_pos)]
    have hn_div : n ^ (1 / 4 : ℝ) / n = 1 / n ^ (3 / 4 : ℝ) := by
      rw [div_eq_iff hn_pos.ne', show (1 : ℝ) / n ^ (3 / 4 : ℝ) * n = n / n ^ (3 / 4 : ℝ) by ring,
        eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num
    calc W / n * |Ai| ≤ (CW / n) * (3 * B₀ * (1 + Real.log n) * n ^ (1 / 4 : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right hW_hi hn_pos.le) hAi_abs (abs_nonneg _)
            (div_nonneg hCW.le hn_pos.le)
      _ = 3 * CW * B₀ * (1 + Real.log n) * (n ^ (1 / 4 : ℝ) / n) := by ring
      _ = 3 * CW * B₀ * (1 + Real.log n) / n ^ (3 / 4 : ℝ) := by rw [hn_div]; ring
      _ ≤ 3 * CW * B₀ * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_sq (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
  have hsum : (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) =
      C₂ * (1 + B₀) ^ 2 * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) +
      3 * CW * B₀ * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) := by ring
  linarith only [abs_sub (Di + (W / n) * Ai) ((W / n) * Ai), ht1, ht2, hsum]

/-- The normalized mixed difference at a mark approximates its signed coordinate. -/
theorem abs_mark_error_le (E : KernelExpansion d K)
    {C₁ C₂ cW CW B₀ : ℝ} (hC₁2 : 2 ≤ C₁) (hC₂2 : 2 ≤ C₂) (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW)
    (hB₀ : 1 ≤ B₀) {ke : Fin d} {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    {y V : Site d} {h : ℝ} (hn_ge : C₂ ≤ (supNorm y : ℝ))
    (hyke : |(y ke : ℝ)| ≤ B₀ * (supNorm y : ℝ) ^ (1 / 4 : ℝ))
    (hV_sup : (supNorm V : ℝ) ≤ B₀ * (1 + Real.log (supNorm y : ℝ)))
    (h3_zero : |(K (y + ε • step ke) / K y - 1) +
      ((supNorm y : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec y)
        ![Pi.single ke 1, Pi.single ke 1] / (supNorm y : ℝ)) *
        ((ε : ℝ) * (y ke : ℝ) + 1 / 2)| ≤ C₂ / (supNorm y : ℝ) ^ (3 / 2 : ℝ))
    (h3_V : |(K (y - V + ε • step ke) / K (y - V) - 1) +
      ((supNorm y : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec y)
        ![Pi.single ke 1, Pi.single ke 1] / (supNorm y : ℝ)) *
        ((ε : ℝ) * (((y - V) ke : ℤ) : ℝ) + 1 / 2)| ≤
      C₂ * (1 + (supNorm V : ℝ)) ^ 2 / (supNorm y : ℝ) ^ (3 / 2 : ℝ))
    (hW_lo : cW ≤ (supNorm y : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec y)
      ![Pi.single ke 1, Pi.single ke 1])
    (hW_hi : (supNorm y : ℝ) * iteratedFDeriv ℝ 2 E.norm (siteVec y)
      ![Pi.single ke 1, Pi.single ke 1] ≤ CW)
    (hh_lo : (2 * cW / 3) / (supNorm y : ℝ) ≤ |h|)
    (hh_approx : |h - ((ε * δ : ℤ) : ℝ) * ((supNorm y : ℝ) *
        iteratedFDeriv ℝ 2 E.norm (siteVec y)
          ![Pi.single ke 1, Pi.single ke 1]) / (supNorm y : ℝ)| ≤
      C₁ * (2 * CW) ^ (3 / 2 : ℝ) / (supNorm y : ℝ) ^ (3 / 2 : ℝ))
    (hqV : |K (y - V) / K y - 1| ≤ (2 * CW) ^ (1 / 2 : ℝ) / (supNorm y : ℝ) ^ (1 / 2 : ℝ)) :
    let e : Site d := ε • step ke
    let n : ℝ := (supNorm y : ℝ)
    let rV : ℝ := (K (y - V + e) - K (y - V) - K (y + e) + K y) / (K y * h)
    let C_num : ℝ := C₂ * (1 + B₀) ^ 2 + C₂ + 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) +
      (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2)
    |rV - ((δ * V ke : ℤ) : ℝ)| ≤
      (C_num / (2 * cW / 3)) * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) := by
  intro e n rV C_num
  set σ : ℤ := ε * δ
  let eR : Fin d → ℝ := Pi.single ke 1
  set W : ℝ := n * iteratedFDeriv ℝ 2 E.norm (siteVec y) ![eR, eR]
  set du : ℝ := K (y + e) / K y - 1
  set Di : ℝ := K (y - V + e) / K (y - V) - 1
  set qi : ℝ := K (y - V) / K y
  set A : ℝ := (ε : ℝ) * (y ke : ℝ) + 1 / 2
  set Ai : ℝ := (ε : ℝ) * (((y - V) ke : ℤ) : ℝ) + 1 / 2
  have hn1 : 1 ≤ n := by linarith only [hC₂2, hn_ge]
  have hn_pos : 0 < n := by linarith only [hn1]
  have hC₁_nn : 0 ≤ C₁ := by linarith only [hC₁2]
  have hC₂_nn : 0 ≤ C₂ := by linarith only [hC₂2]
  have hB₀_nn : 0 ≤ B₀ := by linarith only [hB₀]
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have hW_pos : 0 < W := hcW_pos.trans_le hW_lo
  have hL1 : 1 ≤ 1 + Real.log n := by linarith only [Real.log_nonneg hn1]
  have hL_nn : 0 ≤ 1 + Real.log n := by linarith only [hL1]
  have hL_le_sq : 1 + Real.log n ≤ (1 + Real.log n) ^ 2 := le_self_pow₀ hL1 two_ne_zero
  have h1_le_L2 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ hL1
  have hn14_ge1 : 1 ≤ n ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hh_ne : h ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hh_lo)
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [σ]
  have hε_abs : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> simp
  have hσh_err : |h * (σ : ℝ) - W / n| ≤ C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ) :=
    abs_oriented_error hσ_cases hh_approx
  have hn54_le_32 : n ^ (5 / 4 : ℝ) ≤ n ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hn54_eq : n ^ (5 / 4 : ℝ) = n * n ^ (1 / 4 : ℝ) := by
    rw [show n * n ^ (1 / 4 : ℝ) = n ^ (1 : ℝ) * n ^ (1 / 4 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hn_pos]; norm_num
  have hn34_mul12 : n ^ (3 / 4 : ℝ) * n ^ (1 / 2 : ℝ) = n ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have h3_i : |Di + (W / n) * Ai| ≤ C₂ * (1 + B₀) ^ 2 * (1 + Real.log n) ^ 2 / n ^ (3 / 2 : ℝ) := by
    have h1sup : 1 + (supNorm V : ℝ) ≤ (1 + B₀) * (1 + Real.log n) := by
      have hmul : (1 + B₀) * (1 + Real.log n) = (1 + Real.log n) + B₀ * (1 + Real.log n) := by ring
      linarith only [hV_sup, hL1, hmul]
    refine h3_V.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _))
    calc C₂ * (1 + (supNorm V : ℝ)) ^ 2 ≤ C₂ * ((1 + B₀) * (1 + Real.log n)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1sup 2) hC₂_nn
      _ = C₂ * (1 + B₀) ^ 2 * (1 + Real.log n) ^ 2 := by ring
  have hVke_le : |(V ke : ℝ)| ≤ B₀ * (1 + Real.log n) := by
    exact (abs_apply_le_supNorm V ke).trans hV_sup
  have hA_abs : |A| ≤ 2 * B₀ * n ^ (1 / 4 : ℝ) := by
    rw [mul_assoc]
    exact abs_half_shift_le hε_abs hyke (one_le_mul_of_one_le_of_one_le hB₀ hn14_ge1)
  have hA_sub : A - Ai = (ε : ℝ) * (V ke : ℝ) := by simp only [A, Ai, Pi.sub_apply]; push_cast; ring
  have hzi_eq : ((δ * V ke : ℤ) : ℝ) = (σ : ℝ) * (A - Ai) := by
    rw [hA_sub]; simp only [σ]
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> push_cast <;> ring
  have hdiff_i : rV - ((δ * V ke : ℤ) : ℝ) =
      ((Di + (W / n) * Ai) - (du + (W / n) * A) - (h * (σ : ℝ) - W / n) * (A - Ai) +
        (qi - 1) * Di) / h := by
    rw [hzi_eq]
    have hrV_eq : rV = (qi * Di - du) / h := by
      simp only [rV, qi, Di, du]; field_simp [(E.pos y).ne', (E.pos _).ne', hh_ne]; ring
    rw [hrV_eq]; field_simp [hh_ne]; ring
  have hAi_abs : |Ai| ≤ 3 * B₀ * (1 + Real.log n) * n ^ (1 / 4 : ℝ) := by
    rw [show Ai = A - (ε : ℝ) * (V ke : ℝ) by linarith only [hA_sub]]
    have ha : 2 * B₀ * n ^ (1 / 4 : ℝ) ≤ 2 * B₀ * (1 + Real.log n) * n ^ (1 / 4 : ℝ) := by
      have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * B₀ * n ^ (1 / 4 : ℝ)) hL1
      linarith only [h1]
    have hb' : B₀ * (1 + Real.log n) ≤ B₀ * (1 + Real.log n) * n ^ (1 / 4 : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg hB₀_nn hL_nn) hn14_ge1
    calc |A - (ε : ℝ) * (V ke : ℝ)| ≤ |A| + |(ε : ℝ) * (V ke : ℝ)| := abs_sub _ _
      _ = |A| + |(V ke : ℝ)| := by rw [abs_mul, hε_abs, one_mul]
      _ ≤ 3 * B₀ * (1 + Real.log n) * n ^ (1 / 4 : ℝ) := by linarith only [hA_abs, hVke_le, ha, hb']
  have hDi_abs : |Di| ≤ (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) *
      (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ) :=
    abs_relative_step_le hC₂_nn hB₀_nn hW_pos hW_hi hn1 hAi_abs h3_i
  have hnum_i : |(Di + (W / n) * Ai) - (du + (W / n) * A) - (h * (σ : ℝ) - W / n) * (A - Ai) +
      (qi - 1) * Di| ≤ C_num * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) := by
    have ht1 : |Di + (W / n) * Ai| ≤
        C₂ * (1 + B₀) ^ 2 * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) :=
      h3_i.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos _)
        hn54_le_32)
    have ht2 : |du + (W / n) * A| ≤ C₂ * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) :=
      h3_zero.trans ((div_le_div_of_nonneg_left hC₂_nn (Real.rpow_pos_of_pos hn_pos _)
        hn54_le_32).trans (div_le_div_of_nonneg_right
          (le_mul_of_one_le_right hC₂_nn h1_le_L2) (Real.rpow_nonneg hn_pos.le _)))
    have ht3 : |(h * (σ : ℝ) - W / n) * (A - Ai)| ≤
        2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) := by
      rw [abs_mul, hA_sub, abs_mul, hε_abs, one_mul]
      have hterm_nn : 0 ≤ B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) := by positivity
      calc |h * (σ : ℝ) - W / n| * |(V ke : ℝ)|
          ≤ (C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ)) * (B₀ * (1 + Real.log n)) :=
            mul_le_mul hσh_err hVke_le (abs_nonneg _) (by positivity)
        _ = B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) * (1 + Real.log n) / n ^ (3 / 2 : ℝ) := by ring
        _ ≤ 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) := by
            refine (div_le_div_of_nonneg_left (mul_nonneg hterm_nn hL_nn)
              (Real.rpow_pos_of_pos hn_pos _) hn54_le_32).trans
              (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _))
            have h1 : B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) ≤ 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) := by
              linarith only [hterm_nn]
            exact mul_le_mul h1 hL_le_sq hL_nn (by linarith only [hterm_nn])
    have ht4 : |(qi - 1) * Di| ≤ (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) *
        (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ) := by
      rw [abs_mul]
      calc |qi - 1| * |Di|
          ≤ ((2 * CW) ^ (1 / 2 : ℝ) / n ^ (1 / 2 : ℝ)) *
            ((3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) * (1 + Real.log n) ^ 2 / n ^ (3 / 4 : ℝ)) :=
            mul_le_mul hqV hDi_abs (abs_nonneg _) (by positivity)
        _ = (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2) *
            (1 + Real.log n) ^ 2 / (n ^ (3 / 4 : ℝ) * n ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hn34_mul12]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ht1 ht2)) ht3)) ht4).trans_eq ?_
    simp only [C_num, add_mul, add_div]
  rw [hdiff_i, abs_div]
  calc _ / |h|
      ≤ (C_num * (1 + Real.log n) ^ 2 / n ^ (5 / 4 : ℝ)) / ((2 * cW / 3) / n) :=
        div_le_div₀ (by positivity) hnum_i (by positivity) hh_lo
    _ = (C_num / (2 * cW / 3)) * (1 + Real.log n) ^ 2 / n ^ (1 / 4 : ℝ) := by
        rw [hn54_eq]; field_simp [hcW_pos.ne', hn_pos.ne', (Real.rpow_pos_of_pos hn_pos _).ne']

/-- A product above the reward threshold forces all decoded signs to be positive. -/
theorem pos_of_reward (hd : 2 ≤ d) (E : KernelExpansion d K) {b N₀ : ℕ}
    (hb : 1 ≤ b) {C₀ ρ : ℝ} (hC₀_pos : 0 < C₀) (hN₀_C₀ : C₀ ≤ (N₀ : ℝ))
    (hN₀_lam : C₀ / (N₀ : ℝ) ≤ E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1) / (8 * (b : ℝ)))
    (hscale : StepScale E C₀)
    {ke : Fin d} {δ : ℤˣ} {X : ℕ → Site d}
    (hX_ge : ∀ i < b, N₀ ≤ ((δ : ℤ) * X i ke).natAbs)
    (hρ_lo : Real.exp (((b : ℝ) - 3 / 4) * E.norm (Pi.single ⟨0, Nat.lt_of_succ_lt hd⟩ 1)) < ρ)
    (hP'_gt : ρ * (∏ i ∈ Finset.range b, K (X i)) <
      ∏ i ∈ Finset.range b, K (X i - δ • step ke)) :
    ∀ i < b, 0 < (δ : ℤ) * X i ke := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_succ_lt hd⟩
  set lam : ℝ := E.norm (Pi.single i₀ 1)
  have hlam : 0 < lam := E.norm_single_pos i₀
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN₀_pos : (0 : ℝ) < N₀ := hC₀_pos.trans_le hN₀_C₀
  have hX_sup : ∀ i < b, (N₀ : ℝ) ≤ (supNorm (X i) : ℝ) := fun i hi => by
    have h := hX_ge i hi
    rw [Int.natAbs_mul, show (δ : ℤ).natAbs = 1 by
      rcases Int.units_eq_one_or δ with rfl | rfl <;> rfl, one_mul] at h
    exact_mod_cast h.trans (natAbs_le_supNorm (X i) ke)
  have hX_ne : ∀ i < b, siteVec (X i) ≠ 0 := fun i hi =>
    norm_pos_iff.mp (by rw [norm_siteVec]; exact hN₀_pos.trans_le (hX_sup i hi))
  have hstep_log : ∀ i < b,
      Real.log (K (X i - δ • step ke) / K (X i)) ≤
        fderiv ℝ E.norm (fun j => (X i j : ℝ)) (((δ : ℤ) : ℝ) • Pi.single ke 1) +
          lam / (8 * (b : ℝ)) := fun i hi => by
    have h₁ := hscale.abs_log_reward_le hN₀_C₀ hN₀_lam ke δ (hX_sup i hi)
    exact sub_le_iff_le_add'.mp (abs_le.mp h₁).2
  have hfactor_all : ∀ i < b,
      Real.log (K (X i - δ • step ke) / K (X i)) ≤ lam + lam / (8 * (b : ℝ)) := fun i hi => by
    have hle := (le_abs_self _).trans (E.abs_fderiv_norm_le_norm (hX_ne i hi)
      (((δ : ℤ) : ℝ) • Pi.single ke 1))
    have hnorm_e : E.norm (((δ : ℤ) : ℝ) • Pi.single ke 1) = lam := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, E.norm_single_eq ke i₀]
      rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [lam]
    exact (hstep_log i hi).trans (add_le_add_left (hle.trans_eq hnorm_e) _)
  by_contra hnot
  push Not at hnot
  obtain ⟨i₁, hi₁, hle0⟩ := hnot
  have hfactor_neg : Real.log (K (X i₁ - δ • step ke) / K (X i₁)) ≤ lam / (8 * (b : ℝ)) := by
    have hcoord : 0 ≤ ((-δ : ℤˣ) : ℤ) * X i₁ ke := by simpa using neg_nonneg.mpr hle0
    have hx := hN₀_C₀.trans (hX_sup i₁ hi₁)
    have hstrict := E.kernel_add_step_lt hd (x := X i₁) (k := ke) (ε := -δ)
      ((le_add_of_nonneg_right zero_le_one).trans (hscale.threshold.trans hx)) hcoord
    rw [Units.smul_def, Units.val_neg, neg_smul, ← sub_eq_add_neg] at hstrict
    exact (Real.log_nonpos (div_pos (E.pos _) (E.pos _)).le
      ((div_le_one (E.pos _)).2 hstrict.le)).trans (by positivity)
  have hsum_le : ∑ i ∈ Finset.range b, Real.log (K (X i - δ • step ke) / K (X i)) ≤
      ((b : ℝ) - 7 / 8) * lam := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi₁)]
    have hrest : ∑ i ∈ (Finset.range b).erase i₁,
        Real.log (K (X i - δ • step ke) / K (X i)) ≤
        (((Finset.range b).erase i₁).card : ℝ) * (lam + lam / (8 * (b : ℝ))) := by
      calc ∑ i ∈ (Finset.range b).erase i₁, Real.log (K (X i - δ • step ke) / K (X i))
          ≤ ∑ _i ∈ (Finset.range b).erase i₁, (lam + lam / (8 * (b : ℝ))) :=
            Finset.sum_le_sum fun i hi =>
              hfactor_all i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range b).erase i₁).card : ℝ) = (b : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hi₁), Finset.card_range,
        Nat.cast_sub hb, Nat.cast_one]
    rw [hcard] at hrest
    have halg : lam / (8 * (b : ℝ)) + ((b : ℝ) - 1) * (lam + lam / (8 * (b : ℝ))) =
        ((b : ℝ) - 7 / 8) * lam := by field_simp [hb_pos.ne']; ring
    linarith
  have hP_pos : 0 < ∏ i ∈ Finset.range b, K (X i) := Finset.prod_pos fun _ _ => E.pos _
  have hP'_pos : 0 < ∏ i ∈ Finset.range b, K (X i - δ • step ke) :=
    Finset.prod_pos fun _ _ => E.pos _
  have hratio_log : Real.log ((∏ i ∈ Finset.range b, K (X i - δ • step ke)) /
      (∏ i ∈ Finset.range b, K (X i))) =
      ∑ i ∈ Finset.range b, Real.log (K (X i - δ • step ke) / K (X i)) := by
    rw [← Finset.prod_div_distrib, Real.log_prod]
    intro i _; exact (div_pos (E.pos _) (E.pos _)).ne'
  have hratio_le : (∏ i ∈ Finset.range b, K (X i - δ • step ke)) /
      (∏ i ∈ Finset.range b, K (X i)) ≤ Real.exp (((b : ℝ) - 7 / 8) * lam) := by
    rw [← Real.exp_log (div_pos hP'_pos hP_pos), hratio_log]
    exact Real.exp_le_exp.2 hsum_le
  have hexp_lt : Real.exp (((b : ℝ) - 7 / 8) * lam) < ρ :=
    (Real.exp_lt_exp.2 (by nlinarith)).trans hρ_lo
  have hcontra : ∏ i ∈ Finset.range b, K (X i - δ • step ke) <
      ρ * ∏ i ∈ Finset.range b, K (X i) :=
    (div_lt_iff₀ hP_pos).1 (hratio_le.trans_lt hexp_lt)
  linarith

end Percolation.Lattice.MixedRuler
