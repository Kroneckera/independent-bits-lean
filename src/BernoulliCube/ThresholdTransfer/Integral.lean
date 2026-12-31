/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A scalar integral for the transfer of variance bounds

The quadratic in the positive part of `y - 3u/2` decreases up to `5u/2`, then increases.
When the true value is only bounded above by `y`, replace the quadratic by its minimum on
that half-line. Integrating the resulting lower bound with weight `1/u` detects the square
of the positive part of `y`. See `GUIDE.md` §17.
-/

@[expose] public section

open MeasureTheory

namespace BernoulliCube.ThresholdTransfer

/-- The quadratic lower bound divided by the level `u`, with cutoff `l`. -/
noncomputable def kernel (y l u : ℝ) : ℝ :=
  if u < min l (2 * y / 5) then -u
  else (max (y - 3 * u / 2) 0 ^ 2 - 2 * u * max (y - 3 * u / 2) 0) / u

/-- The map `V ↦ V ^ 2 - 2 u V` is antitone on `(-∞, u]`, in the form used below. -/
private theorem quad_antitone {a b u : ℝ} (hab : a ≤ b) (hbu : b ≤ u) :
    b ^ 2 - 2 * u * b ≤ a ^ 2 - 2 * u * a := by
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (show (0 : ℝ) ≤ 2 * u - a - b by linarith)]

/-- A lower bound when the argument is at most `y` below the cutoff and equal to `y` above it. -/
theorem kernel_le {u y y' l : ℝ} (hu : 0 < u) (hle : y' ≤ y) (heq : l ≤ u → y' = y) :
    kernel y l u ≤ (max (y' - 3 * u / 2) 0 ^ 2 - 2 * u * max (y' - 3 * u / 2) 0) / u := by
  unfold kernel
  split_ifs with h
  · rw [le_div_iff₀ hu]
    nlinarith [sq_nonneg (max (y' - 3 * u / 2) 0 - u)]
  · rcases le_or_gt l u with hl | hl
    · rw [heq hl]
    · have h5 : 2 * y / 5 ≤ u := by
        rcases min_le_iff.1 (not_lt.1 h) with h' | h'
        · exact absurd h' (not_le.2 hl)
        · exact h'
      have hV : max (y' - 3 * u / 2) 0 ≤ max (y - 3 * u / 2) 0 :=
        max_le_max (by linarith) le_rfl
      have hV' : max (y - 3 * u / 2) 0 ≤ u := max_le (by linarith) hu.le
      exact (div_le_div_iff_of_pos_right hu).2 (quad_antitone hV hV')

private theorem log_tangent {z : ℝ} (hz : 0 < z) :
    (81 / 8 : ℝ) * (1 / 49 - z ^ 2) ≤
      Real.log (2 / (3 * z)) - 13 / 6 + 5 * z - 25 / 8 * z ^ 2 := by
  have hlog : Real.log (2 / (3 * z)) = Real.log (14 / 3) - Real.log (7 * z) := by
    rw [← Real.log_div (by norm_num : (14 / 3 : ℝ) ≠ 0) (by positivity : 7 * z ≠ 0)]
    congr 1
    field_simp
    norm_num
  have h7z : Real.log (7 * z) ≤ 7 * z - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h14 : Real.log (14 / 3) = 2 * Real.log 2 + Real.log (7 / 6) := by
    rw [show (14 / 3 : ℝ) = 2 ^ 2 * (7 / 6) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h76 : 1 / 7 ≤ Real.log (7 / 6) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (7 / 6)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    have h' : ((7 : ℝ) / 6)⁻¹ - 1 = -(1 / 7) := by norm_num
    linarith
  have h2 := Real.log_two_gt_d9
  rw [hlog]
  nlinarith [sq_nonneg (z - 1 / 7), h7z, h14, h76, h2]

private theorem integral_low {y l m : ℝ} (hm : m = min l (2 * y / 5)) (hm0 : 0 < m) :
    IntervalIntegrable (kernel y l) volume 0 m ∧
      (∫ u in (0 : ℝ)..m, kernel y l u) = -(m ^ 2) / 2 := by
  have hk : ∀ u ∈ Set.Ioo 0 m, kernel y l u = -u := by
    intro u hu
    have hlt : u < min l (2 * y / 5) := by rw [← hm]; exact hu.2
    unfold kernel
    simp only [hlt, ↓reduceIte]
  have hcongr : Set.EqOn (fun u : ℝ => -u) (kernel y l) (Set.uIoo 0 m) := by
    intro u hu
    rw [Set.uIoo_of_le hm0.le] at hu
    exact (hk u hu).symm
  have hI : IntervalIntegrable (kernel y l) volume 0 m :=
    (continuous_neg.intervalIntegrable 0 m).congr_uIoo hcongr
  refine ⟨hI, ?_⟩
  have hint : (∫ u in (0 : ℝ)..m, kernel y l u) = ∫ u in (0 : ℝ)..m, -u := by
    refine intervalIntegral.integral_congr_Ioo_of_le hm0.le ?_
    intro u hu
    exact hk u hu
  rw [hint, intervalIntegral.integral_neg, integral_id]
  ring

private theorem integral_middle {y l m : ℝ} (hm : m = min l (2 * y / 5)) (hm0 : 0 < m) :
    IntervalIntegrable (kernel y l) volume m (2 * y / 3) ∧
      (∫ u in m..(2 * y / 3), kernel y l u) =
        (y ^ 2 * Real.log (2 * y / 3) - 5 * y * (2 * y / 3) + 21 / 8 * (2 * y / 3) ^ 2) -
        (y ^ 2 * Real.log m - 5 * y * m + 21 / 8 * m ^ 2) := by
  have hm5 : m ≤ 2 * y / 5 := by rw [hm]; exact min_le_right _ _
  have hy : 0 < y := by linarith
  have hm23 : m ≤ 2 * y / 3 := by linarith
  have hmid : ∀ u ∈ Set.Ioo m (2 * y / 3),
      kernel y l u = y ^ 2 / u - 5 * y + 21 / 4 * u := by
    intro u hu
    have hu0 : u ≠ 0 := (lt_trans hm0 hu.1).ne'
    have hlt : ¬ u < min l (2 * y / 5) := by rw [← hm]; exact not_lt.2 hu.1.le
    unfold kernel
    simp only [hlt, ↓reduceIte]
    rw [max_eq_left (by linarith [hu.2] : 0 ≤ y - 3 * u / 2)]
    field_simp
    ring
  have hcont : ContinuousOn (fun u => y ^ 2 / u - 5 * y + 21 / 4 * u)
      (Set.uIcc m (2 * y / 3)) := by
    refine ContinuousOn.add (ContinuousOn.sub (continuousOn_const.div continuousOn_id ?_)
      continuousOn_const) (continuousOn_const.mul continuousOn_id)
    intro u hu
    rw [Set.uIcc_of_le hm23] at hu
    exact (lt_of_lt_of_le hm0 hu.1).ne'
  have hI : IntervalIntegrable (kernel y l) volume m (2 * y / 3) := by
    refine IntervalIntegrable.congr_uIoo hcont.intervalIntegrable ?_
    intro u hu
    rw [Set.uIoo_of_le hm23] at hu
    exact (hmid u hu).symm
  refine ⟨hI, ?_⟩
  have hcongr : Set.EqOn (kernel y l) (fun u => y ^ 2 / u - 5 * y + 21 / 4 * u)
      (Set.Ioo m (2 * y / 3)) := by
    intro u hu
    exact hmid u hu
  have hderiv : ∀ x ∈ Set.uIcc m (2 * y / 3), HasDerivAt
      (fun u => y ^ 2 * Real.log u - 5 * y * u + 21 / 8 * u ^ 2)
      (y ^ 2 / x - 5 * y + 21 / 4 * x) x := by
    intro x hx
    rw [Set.uIcc_of_le hm23] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hm0 hx.1).ne'
    have h1 := (((Real.hasDerivAt_log hx0).const_mul (y ^ 2)).sub
      ((hasDerivAt_id' x).const_mul (5 * y))).add ((hasDerivAt_pow 2 x).const_mul (21 / 8))
    convert h1 using 1
    norm_num
    field_simp
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hm23 hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]

private theorem integral_high {y l a R : ℝ} (ha : 0 ≤ a) (hy : 2 * y / 3 ≤ a) (hR : a ≤ R) :
    IntervalIntegrable (kernel y l) volume a R ∧ (∫ u in a..R, kernel y l u) = 0 := by
  have hk : ∀ u, 0 ≤ u → 2 * y / 3 ≤ u → kernel y l u = 0 := by
    intro u hu0 hu
    unfold kernel
    split_ifs with h
    · have h1 : min l (2 * y / 5) ≤ 2 * y / 5 := min_le_right _ _
      linarith
    · rw [max_eq_right (by linarith : y - 3 * u / 2 ≤ 0)]
      simp
  have hcongr : Set.EqOn (kernel y l) (fun _ => (0 : ℝ)) (Set.Ioo a R) := by
    intro u hu
    exact hk u (ha.trans hu.1.le) (hy.trans hu.1.le)
  have hI : IntervalIntegrable (kernel y l) volume a R :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo (by
      rw [Set.uIoo_of_le hR]
      exact hcongr.symm)
  refine ⟨hI, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hR hcongr, intervalIntegral.integral_zero]

private theorem integral_bound {y l m : ℝ} (hy : 0 < y) (hm : 0 < m) (hml : m ≤ l) :
    (81 / 8 : ℝ) * (y ^ 2 / 49 - l ^ 2) ≤ -(m ^ 2) / 2 +
      ((y ^ 2 * Real.log (2 * y / 3) - 5 * y * (2 * y / 3) + 21 / 8 * (2 * y / 3) ^ 2) -
        (y ^ 2 * Real.log m - 5 * y * m + 21 / 8 * m ^ 2)) := by
  have hm' : m ≠ 0 := hm.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have hT := log_tangent (div_pos hm hy)
  have hlog : Real.log (2 / (3 * (m / y))) = Real.log (2 * y / 3) - Real.log m := by
    rw [← Real.log_div (show (2 * y / 3 : ℝ) ≠ 0 by positivity) hm']
    congr 1
    field_simp
  have hpoly : -(m ^ 2) / 2 + ((y ^ 2 * Real.log (2 * y / 3) - 5 * y * (2 * y / 3) +
      21 / 8 * (2 * y / 3) ^ 2) - (y ^ 2 * Real.log m - 5 * y * m + 21 / 8 * m ^ 2)) =
      y ^ 2 * (Real.log (2 / (3 * (m / y))) - 13 / 6 + 5 * (m / y) - 25 / 8 * (m / y) ^ 2) := by
    rw [hlog]
    field_simp
    ring
  have hm2l : m ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hm.le hml 2
  have key : (81 / 8 : ℝ) * (y ^ 2 / 49 - l ^ 2) ≤
      y ^ 2 * (Real.log (2 / (3 * (m / y))) - 13 / 6 + 5 * (m / y) - 25 / 8 * (m / y) ^ 2) := by
    calc (81 / 8 : ℝ) * (y ^ 2 / 49 - l ^ 2) ≤ (81 / 8 : ℝ) * (y ^ 2 / 49 - m ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ = y ^ 2 * ((81 / 8 : ℝ) * (1 / 49 - (m / y) ^ 2)) := by
          field_simp
      _ ≤ y ^ 2 * (Real.log (2 / (3 * (m / y))) - 13 / 6 + 5 * (m / y) - 25 / 8 * (m / y) ^ 2) :=
          mul_le_mul_of_nonneg_left hT (sq_nonneg y)
  linarith [key, hpoly]

/-- The integrated comparison, including the case `y ≤ 0` where the integrand vanishes. -/
theorem integral_kernel {y l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R) (hyR : 2 * y / 3 ≤ R) :
    IntervalIntegrable (kernel y l) volume 0 R ∧
      (81 / 8 : ℝ) * (max y 0 ^ 2 / 49 - l ^ 2) ≤ ∫ u in 0..R, kernel y l u := by
  rcases le_or_gt y 0 with hy | hy
  · obtain ⟨hi, he⟩ := integral_high (l := l) le_rfl (show 2 * y / 3 ≤ 0 by linarith) hR
    refine ⟨hi, ?_⟩
    rw [he, max_eq_right hy, zero_pow two_ne_zero, zero_div, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (sq_nonneg _))
  · let m := min l (2 * y / 5)
    have hm : 0 < m := lt_min hl (by positivity)
    obtain ⟨h₁, e₁⟩ := integral_low (y := y) (l := l) rfl hm
    obtain ⟨h₂, e₂⟩ := integral_middle (y := y) (l := l) rfl hm
    obtain ⟨h₃, e₃⟩ := integral_high (y := y) (l := l) (by positivity) le_rfl hyR
    refine ⟨h₁.trans (h₂.trans h₃), ?_⟩
    rw [max_eq_left hy.le, ← intervalIntegral.integral_add_adjacent_intervals h₁ (h₂.trans h₃),
      ← intervalIntegral.integral_add_adjacent_intervals h₂ h₃, e₁, e₂, e₃, add_zero]
    exact integral_bound hy hm (min_le_left _ _)

end BernoulliCube.ThresholdTransfer
