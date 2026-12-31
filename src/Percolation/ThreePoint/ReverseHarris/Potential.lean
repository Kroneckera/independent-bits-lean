/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Percolation.Tools.Analysis.EndpointPrinciple

/-!
# The potential of the reverse Harris inequality

Outline: `GUIDE.md` §7.2.

The potential `Φ(y) = 1 / 2 - 1 / (2 - log (1 - y))` for `y < 1`, `Φ(1) = 1 / 2`
(`reverseHarrisPotential`) is continuous and nondecreasing on `[0, 1]`, satisfies `y ≤ 4 Φ(y)`
(`le_four_mul_reverseHarrisPotential`), and solves the differential equation
`(1 - y) Φ'' = 2 Φ Φ'` (`reverseHarrisPotential_ode`).

* **Scalar step** (`reverseHarris_step`): let `u`, `y`, `D` be affine in `r ∈ [0, 1]`, with
  `0 ≤ y₀ ≤ y₁ ≤ 1`, `u₁ - D₁ ≤ u₀ - D₀` and the local inequality
  `(u₀ - u₁) (1 - y₀) ≤ D₀ (y₁ - y₀)`. Then `-u' (1 - y) ≤ D y'` along the whole segment, and where
  `f = D - u Φ(y) < 0`, `f'' = -2 u' y' Φ' - u y' ^ 2 Φ'' ≤ u y' ^ 2 (2 Φ Φ' / (1 - y) - Φ'') = 0`.
  By the endpoint principle `nonneg_of_deriv2_nonpos_of_neg`, `u Φ(y) ≤ D` passes from `r = 0, 1`
  to every `r`.
-/

@[expose] public section

namespace Percolation

/-! ### The potential -/

/-- The potential `Φ(y) = 1 / 2 - 1 / (2 - log (1 - y))` for `y < 1`, and `Φ(y) = 1 / 2`
otherwise. -/
noncomputable def reverseHarrisPotential (y : ℝ) : ℝ :=
  if y < 1 then 1 / 2 - 1 / (2 - Real.log (1 - y)) else 1 / 2

/-- The derivative `Φ'(y) = 1 / ((1 - y) (2 - log (1 - y)) ^ 2)` of the potential. -/
noncomputable def reverseHarrisPotentialDeriv (y : ℝ) : ℝ :=
  1 / ((1 - y) * (2 - Real.log (1 - y)) ^ 2)

/-- The second derivative `Φ''(y) = -log (1 - y) / ((1 - y) ^ 2 (2 - log (1 - y)) ^ 3)` of the
potential. -/
noncomputable def reverseHarrisPotentialDeriv2 (y : ℝ) : ℝ :=
  -Real.log (1 - y) / ((1 - y) ^ 2 * (2 - Real.log (1 - y)) ^ 3)

/-- `Φ(0) = 0`. -/
@[simp]
theorem reverseHarrisPotential_zero : reverseHarrisPotential 0 = 0 := by
  norm_num [reverseHarrisPotential]

/-- `Φ(1) = 1 / 2`. -/
@[simp]
theorem reverseHarrisPotential_one : reverseHarrisPotential 1 = 1 / 2 := by
  simp [reverseHarrisPotential]

/-- The potential is nonnegative on `[0, ∞)`. -/
theorem reverseHarrisPotential_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ reverseHarrisPotential y := by
  unfold reverseHarrisPotential
  split_ifs with h
  · have hlog : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have : 1 / (2 - Real.log (1 - y)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · norm_num

/-- Derivative of the formula `1 / 2 - 1 / (2 - log (1 - z))` on `[0, 1)`. -/
private theorem hasDerivAt_formula {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    HasDerivAt (fun z => 1 / 2 - 1 / (2 - Real.log (1 - z))) (reverseHarrisPotentialDeriv y) y := by
  have hpos : (0 : ℝ) < 1 - y := by linarith
  have hlog : Real.log (1 - y) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
  have hne : (2 : ℝ) - Real.log (1 - y) ≠ 0 :=
    (by linarith : (0 : ℝ) < 2 - Real.log (1 - y)).ne'
  have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := (hasDerivAt_id' y).const_sub 1
  have h2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y := h1.log hpos.ne'
  have h3 : HasDerivAt (fun z : ℝ => 2 - Real.log (1 - z)) (-(-1 / (1 - y))) y :=
    h2.const_sub 2
  have h4 := (hasDerivAt_const y (1 : ℝ)).div h3 hne
  have h5 := (hasDerivAt_const y (1 / 2 : ℝ)).sub h4
  convert h5 using 1
  unfold reverseHarrisPotentialDeriv
  field_simp
  ring

/-- The potential has derivative `Φ'` on `[0, 1)`. -/
private theorem hasDerivAt_reverseHarrisPotential_of_lt {y : ℝ} (hy₀ : 0 ≤ y)
    (hy₁ : y < 1) :
    HasDerivAt reverseHarrisPotential (reverseHarrisPotentialDeriv y) y := by
  refine (hasDerivAt_formula hy₀ hy₁).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hy₁] with z hz
  simp only [reverseHarrisPotential, Set.mem_Iio.mp hz, ↓reduceIte]

/-- The potential is continuous on `[0, 1]`; at `1` it tends to `1 / 2`. -/
theorem continuousOn_reverseHarrisPotential :
    ContinuousOn reverseHarrisPotential (Set.Icc 0 1) := by
  intro y hy
  rcases hy with ⟨hy₀, hy₁⟩
  rcases hy₁.lt_or_eq with h | rfl
  · exact (hasDerivAt_reverseHarrisPotential_of_lt hy₀ h).continuousAt.continuousWithinAt
  · have hf : Filter.Tendsto (fun z => 1 / 2 - 1 / (2 - Real.log (1 - z)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2)) := by
      have hL : Filter.Tendsto (fun z : ℝ => Real.log (1 - z)) (nhdsWithin 1 (Set.Iio 1))
          Filter.atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h0 : Filter.Tendsto (fun z : ℝ => 1 - z) (nhds 1) (nhds (1 - 1)) :=
            tendsto_const_nhds.sub (continuous_id.tendsto 1)
          rw [sub_self] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [eventually_mem_nhdsWithin] with z hz
          exact sub_pos.2 (Set.mem_Iio.mp hz)
      have hD : Filter.Tendsto (fun z : ℝ => 2 - Real.log (1 - z)) (nhdsWithin 1 (Set.Iio 1))
          Filter.atTop := by
        refine (Filter.tendsto_atTop_add_const_left _ 2
          (Filter.tendsto_neg_atBot_atTop.comp hL)).congr (fun z => ?_)
        simp only [Function.comp_apply, sub_eq_add_neg]
      have hg : Filter.Tendsto (fun z : ℝ => 1 / (2 - Real.log (1 - z)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        simp only [one_div]
        exact tendsto_inv_atTop_zero.comp hD
      have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hg
      simpa using this
    have heq : reverseHarrisPotential =ᶠ[nhdsWithin 1 (Set.Iio 1)]
        fun z => 1 / 2 - 1 / (2 - Real.log (1 - z)) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [reverseHarrisPotential, Set.mem_Iio.mp hz, ↓reduceIte]
    have hcont : ContinuousWithinAt reverseHarrisPotential (Set.Iio 1) 1 := by
      change Filter.Tendsto reverseHarrisPotential (nhdsWithin 1 (Set.Iio 1))
        (nhds (reverseHarrisPotential 1))
      rw [reverseHarrisPotential_one]
      exact hf.congr' heq.symm
    exact (continuousWithinAt_Iio_iff_Iic.1 hcont).mono Set.Icc_subset_Iic_self

/-- The derivative of the potential. -/
theorem hasDerivAt_reverseHarrisPotential {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    HasDerivAt reverseHarrisPotential (reverseHarrisPotentialDeriv y) y :=
  hasDerivAt_reverseHarrisPotential_of_lt hy₀ hy₁

/-- The second derivative of the potential. -/
theorem hasDerivAt_reverseHarrisPotentialDeriv {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    HasDerivAt reverseHarrisPotentialDeriv (reverseHarrisPotentialDeriv2 y) y := by
  have hpos : (0 : ℝ) < 1 - y := by linarith
  have hlog : Real.log (1 - y) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
  have hne : (2 : ℝ) - Real.log (1 - y) ≠ 0 :=
    (by linarith : (0 : ℝ) < 2 - Real.log (1 - y)).ne'
  have hne2 : (1 - y) * (2 - Real.log (1 - y)) ^ 2 ≠ 0 :=
    mul_ne_zero hpos.ne' (pow_ne_zero 2 hne)
  have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) y := (hasDerivAt_id' y).const_sub 1
  have h2 : HasDerivAt (fun z : ℝ => 2 - Real.log (1 - z)) (-(-1 / (1 - y))) y :=
    (h1.log hpos.ne').const_sub 2
  have hd := h1.mul (h2.pow 2)
  have h4 := (hasDerivAt_const y (1 : ℝ)).div hd hne2
  change HasDerivAt (fun z => 1 / ((1 - z) * (2 - Real.log (1 - z)) ^ 2)) _ y
  convert h4 using 1
  unfold reverseHarrisPotentialDeriv2
  norm_num
  field_simp
  ring

/-- The potential is nondecreasing. -/
theorem reverseHarrisPotentialDeriv_nonneg {y : ℝ} (hy₁ : y < 1) :
    0 ≤ reverseHarrisPotentialDeriv y := by
  unfold reverseHarrisPotentialDeriv
  exact div_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))

/-- **The differential equation** `(1 - y) Φ'' = 2 Φ Φ'`. -/
theorem reverseHarrisPotential_ode {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    (1 - y) * reverseHarrisPotentialDeriv2 y =
      2 * reverseHarrisPotential y * reverseHarrisPotentialDeriv y := by
  have hpos : (1 : ℝ) - y ≠ 0 := (by linarith : (0 : ℝ) < 1 - y).ne'
  have hlog : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hne : (2 : ℝ) - Real.log (1 - y) ≠ 0 :=
    (by linarith : (0 : ℝ) < 2 - Real.log (1 - y)).ne'
  unfold reverseHarrisPotentialDeriv2 reverseHarrisPotentialDeriv reverseHarrisPotential
  simp only [hy₁, ↓reduceIte]
  field_simp
  ring

/-- The inequality `4 ≤ (1 + w) (2 - log w)` on `(0, 1]`, by monotonicity of the left side. -/
private theorem four_le_one_add_mul_two_sub_log {w : ℝ} (hw₀ : 0 < w) (hw₁ : w ≤ 1) :
    4 ≤ (1 + w) * (2 - Real.log w) := by
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => (1 + v) * (2 - Real.log v)) (1 - Real.log v - v⁻¹) v := by
    intro v hv
    have hv0 : v ≠ 0 := hv.1.ne'
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 v := (hasDerivAt_id' v).const_add 1
    have h2 : HasDerivAt (fun v : ℝ => 2 - Real.log v) (-v⁻¹) v :=
      (Real.hasDerivAt_log hv0).const_sub 2
    convert h1.mul h2 using 1
    rw [mul_neg, one_mul, add_mul, one_mul, mul_inv_cancel₀ hv0]
    ring
  have hanti : AntitoneOn (fun v : ℝ => (1 + v) * (2 - Real.log v)) (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · intro v hv
      exact ((continuousAt_const.add continuousAt_id).mul
        (continuousAt_const.sub (Real.continuousAt_log hv.1.ne'))).continuousWithinAt
    · intro v hv
      rw [interior_Ioc] at hv
      exact (hderiv v hv).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ioc] at hv
      rw [(hderiv v hv).deriv]
      have := Real.one_sub_inv_le_log_of_pos hv.1
      linarith
  calc (4 : ℝ) = (fun v : ℝ => (1 + v) * (2 - Real.log v)) 1 := by norm_num
    _ ≤ (fun v : ℝ => (1 + v) * (2 - Real.log v)) w :=
      hanti ⟨hw₀, hw₁⟩ ⟨zero_lt_one, le_rfl⟩ hw₁

/-- `y ≤ 4 Φ(y)` on `[0, 1]`, from `1 - e^{-s} ≤ 2 s / (2 + s)` for `s ≥ 0`. -/
theorem le_four_mul_reverseHarrisPotential {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    y ≤ 4 * reverseHarrisPotential y := by
  rcases hy₁.lt_or_eq with h | rfl
  · have key := four_le_one_add_mul_two_sub_log (w := 1 - y) (by linarith) (by linarith)
    have hc : (0 : ℝ) < 2 - Real.log (1 - y) := by
      have := Real.log_nonpos (show (0 : ℝ) ≤ 1 - y by linarith) (show 1 - y ≤ 1 by linarith)
      linarith
    have key' : 4 ≤ (2 - y) * (2 - Real.log (1 - y)) := by
      rw [show (2 : ℝ) - y = 1 + (1 - y) by ring]
      exact key
    have h4 : 4 / (2 - Real.log (1 - y)) ≤ 2 - y := by
      rw [div_le_iff₀ hc]
      exact key'
    unfold reverseHarrisPotential
    simp only [h, ↓reduceIte]
    have e : 4 * (1 / 2 - 1 / (2 - Real.log (1 - y))) = 2 - 4 / (2 - Real.log (1 - y)) := by
      ring
    rw [e]
    linarith
  · rw [reverseHarrisPotential_one]
    norm_num

/-! ### The scalar step -/

/-- The potential composed with the affine map `s ↦ (1 - s) y₀ + s y₁` on `[0, 1)`. -/
private theorem hasDerivAt_potential_affine {y₀ y₁ t : ℝ} (h₀ : 0 ≤ (1 - t) * y₀ + t * y₁)
    (h₁ : (1 - t) * y₀ + t * y₁ < 1) :
    HasDerivAt (fun s : ℝ => reverseHarrisPotential ((1 - s) * y₀ + s * y₁))
      (reverseHarrisPotentialDeriv ((1 - t) * y₀ + t * y₁) * (y₁ - y₀)) t :=
  have h₃ := HasDerivAt.comp (x := t) (hasDerivAt_reverseHarrisPotential h₀ h₁)
    (hasDerivAt_affineSegment y₀ y₁ t)
  h₃

/-- The derivative of `Φ'` composed with the affine map `s ↦ (1 - s) y₀ + s y₁`. -/
private theorem hasDerivAt_potentialDeriv_affine {y₀ y₁ t : ℝ}
    (h₀ : 0 ≤ (1 - t) * y₀ + t * y₁) (h₁ : (1 - t) * y₀ + t * y₁ < 1) :
    HasDerivAt (fun s : ℝ => reverseHarrisPotentialDeriv ((1 - s) * y₀ + s * y₁))
      (reverseHarrisPotentialDeriv2 ((1 - t) * y₀ + t * y₁) * (y₁ - y₀)) t :=
  have h₃ := HasDerivAt.comp (x := t) (hasDerivAt_reverseHarrisPotentialDeriv h₀ h₁)
    (hasDerivAt_affineSegment y₀ y₁ t)
  h₃

/-- The affine map `s ↦ (1 - s) y₀ + s y₁` maps `[0, 1]` into `[0, 1]`. -/
private theorem affine_mem_Icc {y₀ y₁ t : ℝ} (h₀ : 0 ≤ y₀) (h₁ : y₀ ≤ 1) (hy : y₀ ≤ y₁)
    (hy₁ : y₁ ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * y₀ + t * y₁ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ht₀, ht₁⟩ := ht
  refine ⟨add_nonneg (mul_nonneg (by linarith) h₀) (mul_nonneg ht₀ (by linarith)), ?_⟩
  have a := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 1 - t by linarith)
  have b := mul_le_mul_of_nonneg_left hy₁ ht₀
  linarith

/-- The affine map `s ↦ (1 - s) y₀ + s y₁` is below `1` on `(0, 1)` when `y₀ < 1`. -/
private theorem affine_lt_one {y₀ y₁ t : ℝ} (h₀ : y₀ < 1) (h₁ : y₁ ≤ 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (1 - t) * y₀ + t * y₁ < 1 := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have a := mul_lt_mul_of_pos_left h₀ (show (0 : ℝ) < 1 - t by linarith)
  have b := mul_le_mul_of_nonneg_left h₁ ht₀.le
  linarith

/-- The local inequality at the far endpoint: `(u₀ - u₁) (1 - y₁) ≤ D₁ (y₁ - y₀)`. -/
private theorem reverseHarris_endpoint_one {u₀ u₁ y₀ y₁ D₀ D₁ : ℝ} (hy₀' : y₀ < 1)
    (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ 1) (ho : u₁ - D₁ ≤ u₀ - D₀)
    (hloc : (u₀ - u₁) * (1 - y₀) ≤ D₀ * (y₁ - y₀)) :
    (u₀ - u₁) * (1 - y₁) ≤ D₁ * (y₁ - y₀) := by
  have hA : D₀ * (1 - y₁) ≤ D₁ * (1 - y₀) := by
    nlinarith [mul_le_mul_of_nonneg_left ho (show (0 : ℝ) ≤ 1 - y₀ by linarith)]
  have h1 : (1 - y₀) * ((u₀ - u₁) * (1 - y₁)) ≤ (1 - y₀) * (D₁ * (y₁ - y₀)) := by
    nlinarith [mul_le_mul_of_nonneg_right hloc (show (0 : ℝ) ≤ 1 - y₁ by linarith),
      mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ y₁ - y₀ by linarith)]
  exact le_of_mul_le_mul_left h1 (by linarith)

/-- The affine inequality `-(u₁ - u₀) (1 - y_r) ≤ D_r (y₁ - y₀)` on `[0, 1]`, from its two ends. -/
private theorem reverseHarris_slope_le {u₀ u₁ y₀ y₁ D₀ D₁ r : ℝ} (hy₀' : y₀ < 1)
    (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ 1) (ho : u₁ - D₁ ≤ u₀ - D₀)
    (hloc : (u₀ - u₁) * (1 - y₀) ≤ D₀ * (y₁ - y₀)) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    -(u₁ - u₀) * (1 - ((1 - r) * y₀ + r * y₁)) ≤ ((1 - r) * D₀ + r * D₁) * (y₁ - y₀) := by
  have e0 : 0 ≤ D₀ * (y₁ - y₀) + (u₁ - u₀) * (1 - y₀) := by linarith
  have e1 : 0 ≤ D₁ * (y₁ - y₀) + (u₁ - u₀) * (1 - y₁) := by
    linarith [reverseHarris_endpoint_one hy₀' hy hy₁ ho hloc]
  have h := add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 - r by linarith) e0) (mul_nonneg hr₀ e1)
  have key : ((1 - r) * D₀ + r * D₁) * (y₁ - y₀) + (u₁ - u₀) * (1 - ((1 - r) * y₀ + r * y₁)) =
      (1 - r) * (D₀ * (y₁ - y₀) + (u₁ - u₀) * (1 - y₀)) +
        r * (D₁ * (y₁ - y₀) + (u₁ - u₀) * (1 - y₁)) := by ring
  linarith

/-- The second-order step: where `D < u Φ(y)`, the concavity of `f = D - u Φ(y)` is nonpositive. -/
private theorem reverseHarris_second_nonpos {u du y dy D P P1 P2 : ℝ} (hy : y < 1)
    (hdy : 0 ≤ dy) (hP1 : 0 ≤ P1) (hode : (1 - y) * P2 = 2 * P * P1)
    (hA : -du * (1 - y) ≤ D * dy) (hneg : D < u * P) :
    -2 * du * P1 * dy - u * P2 * dy ^ 2 ≤ 0 := by
  have h1y : 0 < 1 - y := by linarith
  have k1 : 2 * P1 * dy * (-du * (1 - y)) ≤ 2 * P1 * dy * (D * dy) :=
    mul_le_mul_of_nonneg_left hA (mul_nonneg (mul_nonneg (by norm_num) hP1) hdy)
  have k2 : 2 * P1 * dy ^ 2 * D ≤ 2 * P1 * dy ^ 2 * (u * P) :=
    mul_le_mul_of_nonneg_left hneg.le (mul_nonneg (mul_nonneg (by norm_num) hP1) (sq_nonneg dy))
  have k3 : (1 - y) * (u * P2 * dy ^ 2) = 2 * u * P * P1 * dy ^ 2 := by
    have e : (1 - y) * (u * P2 * dy ^ 2) = u * dy ^ 2 * ((1 - y) * P2) := by ring
    rw [e, hode]
    ring
  have key : (1 - y) * (-2 * du * P1 * dy - u * P2 * dy ^ 2) ≤ 0 := by
    nlinarith [k1, k2, k3]
  by_contra hc
  push Not at hc
  have := mul_pos h1y hc
  linarith

/-- **The scalar step.** Let `u`, `y`, `D` be affine in `r ∈ [0, 1]`, with `0 ≤ y₀ ≤ y₁ ≤ 1`,
`u₁ - D₁ ≤ u₀ - D₀`, and the local inequality `(u₀ - u₁) (1 - y₀) ≤ D₀ (y₁ - y₀)`.
If `u Φ(y) ≤ D` at `r = 0` and `r = 1`, it holds for every `r ∈ [0, 1]`. -/
theorem reverseHarris_step {r u₀ u₁ y₀ y₁ D₀ D₁ : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hy₀ : 0 ≤ y₀) (hy : y₀ ≤ y₁) (hy₁ : y₁ ≤ 1) (ho : u₁ - D₁ ≤ u₀ - D₀)
    (hloc : (u₀ - u₁) * (1 - y₀) ≤ D₀ * (y₁ - y₀))
    (h₀ : u₀ * reverseHarrisPotential y₀ ≤ D₀) (h₁ : u₁ * reverseHarrisPotential y₁ ≤ D₁) :
    ((1 - r) * u₀ + r * u₁) * reverseHarrisPotential ((1 - r) * y₀ + r * y₁) ≤
      (1 - r) * D₀ + r * D₁ := by
  rcases lt_or_eq_of_le (hy.trans hy₁) with hlt | heq
  · have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - t) * D₀ + t * D₁ -
        ((1 - t) * u₀ + t * u₁) * reverseHarrisPotential ((1 - t) * y₀ + t * y₁) := by
      refine nonneg_of_deriv2_nonpos_of_neg
        (f := fun t : ℝ => (1 - t) * D₀ + t * D₁ -
          ((1 - t) * u₀ + t * u₁) * reverseHarrisPotential ((1 - t) * y₀ + t * y₁))
        (f' := fun t : ℝ => (D₁ - D₀) - (u₁ - u₀) * reverseHarrisPotential ((1 - t) * y₀ + t * y₁) -
          ((1 - t) * u₀ + t * u₁) * reverseHarrisPotentialDeriv ((1 - t) * y₀ + t * y₁) * (y₁ - y₀))
        (f'' := fun t : ℝ => -2 * (u₁ - u₀) * reverseHarrisPotentialDeriv ((1 - t) * y₀ + t * y₁)
          * (y₁ - y₀) - ((1 - t) * u₀ + t * u₁) *
            reverseHarrisPotentialDeriv2 ((1 - t) * y₀ + t * y₁) * (y₁ - y₀) ^ 2)
        ?_ ?_ ?_ ?_ ?_ ?_
      · have hyc : ContinuousOn (fun t : ℝ => (1 - t) * y₀ + t * y₁) (Set.Icc 0 1) := by
          fun_prop
        have hmaps : Set.MapsTo (fun t : ℝ => (1 - t) * y₀ + t * y₁)
            (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht => affine_mem_Icc hy₀ hlt.le hy hy₁ ht
        have hΦc := continuousOn_reverseHarrisPotential.comp hyc hmaps
        exact (ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop) hΦc))
      · intro t ht
        have hmem := affine_mem_Icc hy₀ hlt.le hy hy₁ (Set.Ioo_subset_Icc_self ht)
        have hΦd := hasDerivAt_potential_affine hmem.1 (affine_lt_one hlt hy₁ ht)
        have hD := hasDerivAt_affineSegment D₀ D₁ t
        have hU := hasDerivAt_affineSegment u₀ u₁ t
        exact (hD.sub (hU.mul hΦd)).congr_deriv (by ring)
      · intro t ht
        have hmem := affine_mem_Icc hy₀ hlt.le hy hy₁ (Set.Ioo_subset_Icc_self ht)
        have hΦd := hasDerivAt_potential_affine hmem.1 (affine_lt_one hlt hy₁ ht)
        have hΦ2 := hasDerivAt_potentialDeriv_affine hmem.1 (affine_lt_one hlt hy₁ ht)
        have hU := hasDerivAt_affineSegment u₀ u₁ t
        exact (((hasDerivAt_const t (D₁ - D₀)).sub (hΦd.const_mul (u₁ - u₀))).sub
          ((hU.mul hΦ2).mul_const (y₁ - y₀))).congr_deriv (by ring)
      · intro t ht hneg
        have hmem := affine_mem_Icc hy₀ hlt.le hy hy₁ (Set.Ioo_subset_Icc_self ht)
        have hlt' := affine_lt_one hlt hy₁ ht
        have hneg' : (1 - t) * D₀ + t * D₁ <
            ((1 - t) * u₀ + t * u₁) * reverseHarrisPotential ((1 - t) * y₀ + t * y₁) := by
          linarith
        have := reverseHarris_second_nonpos hlt' (show (0 : ℝ) ≤ y₁ - y₀ by linarith)
          (reverseHarrisPotentialDeriv_nonneg hlt') (reverseHarrisPotential_ode hmem.1 hlt')
          (reverseHarris_slope_le hlt hy hy₁ ho hloc ht.1.le ht.2.le) hneg'
        linarith
      · simp only [sub_zero, one_mul, zero_mul, add_zero]
        linarith
      · simp only [sub_self, zero_mul, one_mul, zero_add]
        linarith
    have hfin := hF r ⟨hr₀, hr₁⟩
    linarith
  · have hy₁e : y₁ = 1 := by linarith
    subst heq
    subst hy₁e
    have e : (1 - r) * (1:ℝ) + r * 1 = 1 := by ring
    rw [e, reverseHarrisPotential_one] at *
    have hr' : (0 : ℝ) ≤ 1 - r := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h₀ hr', mul_le_mul_of_nonneg_left h₁ hr₀]

end Percolation
