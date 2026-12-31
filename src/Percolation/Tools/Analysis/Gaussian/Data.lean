/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Percolation.Tools.Analysis.Gaussian.Moments

/-!
# Amplitude and phase of an oscillatory Gaussian integral

Outline: `GUIDE.md` §12.14a.

The Gaussian expansion treats the integrals `∫ A (s, θ) exp (-n φ (s, θ)) dθ` over a neighbourhood
of `θ = 0`, where `φ (s, ·)` has a critical point at `0` with the nondegenerate quadratic part
`Q (s) / 2`. This file collects the hypotheses and the numbers in which the error is expressed.

* `Percolation.Expansion.GaussianData`: a holomorphic amplitude and phase with explicit bounds.
* `Percolation.Expansion.GaussianData.scale`, `Percolation.Expansion.GaussianData.radius`: the sum
  of the reciprocal parameters, and a radius for the Cauchy estimates.
* `Percolation.Expansion.gaussianWeight`: the Gaussian factor `exp (-Q (s) [u, u] / 2)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Uniformity

namespace Percolation.Expansion

variable {m : ℕ}

/-- An amplitude `A` and a phase `φ`, holomorphic on `ball s₀ r_s × ball 0 r_θ`, with a quadratic
form `Q s` that approximates `2 φ (s, ·)` to third order at `0`, and the bounds of the expansion. -/
structure GaussianData (m : ℕ) (s₀ : Fin m → ℂ) (r_s r_θ : ℝ) where
  /-- The amplitude `A (s, θ)`. -/
  A : (Fin m → ℂ) × (Fin m → ℂ) → ℂ
  /-- The phase `φ (s, θ)`. -/
  φ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ
  /-- The second derivative `Q s [u, v]` of the phase at `θ = 0`. -/
  Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ
  /-- The bound of `‖A (s, θ)‖`. -/
  mA : ℝ
  /-- The bound of `‖φ (s, θ) - Q s [θ, θ] / 2‖ / ‖θ‖ ^ 3`. -/
  mφ : ℝ
  /-- The lower bound of `Re (Q s [u, u])` on real unit vectors `u`. -/
  cQ : ℝ
  /-- The upper bound of `‖Q s [u, u]‖` on real unit vectors `u`. -/
  CQ : ℝ
  /-- The lower bound of `Re φ (s, θ) / |θ| ^ 2` for real `s` and real `θ` with `|θ| ≤ δ`. -/
  cφ : ℝ
  /-- The radius of the domain of integration. -/
  δ : ℝ
  /-- The lower bound of `Re A (s, 0)` for real `s`. -/
  aMin : ℝ
  hr_s : 0 < r_s
  hr_θ : 0 < r_θ
  hMA : 1 ≤ mA
  hMφ : 1 ≤ mφ
  hcQ : 0 < cQ
  hCQ : cQ ≤ CQ
  hcφ : 0 < cφ
  hδ : 0 < δ
  hδr : δ < r_θ / 2
  ha_min : 0 < aMin
  hA_smooth : ContDiffOn ℂ ⊤ A (ball s₀ r_s ×ˢ ball 0 r_θ)
  hφ_smooth : ContDiffOn ℂ ⊤ φ (ball s₀ r_s ×ˢ ball 0 r_θ)
  hQ_smooth : ∀ u v : Fin m → ℂ, ContDiffOn ℂ ⊤ (fun s => Q s u v) (ball s₀ r_s)
  hQ_smul : ∀ s (w : ℂ) u, Q s (w • u) (w • u) = w ^ 2 * Q s u u
  hQ_neg : ∀ s u, Q s (-u) (-u) = Q s u u := fun s u => by simpa using hQ_smul s (-1) u
  hA_bound : ∀ s ∈ ball s₀ r_s, ∀ θ ∈ ball 0 r_θ, ‖A (s, θ)‖ ≤ mA
  hφ_cubic : ∀ s ∈ ball s₀ r_s, ∀ θ ∈ ball 0 r_θ,
    ‖φ (s, θ) - (1 / 2 : ℂ) * Q s θ θ‖ ≤ mφ * ‖θ‖ ^ 3
  hQ_re : ∀ s ∈ ball s₀ r_s, ∀ u : Fin m → ℝ,
    cQ * euclidSq u ≤ (Q s (fun i => (u i : ℂ)) (fun i => (u i : ℂ))).re
  hQ_bound : ∀ s ∈ ball s₀ r_s, ∀ u : Fin m → ℝ,
    ‖Q s (fun i => (u i : ℂ)) (fun i => (u i : ℂ))‖ ≤ CQ * euclidSq u
  hreal_A0 : ∀ sr : Fin m → ℝ, (fun i => (sr i : ℂ)) ∈ ball s₀ r_s →
    (A (fun i => (sr i : ℂ), 0)).im = 0 ∧ aMin ≤ (A (fun i => (sr i : ℂ), 0)).re
  hreal_Q : ∀ sr : Fin m → ℝ, (fun i => (sr i : ℂ)) ∈ ball s₀ r_s → ∀ u : Fin m → ℝ,
    (Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ)) (fun i => (u i : ℂ))).im = 0
  hreal_conj : ∀ sr : Fin m → ℝ, (fun i => (sr i : ℂ)) ∈ ball s₀ r_s → ∀ θ : Fin m → ℝ,
    ‖(fun i => (θ i : ℂ))‖ < r_θ →
      A (fun i => (sr i : ℂ), fun i => (-(θ i) : ℂ)) =
        star (A (fun i => (sr i : ℂ), fun i => (θ i : ℂ))) ∧
      φ (fun i => (sr i : ℂ), fun i => (-(θ i) : ℂ)) =
        star (φ (fun i => (sr i : ℂ), fun i => (θ i : ℂ)))
  hreal_phase : ∀ sr : Fin m → ℝ, (fun i => (sr i : ℂ)) ∈ ball s₀ r_s → ∀ θ : Fin m → ℝ,
    euclidSq θ ≤ δ ^ 2 → cφ * euclidSq θ ≤ (φ (fun i => (sr i : ℂ), fun i => (θ i : ℂ))).re

/-- The Gaussian factor `exp (-Q (s) [u, u] / 2)`. -/
noncomputable def gaussianWeight (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ)
    (s : Fin m → ℂ) (u : Fin m → ℝ) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) * Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ))

namespace GaussianData

variable {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-! ### The numerical parameters -/

/-- The bound of the amplitude is positive. -/
theorem mA_pos : 0 < D.mA := zero_lt_one.trans_le D.hMA

/-- The bound of the cubic remainder is positive. -/
theorem mφ_pos : 0 < D.mφ := zero_lt_one.trans_le D.hMφ

/-- The sum of the reciprocals of the parameters that do not involve real `θ`, plus `1`. -/
noncomputable def scale₁ : ℝ := 1 / D.cQ + 1 / D.δ + 1 / r_θ + 1

/-- The sum of the reciprocals of all small parameters, plus `1`. -/
noncomputable def scale : ℝ := 1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / r_θ + 1

/-- The number `scale₁` dominates `1 / cQ + 1`. -/
theorem inv_cQ_add_one_le_scale₁ : 1 / D.cQ + 1 ≤ D.scale₁ := by
  have h1 := one_div_pos.2 D.hδ
  have h2 := one_div_pos.2 D.hr_θ
  unfold scale₁
  linarith

/-- The number `scale₁` is at least `1`. -/
theorem one_le_scale₁ : 1 ≤ D.scale₁ := by
  linarith [D.inv_cQ_add_one_le_scale₁, one_div_pos.2 D.hcQ]

/-- The number `scale` dominates `scale₁`. -/
theorem scale₁_le_scale : D.scale₁ ≤ D.scale := by
  have h := one_div_pos.2 D.hcφ
  unfold scale₁ scale
  linarith

/-- The number `scale` is at least `1`. -/
theorem one_le_scale : 1 ≤ D.scale := D.one_le_scale₁.trans D.scale₁_le_scale

/-- The number `scale` dominates `1 / cφ + 1`. -/
theorem inv_cφ_add_one_le_scale : 1 / D.cφ + 1 ≤ D.scale := by
  have h1 := one_div_pos.2 D.hδ
  have h2 := one_div_pos.2 D.hr_θ
  have h3 := one_div_pos.2 D.hcQ
  unfold scale
  linarith

/-- The radius for the Cauchy estimates in the variable `w = n ^ (-1 / 2)`: on `|w| |u| ≤ radius`
the cubic remainder of the phase is absorbed by the quadratic part. -/
noncomputable def radius : ℝ := min (D.δ / 2) (D.cQ / (8 * D.mφ))

/-- The radius for the Cauchy estimates is positive. -/
theorem radius_pos : 0 < D.radius :=
  lt_min (half_pos D.hδ) (div_pos D.hcQ (mul_pos (by norm_num) D.mφ_pos))

/-- The radius for the Cauchy estimates is at most `δ / 2`. -/
theorem radius_le_half : D.radius ≤ D.δ / 2 := min_le_left _ _

/-- The radius for the Cauchy estimates is less than the radius `r_θ` of the domain. -/
theorem radius_lt : D.radius < r_θ := by
  linarith [D.radius_le_half, D.hδr, D.hδ, D.hr_θ]

/-- On the disc of radius `radius` the cubic remainder is at most `cQ / 8`. -/
theorem mφ_mul_radius_le : D.mφ * D.radius ≤ D.cQ / 8 := by
  have h : D.radius ≤ D.cQ / (8 * D.mφ) := min_le_right _ _
  rw [le_div_iff₀ (mul_pos (by norm_num) D.mφ_pos)] at h
  linarith

/-- The reciprocal of `radius` is controlled by `scale₁`. -/
theorem one_div_radius_le : 1 / D.radius ≤ 8 * D.mφ * D.scale₁ := by
  have hφ := D.hMφ
  have hQ := one_div_pos.2 D.hcQ
  have hδ := one_div_pos.2 D.hδ
  have hθ := one_div_pos.2 D.hr_θ
  have hS : 1 / D.cQ + 1 / D.δ ≤ D.scale₁ := by
    unfold scale₁
    linarith
  have h1 : 1 / (D.δ / 2) ≤ 8 * D.mφ * D.scale₁ := by
    calc 1 / (D.δ / 2) = 2 * 1 * (1 / D.δ) := by field_simp
      _ ≤ 8 * D.mφ * D.scale₁ := by gcongr <;> linarith
  have h2 : 1 / (D.cQ / (8 * D.mφ)) ≤ 8 * D.mφ * D.scale₁ := by
    rw [one_div_div, div_eq_mul_one_div]
    have := D.mφ_pos
    gcongr
    linarith
  rcases min_choice (D.δ / 2) (D.cQ / (8 * D.mφ)) with h | h <;> rw [radius, h] <;> assumption

/-! ### The quadratic form and the Gaussian factor -/

/-- The quadratic form at a real vector, approximated by a difference quotient of the phase. -/
private theorem norm_Q_sub_phase_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {t : ℝ} (ht : 0 < t)
    {u : Fin m → ℂ} (hu : t * ‖u‖ < r_θ) :
    ‖D.Q s u u - 2 / (t : ℂ) ^ 2 * D.φ (s, (t : ℂ) • u)‖ ≤ 2 * D.mφ * t * ‖u‖ ^ 3 := by
  have hnorm : ‖(t : ℂ) • u‖ = t * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h := D.hφ_cubic s hs ((t : ℂ) • u) (by rwa [mem_ball_zero_iff, hnorm])
  rw [D.hQ_smul, hnorm] at h
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have heq : D.Q s u u - 2 / (t : ℂ) ^ 2 * D.φ (s, (t : ℂ) • u) =
      -(2 / (t : ℂ) ^ 2) * (D.φ (s, (t : ℂ) • u) - 1 / 2 * ((t : ℂ) ^ 2 * D.Q s u u)) := by
    field_simp
    ring
  have hcoef : ‖-(2 / (t : ℂ) ^ 2)‖ = 2 / t ^ 2 := by
    rw [norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Complex.norm_ofNat]
  rw [heq, norm_mul, hcoef]
  calc 2 / t ^ 2 * ‖D.φ (s, (t : ℂ) • u) - 1 / 2 * ((t : ℂ) ^ 2 * D.Q s u u)‖
      ≤ 2 / t ^ 2 * (D.mφ * (t * ‖u‖) ^ 3) := by gcongr
    _ = 2 * D.mφ * t * ‖u‖ ^ 3 := by field_simp

/-- The quadratic form is continuous on real vectors, as a locally uniform limit of the functions
`2 φ (s, t u) / t ^ 2`. -/
theorem continuous_Q_diag {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) :
    Continuous fun u : Fin m → ℝ => D.Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ) := by
  let e : (Fin m → ℝ) → Fin m → ℂ := fun u i => (u i : ℂ)
  have he : Continuous e := by fun_prop
  refine continuous_iff_continuousAt.2 fun u₀ =>
    continuousAt_of_locally_uniform_approx_of_continuousAt fun V hV => ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  set R : ℝ := ‖e u₀‖ + 1
  have hR : 0 < R := by positivity
  have hφ := D.mφ_pos
  obtain ⟨t, ht, htR, htε⟩ : ∃ t > 0, t * R < r_θ ∧ 2 * D.mφ * t * R ^ 3 < ε := by
    have h1 : Tendsto (fun t : ℝ => t * R) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => 2 * D.mφ * t * R ^ 3) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ => 2 * D.mφ * t * R ^ 3).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((h1.eventually (gt_mem_nhds D.hr_θ)).and
      (h2.eventually (gt_mem_nhds hε)) |>.and self_mem_nhdsWithin).exists
    exact ⟨t, h5, h3, h4⟩
  have hsmall : ∀ u, ‖e u‖ < R → t * ‖e u‖ < r_θ := fun u hu =>
    (mul_le_mul_of_nonneg_left hu.le ht.le).trans_lt htR
  refine ⟨{u | ‖e u‖ < R}, (isOpen_lt he.norm continuous_const).mem_nhds (lt_add_one _),
    fun u => 2 / (t : ℂ) ^ 2 * D.φ (s, (t : ℂ) • e u), ?_, fun u hu => hεV ?_⟩
  · have hmem : (s, (t : ℂ) • e u₀) ∈ ball s₀ r_s ×ˢ ball (0 : Fin m → ℂ) r_θ := by
      refine ⟨hs, ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact hsmall u₀ (lt_add_one _)
    have hφ_at := D.hφ_smooth.continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun u => (s, (t : ℂ) • e u)) hφ_at
      (by fun_prop))
  · rw [dist_eq_norm]
    refine (D.norm_Q_sub_phase_le hs ht (hsmall u hu)).trans_lt (htε.trans_le' ?_)
    gcongr
    exact le_of_lt hu

/-- The Gaussian factor is even in `u`. -/
theorem gaussianWeight_neg (s : Fin m → ℂ) (u : Fin m → ℝ) :
    gaussianWeight D.Q s (-u) = gaussianWeight D.Q s u := by
  have hu : (fun i => ((-u) i : ℂ)) = -fun i => (u i : ℂ) := by ext i; simp
  rw [gaussianWeight, hu, D.hQ_neg, gaussianWeight]

/-- The decay of the Gaussian factor on real vectors. -/
theorem norm_gaussianWeight_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ) :
    ‖gaussianWeight D.Q s u‖ ≤ Real.exp (-(D.cQ / 2 * euclidSq u)) := by
  have hre : ∀ z : ℂ, (-(1 / 2 : ℂ) * z).re = -(z.re / 2) := fun z => by
    simp [Complex.mul_re]
    ring
  rw [gaussianWeight, Complex.norm_exp, hre]
  gcongr
  linarith [D.hQ_re s hs u]

/-- The Gaussian factor is continuous in `u`. -/
theorem continuous_gaussianWeight {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) :
    Continuous (gaussianWeight D.Q s) :=
  Complex.continuous_exp.comp (continuous_const.mul (D.continuous_Q_diag hs))

/-- The Gaussian factor is smooth in `s`. -/
theorem contDiffOn_gaussianWeight (u : Fin m → ℝ) :
    ContDiffOn ℂ ∞ (fun s => gaussianWeight D.Q s u) (ball s₀ r_s) :=
  Complex.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.mul ((D.hQ_smooth _ _).of_le le_top))

end GaussianData

end Percolation.Expansion
