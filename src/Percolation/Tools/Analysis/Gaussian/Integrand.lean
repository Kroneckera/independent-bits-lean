/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Percolation.Tools.Analysis.Gaussian.Data

/-!
# The rescaled integrand of a Gaussian expansion

Outline: `GUIDE.md` §12.14a.

After the substitution `θ = w u` with `w = n ^ (-1 / 2)`, the integrand `A (s, θ) exp (-n φ (s, θ))`
is the Gaussian factor `exp (-Q (s) [u, u] / 2)` times a function of `w` that extends
holomorphically to `w = 0`. The expansion in powers of `n ^ (-1 / 2)` is the Taylor expansion of
this function.

* `Percolation.Expansion.gaussianIntegrand`: the function of `w`.
* `Percolation.Expansion.GaussianData.differentiableOn_gaussianIntegrand`: it is holomorphic, also
  at `w = 0`.
* `Percolation.Expansion.GaussianData.norm_gaussianIntegrand_le`: its growth in `u` is slower than
  the decay of the Gaussian factor.
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate Topology

namespace Percolation.Expansion

variable {m : ℕ}

/-- The integrand after the substitution `θ = w u`, without the factor `exp (-Q (s) [u, u] / 2)`. At
`w = 0` it takes its limit `A (s, 0)`. -/
noncomputable def gaussianIntegrand
    (A φ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ)
    (s : Fin m → ℂ) (u : Fin m → ℝ) (w : ℂ) : ℂ :=
  if w = 0 then A (s, 0)
  else
    A (s, fun i => w * (u i : ℂ)) *
      Complex.exp (-((φ (s, fun i => w * (u i : ℂ)) -
        (1 / 2 : ℂ) * w ^ 2 * Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ)) / w ^ 2))

section

variable (A φ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
  (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ) (s : Fin m → ℂ) (u : Fin m → ℝ)

/-- The value of the integrand at `w = 0`. -/
@[simp]
theorem gaussianIntegrand_zero : gaussianIntegrand A φ Q s u 0 = A (s, 0) := by
  simp [gaussianIntegrand]

/-- The formula of the integrand at `w ≠ 0`. -/
theorem gaussianIntegrand_of_ne {w : ℂ} (hw : w ≠ 0) :
    gaussianIntegrand A φ Q s u w = A (s, fun i => w * (u i : ℂ)) *
      Complex.exp (-((φ (s, fun i => w * (u i : ℂ)) -
        (1 / 2 : ℂ) * w ^ 2 * Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ)) / w ^ 2)) := by
  simp [gaussianIntegrand, hw]

end

namespace GaussianData

variable {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-- The cubic remainder of the phase, divided by `w ^ 2`, is of first order in `w`. -/
theorem norm_phase_sub_div_sq_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {u : Fin m → ℝ} {w : ℂ}
    (hw : ‖w‖ < r_θ / (1 + √(euclidSq u))) :
    ‖(D.φ (s, fun i => w * (u i : ℂ)) -
        (1 / 2 : ℂ) * w ^ 2 * D.Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ)) / w ^ 2‖ ≤
      D.mφ * (‖w‖ * √(euclidSq u)) * euclidSq u := by
  by_cases hw0 : w = 0
  · simp [hw0]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hθ : (fun i => w * (u i : ℂ)) ∈ ball (0 : Fin m → ℂ) r_θ := mul_ofReal_mem_ball hw
  have hφ0 : 0 ≤ D.mφ := D.mφ_pos.le
  have hθn := norm_mul_ofReal_le w u
  have hcub := D.hφ_cubic s hs _ hθ
  have hQ : D.Q s (fun i => w * (u i : ℂ)) (fun i => w * (u i : ℂ)) =
      w ^ 2 * D.Q s (fun i => (u i : ℂ)) (fun i => (u i : ℂ)) := D.hQ_smul s w _
  have hsplit : D.φ (s, fun i => w * (u i : ℂ)) - (1 / 2 : ℂ) * w ^ 2 *
      D.Q s (fun i => (u i : ℂ)) (fun i => (u i : ℂ)) =
      D.φ (s, fun i => w * (u i : ℂ)) - (1 / 2 : ℂ) *
        D.Q s (fun i => w * (u i : ℂ)) (fun i => w * (u i : ℂ)) := by
    rw [hQ]; ring
  rw [norm_div, norm_pow, hsplit]
  calc ‖D.φ (s, fun i => w * (u i : ℂ)) - (1 / 2 : ℂ) *
          D.Q s (fun i => w * (u i : ℂ)) (fun i => w * (u i : ℂ))‖ / ‖w‖ ^ 2
      ≤ (D.mφ * ‖(fun i => w * (u i : ℂ))‖ ^ 3) / ‖w‖ ^ 2 := by gcongr
    _ ≤ (D.mφ * (‖w‖ * √(euclidSq u)) ^ 3) / ‖w‖ ^ 2 := by gcongr
    _ = D.mφ * (‖w‖ * √(euclidSq u)) * (√(euclidSq u)) ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hwpos.ne')]
        ring
    _ = D.mφ * (‖w‖ * √(euclidSq u)) * euclidSq u := by
        rw [Real.sq_sqrt (euclidSq_nonneg u)]

/-- Away from `w = 0` the integrand is holomorphic. -/
private theorem differentiableAt_gaussianIntegrand {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s)
    (u : Fin m → ℝ) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < r_θ / (1 + √(euclidSq u))) :
    DifferentiableAt ℂ (gaussianIntegrand D.A D.φ D.Q s u) w := by
  have hθ : (fun i => w * (u i : ℂ)) ∈ ball (0 : Fin m → ℂ) r_θ := mul_ofReal_mem_ball hw
  have hlin : Differentiable ℂ (fun z : ℂ => (s, fun i => z * (u i : ℂ))) :=
    (differentiable_const s).prodMk (differentiable_pi.mpr fun i =>
      differentiable_id.mul (differentiable_const _))
  have hA_at : DifferentiableAt ℂ D.A (s, fun i => w * (u i : ℂ)) :=
    (D.hA_smooth.differentiableOn (by simp)).differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hs, hθ⟩)
  have hφ_at : DifferentiableAt ℂ D.φ (s, fun i => w * (u i : ℂ)) :=
    (D.hφ_smooth.differentiableOn (by simp)).differentiableAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hs, hθ⟩)
  have hg : DifferentiableAt ℂ (fun z : ℂ => D.A (s, fun i => z * (u i : ℂ)) *
      Complex.exp (-((D.φ (s, fun i => z * (u i : ℂ)) -
        (1 / 2 : ℂ) * z ^ 2 * D.Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ)) / z ^ 2))) w := by
    refine (hA_at.comp w (hlin w)).mul (Complex.differentiable_exp.differentiableAt.comp w ?_)
    refine (((hφ_at.comp w (hlin w)).sub
      (((differentiableAt_const _).mul (differentiableAt_id.pow 2)).mul
        (differentiableAt_const _))).div (differentiableAt_id.pow 2)
          (pow_ne_zero 2 hw0)).neg
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
  exact gaussianIntegrand_of_ne D.A D.φ D.Q s u hz

/-- The integrand is continuous at `w = 0`. -/
private theorem continuousAt_gaussianIntegrand_zero {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s)
    (u : Fin m → ℝ) : ContinuousAt (gaussianIntegrand D.A D.φ D.Q s u) 0 := by
  have hθ0 : (fun i => (0 : ℂ) * (u i : ℂ)) = 0 := by ext i; simp
  have hlin : Continuous (fun w : ℂ => (s, fun i => w * (u i : ℂ))) :=
    continuous_const.prodMk (continuous_pi fun i => continuous_id.mul continuous_const)
  have hA0 : ContinuousAt D.A (s, fun i => (0 : ℂ) * (u i : ℂ)) := by
    rw [hθ0]
    exact D.hA_smooth.continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hs, mem_ball_self D.hr_θ⟩)
  have hA : Tendsto (fun w : ℂ => D.A (s, fun i => w * (u i : ℂ)))
      (𝓝[≠] 0) (𝓝 (D.A (s, 0))) := by
    have hc : ContinuousAt (fun w : ℂ => D.A (s, fun i => w * (u i : ℂ))) 0 :=
      hA0.comp (f := fun w : ℂ => (s, fun i => w * (u i : ℂ))) hlin.continuousAt
    simpa only [hθ0] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
  have hzero : Tendsto (fun w : ℂ => -((D.φ (s, fun i => w * (u i : ℂ)) -
      (1 / 2 : ℂ) * w ^ 2 * D.Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ)) / w ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun w : ℂ => D.mφ * (‖w‖ * √(euclidSq u)) * euclidSq u) := by
      fun_prop
    refine squeeze_zero_norm' ?_ ((hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    have hr : 0 < r_θ / (1 + √(euclidSq u)) := div_pos D.hr_θ (by positivity)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with w hw
    rw [norm_neg]
    exact D.norm_phase_sub_div_sq_le hs (mem_ball_zero_iff.1 hw)
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hzero
  rw [Function.comp_def, Complex.exp_zero] at hexp
  rw [continuousAt_iff_punctured_nhds, gaussianIntegrand_zero]
  have hprod := hA.mul hexp
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (gaussianIntegrand_of_ne D.A D.φ D.Q s u hz).symm

/-- The integrand is holomorphic in `w` near `0`: the singularity at `w = 0` is removable. -/
theorem differentiableOn_gaussianIntegrand {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s)
    (u : Fin m → ℝ) :
    DifferentiableOn ℂ (gaussianIntegrand D.A D.φ D.Q s u)
      (ball 0 (r_θ / (1 + √(euclidSq u)))) := by
  have hr : 0 < r_θ / (1 + √(euclidSq u)) := div_pos D.hr_θ (by positivity)
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hr)).1
    ⟨fun w hw => ?_, D.continuousAt_gaussianIntegrand_zero hs u⟩
  exact (D.differentiableAt_gaussianIntegrand hs u hw.2
    (mem_ball_zero_iff.1 hw.1)).differentiableWithinAt

/-- On the disc of radius `radius / (1 + |u|)` the integrand grows at most like
`exp (cQ |u| ^ 2 / 8)`. -/
theorem norm_gaussianIntegrand_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ D.radius / (1 + √(euclidSq u))) :
    ‖gaussianIntegrand D.A D.φ D.Q s u w‖ ≤ D.mA * Real.exp (D.cQ / 8 * euclidSq u) := by
  have hx : 0 ≤ euclidSq u := euclidSq_nonneg u
  have hbound : 0 ≤ D.cQ / 8 * euclidSq u := mul_nonneg (div_nonneg D.hcQ.le (by norm_num)) hx
  by_cases hw0 : w = 0
  · rw [hw0, gaussianIntegrand_zero]
    exact (D.hA_bound s hs 0 (mem_ball_self D.hr_θ)).trans
      (le_mul_of_one_le_right D.mA_pos.le (Real.one_le_exp hbound))
  have hpos : 0 < 1 + √(euclidSq u) := by positivity
  have hwr : ‖w‖ < r_θ / (1 + √(euclidSq u)) :=
    lt_of_le_of_lt hw (div_lt_div_of_pos_right D.radius_lt hpos)
  have hwu : ‖w‖ * √(euclidSq u) ≤ D.radius := by
    have h := (le_div_iff₀ hpos).1 hw
    nlinarith [norm_nonneg w, Real.sqrt_nonneg (euclidSq u)]
  have hrem := D.norm_phase_sub_div_sq_le hs hwr
  have hre : (-((D.φ (s, fun i => w * (u i : ℂ)) -
      (1 / 2 : ℂ) * w ^ 2 * D.Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ)) / w ^ 2)).re ≤
      D.cQ / 8 * euclidSq u := by
    refine (Complex.re_le_norm _).trans ((norm_neg _).le.trans (hrem.trans ?_))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwu D.mφ_pos.le) hx).trans
      (mul_le_mul_of_nonneg_right D.mφ_mul_radius_le hx)
  have hA := D.hA_bound s hs (fun i => w * (u i : ℂ)) (mul_ofReal_mem_ball hwr)
  rw [gaussianIntegrand_of_ne D.A D.φ D.Q s u hw0, norm_mul, Complex.norm_exp]
  exact mul_le_mul hA (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le D.mA_pos.le

/-- The integrand is even in `(u, w)`. -/
theorem gaussianIntegrand_neg_neg (s : Fin m → ℂ) (u : Fin m → ℝ) (w : ℂ) :
    gaussianIntegrand D.A D.φ D.Q s (-u) (-w) = gaussianIntegrand D.A D.φ D.Q s u w := by
  by_cases hw0 : w = 0
  · simp only [hw0, neg_zero, gaussianIntegrand_zero]
  have hu : (fun i => ((-u) i : ℂ)) = -(fun i => (u i : ℂ)) := by ext i; simp
  have hθ : (fun i => -w * ((-u) i : ℂ)) = fun i => w * (u i : ℂ) := by ext i; simp
  rw [gaussianIntegrand_of_ne D.A D.φ D.Q s (-u) (neg_ne_zero.2 hw0),
    gaussianIntegrand_of_ne D.A D.φ D.Q s u hw0, hθ, hu, D.hQ_neg, neg_sq]

/-- For real `s` and `w`, the exchange of `u` and `-u` is the complex conjugation. -/
theorem gaussianIntegrand_neg_ofReal {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s)
    (u : Fin m → ℝ) {t : ℝ} (ht : |t| < r_θ / (1 + √(euclidSq u))) :
    gaussianIntegrand D.A D.φ D.Q (fun i => (sr i : ℂ)) (-u) t =
      conj (gaussianIntegrand D.A D.φ D.Q (fun i => (sr i : ℂ)) u t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Complex.ofReal_zero, gaussianIntegrand_zero]
    exact (Complex.conj_eq_iff_im.mpr (D.hreal_A0 sr hs).1).symm
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
  have hwt : ‖(t : ℂ)‖ < r_θ / (1 + √(euclidSq u)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hθ_pos : (fun i => (t : ℂ) * (u i : ℂ)) = fun i => ((t * u i : ℝ) : ℂ) := by
    ext i; simp
  have hθ_neg : (fun i => (t : ℂ) * ((-u) i : ℂ)) = fun i => -((t * u i : ℝ) : ℂ) := by
    ext i; simp
  have hball : (fun i => ((t * u i : ℝ) : ℂ)) ∈ Metric.ball (0 : Fin m → ℂ) r_θ := by
    have h := mul_ofReal_mem_ball hwt
    rwa [hθ_pos] at h
  obtain ⟨hA_conj, hφ_conj⟩ : D.A (fun i => (sr i : ℂ), fun i => -((t * u i : ℝ) : ℂ)) =
        star (D.A (fun i => (sr i : ℂ), fun i => ((t * u i : ℝ) : ℂ))) ∧
      D.φ (fun i => (sr i : ℂ), fun i => -((t * u i : ℝ) : ℂ)) =
        star (D.φ (fun i => (sr i : ℂ), fun i => ((t * u i : ℝ) : ℂ))) :=
    D.hreal_conj sr hs (fun i => t * u i) (mem_ball_zero_iff.1 hball)
  have hu : (fun i => ((-u) i : ℂ)) = -(fun i => (u i : ℂ)) := by ext i; simp
  have hQ_neg : D.Q (fun i => (sr i : ℂ)) (fun i => ((-u) i : ℂ)) (fun i => ((-u) i : ℂ)) =
      star (D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ)) (fun i => (u i : ℂ))) := by
    rw [hu, D.hQ_neg]
    exact (Complex.conj_eq_iff_im.mpr (D.hreal_Q sr hs u)).symm
  rw [gaussianIntegrand_of_ne D.A D.φ D.Q _ (-u) htC,
    gaussianIntegrand_of_ne D.A D.φ D.Q _ u htC, hθ_neg, hθ_pos, hA_conj, hφ_conj, hQ_neg]
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, map_neg, map_div₀, map_sub,
    map_pow, Complex.conj_ofReal, map_one, map_ofNat]

end GaussianData

end Percolation.Expansion
