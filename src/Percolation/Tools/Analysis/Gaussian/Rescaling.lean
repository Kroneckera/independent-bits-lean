/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Percolation.Tools.Analysis.Gaussian.Amplitudes

/-!
# Rescaling of an oscillatory Gaussian integral

Outline: `GUIDE.md` §12.14a.

The substitution `θ = n ^ (-1 / 2) u` turns the integral of `A (s, θ) exp (-n φ (s, θ))` over
`|θ| ≤ δ` into the integral of `gaussianIntegrand` at `w = n ^ (-1 / 2)` against the Gaussian factor
over `|u| ≤ δ n ^ (1 / 2)`. The Taylor polynomial of degree three, integrated over the whole space,
gives `A₀ (s) + A₁ (s) / n`, since the terms of odd degree are odd in `u`.

* `Percolation.Expansion.GaussianData.rescaled`, `Percolation.Expansion.GaussianData.taylor`: the
  rescaled integrand, and its Taylor polynomial, with the Gaussian factor.
* `Percolation.Expansion.GaussianData.setIntegral_eq_rescaled`: the substitution.
* `Percolation.Expansion.GaussianData.lead_add_sublead_eq_integral_taylor`: the integral of the
  Taylor polynomial.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology

namespace Percolation.Expansion.GaussianData

variable {m : ℕ} {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-- The rescaled integrand at `w = n ^ (-1 / 2)`, with the Gaussian factor. -/
noncomputable def rescaled (n : ℕ) (s : Fin m → ℂ) (u : Fin m → ℝ) : ℂ :=
  gaussianIntegrand D.A D.φ D.Q s u ((√n)⁻¹ : ℝ) * gaussianWeight D.Q s u

/-- The Taylor polynomial of degree three of the rescaled integrand at `w = n ^ (-1 / 2)`, with the
Gaussian factor. -/
noncomputable def taylor (n : ℕ) (s : Fin m → ℂ) (u : Fin m → ℝ) : ℂ :=
  (∑ k ∈ range 4, (((√n)⁻¹ : ℝ) : ℂ) ^ k * gaussianCoeff D.A D.φ D.Q k s u) *
    gaussianWeight D.Q s u

/-- The closed Euclidean balls are measurable. -/
theorem measurableSet_euclidSq_le (r : ℝ) : MeasurableSet {u : Fin m → ℝ | euclidSq u ≤ r} :=
  (isClosed_le continuous_euclidSq continuous_const).measurableSet

/-- The square of the complex scalar `(√n)⁻¹` is `n⁻¹`. -/
private theorem sq_inv_sqrt_cast {n : ℕ} (hn : 1 ≤ n) :
    (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 = (n : ℂ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  push_cast
  rfl

/-- The rescaled integrand in the original variables. -/
theorem rescaled_eq (s : Fin m → ℂ) (u : Fin m → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    D.rescaled n s u = D.A (s, fun i => (((√n)⁻¹ • u) i : ℂ)) *
      Complex.exp (-((n : ℂ) * D.φ (s, fun i => (((√n)⁻¹ • u) i : ℂ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw : (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hn_pos).ne')
  have hθ : (fun i => (((√(n : ℝ))⁻¹ : ℝ) : ℂ) * (u i : ℂ)) =
      fun i => (((√(n : ℝ))⁻¹ • u) i : ℂ) := by
    ext i
    simp [smul_eq_mul]
  rw [rescaled, gaussianWeight, gaussianIntegrand_of_ne D.A D.φ D.Q s u hw, hθ,
    mul_assoc (D.A _), ← Complex.exp_add]
  congr 2
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sq_inv_sqrt_cast hn]
  field_simp
  ring

open scoped Pointwise in
/-- The image of the domain `{u | euclidSq u ≤ δ ^ 2 * n}` under the scaling by `(√n)⁻¹`. -/
private theorem inv_sqrt_smul_domain {n : ℕ} (hn : 1 ≤ n) :
    (√(n : ℝ))⁻¹ • {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} =
      {θ : Fin m → ℝ | euclidSq θ ≤ D.δ ^ 2} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < (√(n : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  ext θ
  have heuq : euclidSq (((√(n : ℝ))⁻¹)⁻¹ • θ) = euclidSq θ * n := by
    rw [inv_inv, euclidSq_smul, Real.sq_sqrt hn_pos.le]
    ring
  rw [mem_smul_set_iff_inv_smul_mem₀ hw_pos.ne']
  simp only [Set.mem_ofPred_eq]
  rw [heuq]
  exact ⟨fun h => le_of_mul_le_mul_right h hn_pos, fun h => mul_le_mul_of_nonneg_right h hn_pos.le⟩

/-- **The substitution** `θ = n ^ (-1 / 2) u`. -/
theorem setIntegral_eq_rescaled (s : Fin m → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in {θ : Fin m → ℝ | euclidSq θ ≤ D.δ ^ 2},
        D.A (s, fun i => (θ i : ℂ)) *
          Complex.exp (-((n : ℂ) * D.φ (s, fun i => (θ i : ℂ)))) =
      ∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n}, D.rescaled n s u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_pos : (0 : ℝ) < (√(n : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hscale : ((√(n : ℝ))⁻¹ ^ Module.finrank ℝ (Fin m → ℝ))⁻¹ =
      (n : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Module.finrank_fin_fun]
    simp only [inv_pow, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn_pos.le]
    congr 1
    ring
  have hcomp := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun θ : Fin m → ℝ => D.A (s, fun i => (θ i : ℂ)) *
      Complex.exp (-((n : ℂ) * D.φ (s, fun i => (θ i : ℂ)))))
    {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} hw_pos
  rw [D.inv_sqrt_smul_domain hn, hscale, Complex.real_smul] at hcomp
  rw [← hcomp]
  exact setIntegral_congr_fun (measurableSet_euclidSq_le _) fun u _ =>
    (D.rescaled_eq s u hn).symm

/-- Scaling a vector by `(√n)⁻¹` divides its squared Euclidean norm by `n`. -/
private theorem euclidSq_inv_sqrt_smul {n : ℕ} (hn : 1 ≤ n) (u : Fin m → ℝ) :
    euclidSq ((√(n : ℝ))⁻¹ • u) = euclidSq u / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [euclidSq_smul, inv_pow, Real.sq_sqrt hn_pos.le, div_eq_inv_mul]

/-- Rescaled vectors of the domain of integration stay in the ball where the phase is controlled. -/
private theorem rescale_mem_ball {n : ℕ} (hn : 1 ≤ n) {u : Fin m → ℝ}
    (hu : euclidSq u ≤ D.δ ^ 2 * n) :
    euclidSq ((√(n : ℝ))⁻¹ • u) ≤ D.δ ^ 2 ∧
      (fun i => (((√(n : ℝ))⁻¹ • u) i : ℂ)) ∈ ball (0 : Fin m → ℂ) r_θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : euclidSq ((√(n : ℝ))⁻¹ • u) ≤ D.δ ^ 2 := by
    rw [euclidSq_inv_sqrt_smul hn]
    exact (div_le_iff₀ hn_pos).mpr hu
  refine ⟨hle, ?_⟩
  rw [mem_ball_zero_iff]
  calc ‖(fun i => (((√(n : ℝ))⁻¹ • u) i : ℂ))‖ ≤ √(euclidSq ((√(n : ℝ))⁻¹ • u)) :=
        norm_ofReal_le_sqrt_euclidSq _
    _ ≤ √(D.δ ^ 2) := Real.sqrt_le_sqrt hle
    _ = D.δ := Real.sqrt_sq D.hδ.le
    _ < r_θ / 2 := D.hδr
    _ < r_θ := half_lt_self D.hr_θ

/-- For real `s` the rescaled integrand is dominated by a Gaussian on the domain of integration. -/
theorem norm_rescaled_le {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ}
    (hn : 1 ≤ n) {u : Fin m → ℝ} (hu : euclidSq u ≤ D.δ ^ 2 * n) :
    ‖D.rescaled n (fun i => (sr i : ℂ)) u‖ ≤ D.mA * Real.exp (-(D.cφ * euclidSq u)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hle, hmem⟩ := D.rescale_mem_ball hn hu
  have hkey : (n : ℝ) * (D.cφ * euclidSq ((√(n : ℝ))⁻¹ • u)) = D.cφ * euclidSq u := by
    rw [euclidSq_inv_sqrt_smul hn]
    field_simp
  have hre_gen : ∀ z : ℂ, (-((n : ℂ) * z)).re = -((n : ℝ) * z.re) := fun z => by
    simp [Complex.mul_re]
  have hph := D.hreal_phase sr hs _ hle
  rw [D.rescaled_eq _ u hn, norm_mul, Complex.norm_exp]
  refine mul_le_mul (D.hA_bound _ hs _ hmem) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    D.mA_pos.le
  rw [hre_gen, ← hkey]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hph hn_pos.le)

/-- For real `s` the rescaled integrand is integrable on the domain of integration. -/
theorem integrableOn_rescaled {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ}
    (hn : 1 ≤ n) :
    IntegrableOn (D.rescaled n fun i => (sr i : ℂ)) {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} := by
  have hcont : ContinuousOn (D.rescaled n fun i => (sr i : ℂ))
      {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} := by
    intro u hu
    have hmem := (D.rescale_mem_ball hn hu).2
    have hmap : Continuous fun v : Fin m → ℝ =>
        ((fun i => (sr i : ℂ)), fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ)) :=
      continuous_const.prodMk (continuous_pi fun i =>
        Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_const_smul _)))
    have hopen : ball s₀ r_s ×ˢ ball (0 : Fin m → ℂ) r_θ ∈
        𝓝 ((fun i => (sr i : ℂ)), fun i => (((√(n : ℝ))⁻¹ • u) i : ℂ)) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hs, hmem⟩
    have hA : ContinuousAt (fun v : Fin m → ℝ => D.A ((fun i => (sr i : ℂ)),
        fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ))) u :=
      (D.hA_smooth.continuousOn.continuousAt hopen).comp
        (f := fun v : Fin m → ℝ => ((fun i => (sr i : ℂ)), fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ)))
        hmap.continuousAt
    have hφ : ContinuousAt (fun v : Fin m → ℝ => D.φ ((fun i => (sr i : ℂ)),
        fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ))) u :=
      (D.hφ_smooth.continuousOn.continuousAt hopen).comp
        (f := fun v : Fin m → ℝ => ((fun i => (sr i : ℂ)), fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ)))
        hmap.continuousAt
    have hnφ : ContinuousAt (fun v : Fin m → ℝ => (n : ℂ) * D.φ ((fun i => (sr i : ℂ)),
        fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ))) u :=
      continuousAt_const.mul hφ
    have hE : ContinuousAt (fun v : Fin m → ℝ => Complex.exp (-((n : ℂ) * D.φ
        ((fun i => (sr i : ℂ)), fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ))))) u :=
      Complex.continuous_exp.continuousAt.comp hnφ.neg
    have hfun : D.rescaled n (fun i => (sr i : ℂ)) = fun v =>
        D.A ((fun i => (sr i : ℂ)), fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ)) *
          Complex.exp (-((n : ℂ) * D.φ ((fun i => (sr i : ℂ)),
            fun i => (((√(n : ℝ))⁻¹ • v) i : ℂ)))) :=
      funext fun v => D.rescaled_eq _ v hn
    rw [hfun]
    exact (hA.mul hE).continuousWithinAt
  have hdom : Integrable (fun u : Fin m → ℝ => D.mA * Real.exp (-(D.cφ * euclidSq u))) :=
    (integrable_exp_neg_mul_euclidSq D.hcφ).const_mul D.mA
  exact hdom.integrableOn.mono' (hcont.aestronglyMeasurable (measurableSet_euclidSq_le _))
    (ae_restrict_of_forall_mem (measurableSet_euclidSq_le _) fun u hu =>
      D.norm_rescaled_le hs hn hu)

/-- The rescaled Taylor polynomial is the sum of its four terms times the Gaussian factor. -/
private theorem taylor_eq_sum (n : ℕ) (s : Fin m → ℂ) :
    D.taylor n s = fun u => ∑ k ∈ range 4, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ k *
      (gaussianCoeff D.A D.φ D.Q k s u * gaussianWeight D.Q s u) := by
  funext u
  simp only [taylor, Finset.sum_mul, mul_assoc]

/-- Each term of the rescaled Taylor polynomial is integrable. -/
private theorem integrable_taylor_term {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (n k : ℕ) :
    Integrable (fun u : Fin m → ℝ => (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ k *
      (gaussianCoeff D.A D.φ D.Q k s u * gaussianWeight D.Q s u)) :=
  (D.integrable_gaussianCoeff_mul_weight hs k).const_mul _

/-- The Taylor polynomial with the Gaussian factor is integrable. -/
theorem integrable_taylor {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (n : ℕ) :
    Integrable (D.taylor n s) := by
  rw [D.taylor_eq_sum n s]
  exact integrable_finsetSum _ fun k _ => D.integrable_taylor_term hs n k

/-- **The integral of the Taylor polynomial** is the two-term expansion. -/
theorem lead_add_sublead_eq_integral_taylor {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {n : ℕ}
    (hn : 1 ≤ n) :
    gaussianLead D.A D.Q s + gaussianSublead D.A D.φ D.Q s / (n : ℂ) =
      ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * ∫ u : Fin m → ℝ, D.taylor n s u := by
  have h0 : ∫ u : Fin m → ℝ, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 0 *
      (gaussianCoeff D.A D.φ D.Q 0 s u * gaussianWeight D.Q s u) =
      D.A (s, 0) * ∫ u : Fin m → ℝ, gaussianWeight D.Q s u := by
    simp only [pow_zero, one_mul, gaussianCoeff_zero, integral_const_mul]
  have h1 : ∫ u : Fin m → ℝ, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 1 *
      (gaussianCoeff D.A D.φ D.Q 1 s u * gaussianWeight D.Q s u) = 0 :=
    integral_eq_zero_of_odd fun u => by
      simp only [D.gaussianCoeff_neg s u 1, D.gaussianWeight_neg s u]
      ring
  have h2 : ∫ u : Fin m → ℝ, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 *
      (gaussianCoeff D.A D.φ D.Q 2 s u * gaussianWeight D.Q s u) =
      (n : ℂ)⁻¹ * ∫ u : Fin m → ℝ, gaussianCoeff D.A D.φ D.Q 2 s u * gaussianWeight D.Q s u := by
    rw [sq_inv_sqrt_cast hn, integral_const_mul]
  have h3 : ∫ u : Fin m → ℝ, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 3 *
      (gaussianCoeff D.A D.φ D.Q 3 s u * gaussianWeight D.Q s u) = 0 :=
    integral_eq_zero_of_odd fun u => by
      simp only [D.gaussianCoeff_neg s u 3, D.gaussianWeight_neg s u]
      ring
  simp only [D.taylor_eq_sum n s]
  rw [integral_finsetSum _ fun k _ => D.integrable_taylor_term hs n k]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h0, h1, h2, h3, gaussianLead, gaussianSublead]
  ring

end Percolation.Expansion.GaussianData
