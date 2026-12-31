/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Percolation.Tools.Analysis.Complex.ParametricIntegral
public import Percolation.Tools.Analysis.Gaussian.Integrand

/-!
# The Taylor coefficients of the rescaled integrand

Outline: `GUIDE.md` §12.14a.

The coefficients `ψ_k (s, u)` of the Taylor expansion of `gaussianIntegrand` at `w = 0` are means
over a circle in the `w`-plane. This representation gives their growth in `u`, their continuity in
`u` and their smoothness in `s`.

* `Percolation.Expansion.gaussianCoeff`: the coefficient `ψ_k (s, u)`.
* `Percolation.Expansion.GaussianData.norm_gaussianCoeff_le`,
  `Percolation.Expansion.GaussianData.continuous_gaussianCoeff`,
  `Percolation.Expansion.GaussianData.contDiffOn_gaussianCoeff`: growth, continuity, smoothness.
* `Percolation.Expansion.GaussianData.gaussianCoeff_neg`,
  `Percolation.Expansion.GaussianData.gaussianCoeff_neg_ofReal`: parity in `u`, and conjugation at
  real parameters.
* `Percolation.Expansion.GaussianData.norm_gaussianIntegrand_sub_sum_le`: the Taylor remainder.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Percolation.Expansion

variable {m : ℕ}

/-- The coefficient of `w ^ k` in the Taylor expansion of `gaussianIntegrand A φ Q s u` at `0`. -/
noncomputable def gaussianCoeff
    (A φ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ)
    (k : ℕ) (s : Fin m → ℂ) (u : Fin m → ℝ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k (gaussianIntegrand A φ Q s u) 0

/-- The coefficient of order zero is the amplitude at `θ = 0`. -/
@[simp]
theorem gaussianCoeff_zero (A φ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ) (s : Fin m → ℂ) (u : Fin m → ℝ) :
    gaussianCoeff A φ Q 0 s u = A (s, 0) := by
  simp [gaussianCoeff]

/-- If two holomorphic functions are conjugate to each other on the real line, then so are their
derivatives at `0`. -/
private theorem iteratedDeriv_eq_conj {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (hfg : ∀ t : ℝ, |t| < R → g t = conj (f t)) (k : ℕ) :
    iteratedDeriv k g 0 = conj (iteratedDeriv k f 0) := by
  have h0 : ball (0 : ℂ) R ∈ 𝓝 0 := ball_mem_nhds 0 hR
  have hF : DifferentiableOn ℂ (fun z => conj (f (conj z))) (ball 0 R) := fun z hz => by
    have hz' : conj z ∈ ball (0 : ℂ) R := by simpa using hz
    simpa only [Complex.conj_conj, Function.comp_def] using
      (hf.differentiableAt (isOpen_ball.mem_nhds hz')).conj_conj.differentiableWithinAt
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht⟩
  have hev : g =ᶠ[𝓝 0] fun z => conj (f (conj z)) := by
    refine ((hg.analyticAt h0).frequently_eq_iff_eventually_eq (hF.analyticAt h0)).1
      (hreal.frequently (Eventually.frequently ?_))
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hR)] with t ht
    rw [Complex.conj_ofReal]
    exact hfg t (by simpa using ht)
  have hconj : ∀ j z, iteratedDeriv j (fun z => conj (f (conj z))) z =
      conj (iteratedDeriv j f (conj z)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro z
      rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
      exact congrFun (deriv_conj_conj (f := iteratedDeriv j f)) z
  rw [hev.iteratedDeriv_eq k, hconj, map_zero]

namespace GaussianData

variable {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-- The radius of the circles over which the coefficients are computed. -/
noncomputable def circleRadius (u : Fin m → ℝ) : ℝ := D.radius / (1 + √(euclidSq u))

/-- The radius of the circle is positive. -/
theorem circleRadius_pos (u : Fin m → ℝ) : 0 < D.circleRadius u :=
  div_pos D.radius_pos (by positivity)

/-- The circle lies in the disc on which the integrand is holomorphic. -/
theorem circleRadius_lt (u : Fin m → ℝ) : D.circleRadius u < r_θ / (1 + √(euclidSq u)) :=
  div_lt_div_of_pos_right D.radius_lt (by positivity)

/-- The integrand is holomorphic on the closed disc of radius `circleRadius u`. -/
private theorem differentiableOn_closedBall_gaussianIntegrand {s : Fin m → ℂ}
    (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ) :
    DifferentiableOn ℂ (gaussianIntegrand D.A D.φ D.Q s u) (closedBall 0 (D.circleRadius u)) :=
  (D.differentiableOn_gaussianIntegrand hs u).mono (closedBall_subset_ball (D.circleRadius_lt u))

/-- The coefficients as means over a circle. -/
theorem gaussianCoeff_eq_integral {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ) (k : ℕ) :
    gaussianCoeff D.A D.φ D.Q k s u =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, (circleMap 0 (D.circleRadius u) t)⁻¹ ^ k *
        gaussianIntegrand D.A D.φ D.Q s u (circleMap 0 (D.circleRadius u) t) :=
  inv_factorial_mul_iteratedDeriv_eq_integral (D.circleRadius_pos u)
    (D.differentiableOn_closedBall_gaussianIntegrand hs u) k

/-- **Growth of the coefficients** in `u`. -/
theorem norm_gaussianCoeff_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ) (k : ℕ) :
    ‖gaussianCoeff D.A D.φ D.Q k s u‖ ≤
      D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k * Real.exp (D.cQ / 8 * euclidSq u) := by
  have hR := D.circleRadius_pos u
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    ((D.differentiableOn_closedBall_gaussianIntegrand hs u).diffContOnCl_ball subset_rfl)
    (C := D.mA * Real.exp (D.cQ / 8 * euclidSq u))
    fun z hz => D.norm_gaussianIntegrand_le hs u (mem_sphere_zero_iff_norm.1 hz).le
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [gaussianCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k (gaussianIntegrand D.A D.φ D.Q s u) 0‖
      ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * (D.mA * Real.exp (D.cQ / 8 * euclidSq u)) /
          D.circleRadius u ^ k) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = D.mA * Real.exp (D.cQ / 8 * euclidSq u) / D.circleRadius u ^ k := by field_simp
    _ = D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k * Real.exp (D.cQ / 8 * euclidSq u) := by
        unfold circleRadius
        simp only [div_pow, div_div_eq_mul_div]
        ring

/-- **Taylor remainder** of the integrand after the terms of order at most three. -/
theorem norm_gaussianIntegrand_sub_sum_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ D.circleRadius u / 2) :
    ‖gaussianIntegrand D.A D.φ D.Q s u w -
        ∑ k ∈ range 4, w ^ k * gaussianCoeff D.A D.φ D.Q k s u‖ ≤
      2 * (D.mA * Real.exp (D.cQ / 8 * euclidSq u)) *
        (‖w‖ * (1 + √(euclidSq u)) / D.radius) ^ 4 := by
  have hR := D.circleRadius_pos u
  have hM0 : 0 ≤ D.mA * Real.exp (D.cQ / 8 * euclidSq u) :=
    mul_nonneg D.mA_pos.le (Real.exp_pos _).le
  have h := norm_taylor_sub_le_of_differentiableOn hR hM0
    (D.differentiableOn_closedBall_gaussianIntegrand hs u)
    (fun z hz => D.norm_gaussianIntegrand_le hs u (mem_sphere_zero_iff_norm.1 hz).le) 4
    (z := w) (by rw [sub_zero]; exact hw)
  have hsum : ∑ k ∈ range 4, w ^ k * gaussianCoeff D.A D.φ D.Q k s u =
      ∑ k ∈ range 4, ((k.factorial : ℂ)⁻¹ * (w - 0) ^ k) •
        iteratedDeriv k (gaussianIntegrand D.A D.φ D.Q s u) 0 :=
    Finset.sum_congr rfl fun k _ => by rw [gaussianCoeff, sub_zero, smul_eq_mul]; ring
  rw [hsum]
  refine h.trans_eq ?_
  simp only [sub_zero]
  unfold circleRadius
  rw [div_div_eq_mul_div]

/-- The point `circleMap 0 (circleRadius u) t` depends continuously on `(u, t)`. -/
private theorem continuous_circleMap_circleRadius :
    Continuous fun p : (Fin m → ℝ) × ℝ => circleMap 0 (D.circleRadius p.1) p.2 := by
  have hr : Continuous fun u : Fin m → ℝ => D.circleRadius u :=
    continuous_const.div (continuous_const.add (Real.continuous_sqrt.comp continuous_euclidSq))
      (fun u => by positivity)
  unfold circleMap
  exact continuous_const.add ((Complex.continuous_ofReal.comp (hr.comp continuous_fst)).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
      continuous_const)))

/-- The circle points `circleMap 0 (circleRadius u) t` are nonzero. -/
private theorem circleMap_circleRadius_ne_zero (u : Fin m → ℝ) (t : ℝ) :
    circleMap 0 (D.circleRadius u) t ≠ 0 := by
  refine norm_pos_iff.1 ?_
  rw [norm_circleMap_zero, abs_of_pos (D.circleRadius_pos u)]
  exact D.circleRadius_pos u

/-- The integrand on the circles of radius `circleRadius u` is jointly continuous in `(u, t)`. -/
private theorem continuous_gaussianIntegrand_circle {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s)
    (k : ℕ) :
    Continuous fun p : (Fin m → ℝ) × ℝ => (circleMap 0 (D.circleRadius p.1) p.2)⁻¹ ^ k *
      gaussianIntegrand D.A D.φ D.Q s p.1 (circleMap 0 (D.circleRadius p.1) p.2) := by
  have hw : Continuous fun p : (Fin m → ℝ) × ℝ => circleMap 0 (D.circleRadius p.1) p.2 :=
    D.continuous_circleMap_circleRadius
  have hw_ne : ∀ p : (Fin m → ℝ) × ℝ, circleMap 0 (D.circleRadius p.1) p.2 ≠ 0 :=
    fun p => D.circleMap_circleRadius_ne_zero p.1 p.2
  have hpt : ∀ p : (Fin m → ℝ) × ℝ,
      (fun i => circleMap 0 (D.circleRadius p.1) p.2 * (p.1 i : ℂ)) ∈ ball (0 : Fin m → ℂ) r_θ :=
    fun p => mul_ofReal_mem_ball (by
      rw [norm_circleMap_zero, abs_of_pos (D.circleRadius_pos p.1)]
      exact D.circleRadius_lt p.1)
  have hpair : Continuous fun p : (Fin m → ℝ) × ℝ =>
      (s, fun i => circleMap 0 (D.circleRadius p.1) p.2 * (p.1 i : ℂ)) :=
    continuous_const.prodMk (continuous_pi fun i =>
      hw.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)))
  have hA : Continuous fun p : (Fin m → ℝ) × ℝ =>
      D.A (s, fun i => circleMap 0 (D.circleRadius p.1) p.2 * (p.1 i : ℂ)) :=
    D.hA_smooth.continuousOn.comp_continuous hpair fun p => ⟨hs, hpt p⟩
  have hφ : Continuous fun p : (Fin m → ℝ) × ℝ =>
      D.φ (s, fun i => circleMap 0 (D.circleRadius p.1) p.2 * (p.1 i : ℂ)) :=
    D.hφ_smooth.continuousOn.comp_continuous hpair fun p => ⟨hs, hpt p⟩
  have hQ : Continuous fun p : (Fin m → ℝ) × ℝ =>
      D.Q s (fun i => (p.1 i : ℂ)) fun i => (p.1 i : ℂ) :=
    (D.continuous_Q_diag hs).comp continuous_fst
  have hw2 : ∀ p : (Fin m → ℝ) × ℝ, circleMap 0 (D.circleRadius p.1) p.2 ^ 2 ≠ 0 :=
    fun p => pow_ne_zero 2 (hw_ne p)
  have hexp : Continuous fun p : (Fin m → ℝ) × ℝ =>
      Complex.exp (-((D.φ (s, fun i => circleMap 0 (D.circleRadius p.1) p.2 * (p.1 i : ℂ)) -
        (1 / 2 : ℂ) * circleMap 0 (D.circleRadius p.1) p.2 ^ 2 *
          D.Q s (fun i => (p.1 i : ℂ)) fun i => (p.1 i : ℂ)) /
        circleMap 0 (D.circleRadius p.1) p.2 ^ 2)) :=
    Complex.continuous_exp.comp
      (((hφ.sub ((continuous_const.mul (hw.pow 2)).mul hQ)).div (hw.pow 2) hw2).neg)
  exact (((hw.inv₀ hw_ne).pow k).mul (hA.mul hexp)).congr fun p => by
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply,
      gaussianIntegrand_of_ne D.A D.φ D.Q s p.1 (hw_ne p)]

/-- The coefficients are continuous in `u`. -/
theorem continuous_gaussianCoeff {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (k : ℕ) :
    Continuous (gaussianCoeff D.A D.φ D.Q k s) := by
  have h : gaussianCoeff D.A D.φ D.Q k s = fun u => (2 * Real.pi : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..2 * Real.pi, (circleMap 0 (D.circleRadius u) t)⁻¹ ^ k *
        gaussianIntegrand D.A D.φ D.Q s u (circleMap 0 (D.circleRadius u) t) :=
    funext fun u => D.gaussianCoeff_eq_integral hs u k
  rw [h]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (u : Fin m → ℝ) (t : ℝ) => (circleMap 0 (D.circleRadius u) t)⁻¹ ^ k *
        gaussianIntegrand D.A D.φ D.Q s u (circleMap 0 (D.circleRadius u) t))
      (D.continuous_gaussianIntegrand_circle hs k) 0 (2 * Real.pi))

/-- At a fixed point `w ≠ 0` the integrand is smooth in `s`. -/
private theorem contDiffOn_gaussianIntegrand {u : Fin m → ℝ} {w : ℂ} (hw0 : w ≠ 0)
    (hw : ‖w‖ < r_θ / (1 + √(euclidSq u))) :
    ContDiffOn ℂ ∞ (fun s => gaussianIntegrand D.A D.φ D.Q s u w) (ball s₀ r_s) := by
  have hpair : ContDiffOn ℂ ∞ (fun s : Fin m → ℂ => (s, fun i => w * (u i : ℂ))) (ball s₀ r_s) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hmaps : MapsTo (fun s : Fin m → ℂ => (s, fun i => w * (u i : ℂ))) (ball s₀ r_s)
      (ball s₀ r_s ×ˢ ball 0 r_θ) := fun s hs => ⟨hs, mul_ofReal_mem_ball hw⟩
  have hA := (D.hA_smooth.of_le le_top).comp hpair hmaps
  have hφ := (D.hφ_smooth.of_le le_top).comp hpair hmaps
  have hQ : ContDiffOn ℂ ∞ (fun s => D.Q s (fun i => (u i : ℂ)) fun i => (u i : ℂ))
      (ball s₀ r_s) := (D.hQ_smooth _ _).of_le le_top
  refine (hA.mul (Complex.contDiff_exp.comp_contDiffOn
    (((hφ.sub ((contDiffOn_const (c := (1 / 2 : ℂ) * w ^ 2)).mul hQ)).div_const
      (w ^ 2)).neg))).congr fun s _ => ?_
  exact gaussianIntegrand_of_ne D.A D.φ D.Q s u hw0

/-- The coefficients are smooth in `s`. -/
theorem contDiffOn_gaussianCoeff (u : Fin m → ℝ) (k : ℕ) :
    ContDiffOn ℂ ∞ (fun s => gaussianCoeff D.A D.φ D.Q k s u) (ball s₀ r_s) := by
  set ρ := D.circleRadius u
  have hρ : 0 < ρ := D.circleRadius_pos u
  have hnorm : ∀ t : ℝ, ‖circleMap 0 ρ t‖ = ρ := fun t => by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  have hint : ContDiffOn ℂ ∞ (fun s => ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi),
      (circleMap 0 ρ t)⁻¹ ^ k * gaussianIntegrand D.A D.φ D.Q s u (circleMap 0 ρ t))
      (ball s₀ r_s) := by
    refine contDiffOn_integral_of_holomorphic isOpen_ball (fun s hs => ?_) (fun t => ?_)
      fun s₁ hs₁ => ?_
    · exact ((D.continuous_gaussianIntegrand_circle hs k).comp
        (Continuous.prodMk_right u)).aestronglyMeasurable
    · exact contDiffOn_const.mul (D.contDiffOn_gaussianIntegrand
        (D.circleMap_circleRadius_ne_zero u t) ((hnorm t).trans_lt (D.circleRadius_lt u)))
    · obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hs₁)
      refine ⟨r, hr, hsub, fun _ => ρ⁻¹ ^ k * (D.mA * Real.exp (D.cQ / 8 * euclidSq u)),
        integrableOn_const (hs := measure_Ioc_lt_top.ne), fun s hs t => ?_⟩
      rw [norm_mul, norm_pow, norm_inv, hnorm]
      exact mul_le_mul_of_nonneg_left (D.norm_gaussianIntegrand_le (hsub hs) u (hnorm t).le)
        (by positivity)
  refine ((contDiffOn_const (c := (2 * Real.pi : ℂ)⁻¹)).mul hint).congr fun s hs => ?_
  rw [D.gaussianCoeff_eq_integral hs u k, intervalIntegral.integral_of_le (by positivity)]

/-- The coefficient of order `k` has the parity of `k` in `u`. -/
theorem gaussianCoeff_neg (s : Fin m → ℂ) (u : Fin m → ℝ) (k : ℕ) :
    gaussianCoeff D.A D.φ D.Q k s (-u) = (-1) ^ k * gaussianCoeff D.A D.φ D.Q k s u := by
  have hfun : gaussianIntegrand D.A D.φ D.Q s (-u) =
      fun w => gaussianIntegrand D.A D.φ D.Q s u (-w) := by
    ext w
    simpa only [neg_neg] using D.gaussianIntegrand_neg_neg s u (-w)
  rw [gaussianCoeff, gaussianCoeff, hfun, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
  ring

/-- For real `s`, the exchange of `u` and `-u` conjugates the coefficients. -/
theorem gaussianCoeff_neg_ofReal {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s)
    (u : Fin m → ℝ) (k : ℕ) :
    gaussianCoeff D.A D.φ D.Q k (fun i => (sr i : ℂ)) (-u) =
      conj (gaussianCoeff D.A D.φ D.Q k (fun i => (sr i : ℂ)) u) := by
  have hR : 0 < r_θ / (1 + √(euclidSq u)) := div_pos D.hr_θ (by positivity)
  have h := iteratedDeriv_eq_conj hR (D.differentiableOn_gaussianIntegrand hs u)
    (by simpa only [euclidSq_neg] using D.differentiableOn_gaussianIntegrand hs (-u))
    (fun t ht => D.gaussianIntegrand_neg_ofReal hs u ht) k
  rw [gaussianCoeff, gaussianCoeff, h, map_mul, map_inv₀, map_natCast]

end GaussianData

end Percolation.Expansion
