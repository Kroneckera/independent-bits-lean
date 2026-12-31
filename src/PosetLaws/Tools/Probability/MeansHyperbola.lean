/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Means under a hyperbola

Mathlib-only tool.

Let `X` and `Y` be random variables with values in `[a, 1]`, `a ≥ 0`, such that `X Y ≤ a`. The point
`(E X, E Y)` can lie above the hyperbola `x y = a`, but only if `X` and `Y` are strongly negatively
correlated: if `Cov(X, Y) ≥ -√a σ(X) σ(Y)`, then `E X * E Y ≤ a`
(`integral_mul_integral_le_of_mul_le`).

The proof bounds `(X - a) (Y - a)` by a function of `X` and a function of `Y`: `X Y ≤ a` says that
`(X - a) (Y - a) ≤ a (1 - X) (1 - Y)`, so for all `s, t ≥ 0`
`2 s t (X - a) (Y - a) ≤ s² (1 - X) (X - a) + a t² (1 - Y) (Y - a)`. In the means the variances
cancel by the hypothesis on the covariance, and `s = E Y - a`, `t = 1 - E X` gives the claim.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PosetLaws.Tools

/-- If `x, y ∈ [a, 1]` and `x y ≤ a`, then `(x - a) (y - a)` is bounded by a sum of a function of
`x` and a function of `y`. -/
theorem two_mul_mul_sub_mul_sub_le {a x y : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a 1)
    (hy : y ∈ Set.Icc a 1) (hxy : x * y ≤ a) (s t : ℝ) :
    2 * (s * t) * ((x - a) * (y - a)) ≤
      s ^ 2 * ((1 - x) * (x - a)) + a * t ^ 2 * ((1 - y) * (y - a)) := by
  have hx0 : 0 ≤ (1 - x) * (x - a) := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hx.1)
  have hy0 : 0 ≤ (1 - y) * (y - a) := mul_nonneg (sub_nonneg.2 hy.2) (sub_nonneg.2 hy.1)
  have hP : 0 ≤ (x - a) * (y - a) := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1)
  have h1 : (x - a) * (y - a) ≤ a * ((1 - x) * (1 - y)) := by
    have : 0 ≤ (1 - a) * (a - x * y) :=
      mul_nonneg (sub_nonneg.2 (hx.1.trans hx.2)) (sub_nonneg.2 hxy)
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 : ((x - a) * (y - a)) ^ 2 ≤ a * ((1 - x) * (1 - y)) * ((x - a) * (y - a)) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 hP
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * (s * t) ^ 2)
  have h4 := four_mul_le_sq_add (s ^ 2 * ((1 - x) * (x - a))) (a * t ^ 2 * ((1 - y) * (y - a)))
  calc _ = 4 * (s * t) ^ 2 * ((x - a) * (y - a)) ^ 2 := by ring
    _ ≤ _ := h3
    _ = 4 * (s ^ 2 * ((1 - x) * (x - a))) * (a * t ^ 2 * ((1 - y) * (y - a))) := by ring
    _ ≤ _ := h4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {a : ℝ}

/-- For a variable `X` with values in `[a, 1]` the mean of `(1 - X) (X - a)`. -/
theorem integral_one_sub_mul_sub (hX : MemLp X 2 μ) :
    ∫ ω, (1 - X ω) * (X ω - a) ∂μ = (1 - μ[X]) * (μ[X] - a) - Var[X; μ] := by
  have h1 := hX.integrable one_le_two
  have h2 := hX.integrable_sq
  have : ∀ ω, (1 - X ω) * (X ω - a) = (1 + a) * X ω - X ω ^ 2 - a := fun ω => by ring
  have h3 : Integrable (fun ω => (1 + a) * X ω - X ω ^ 2) μ := (h1.const_mul _).sub h2
  simp only [this]
  rw [integral_sub h3 (integrable_const _), integral_sub (h1.const_mul _) h2, integral_const_mul, integral_const, probReal_univ, one_smul,
    variance_eq_sub hX]
  simp only [Pi.pow_apply]
  ring

/-- **Means under a hyperbola.** Let `X` and `Y` be random variables with values in `[a, 1]`,
`a ≥ 0`, such that `X Y ≤ a` and `Cov(X, Y) ≥ -√a σ(X) σ(Y)`. Then `E X * E Y ≤ a`. -/
theorem integral_mul_integral_le_of_mul_le (ha : 0 ≤ a) (hXm : AEStronglyMeasurable X μ)
    (hYm : AEStronglyMeasurable Y μ) (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a 1)
    (hY : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc a 1) (hXY : ∀ᵐ ω ∂μ, X ω * Y ω ≤ a)
    (hcov : -√a * √Var[X; μ] * √Var[Y; μ] ≤ cov[X, Y; μ]) : μ[X] * μ[Y] ≤ a := by
  have hbdd {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z μ) (hZ : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc a 1) :
      MemLp Z 2 μ :=
    MemLp.of_bound hZm 1 (hZ.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h.1], h.2⟩)
  have hmean {Z : Ω → ℝ} (hZm : AEStronglyMeasurable Z μ) (hZ : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc a 1) :
      μ[Z] ∈ Set.Icc a 1 := by
    have hi := (hbdd hZm hZ).integrable one_le_two
    constructor
    · simpa using integral_mono_ae (integrable_const a) hi (hZ.mono fun ω h => h.1)
    · simpa using integral_mono_ae hi (integrable_const 1) (hZ.mono fun ω h => h.2)
  have hX2 := hbdd hXm hX
  have hY2 := hbdd hYm hY
  obtain ⟨hx, hx1⟩ := hmean hXm hX
  obtain ⟨hy, hy1⟩ := hmean hYm hY
  set x := μ[X] with hxdef
  set y := μ[Y] with hydef
  rcases hx1.eq_or_lt with hx1 | hx1
  · -- `X = 1` almost surely, so `Y ≤ a`
    have h0 : ∫ ω, (1 - X ω) ∂μ = 0 := by
      rw [integral_sub (integrable_const _) (hX2.integrable one_le_two), integral_const,
        probReal_univ, one_smul, ← hxdef, hx1, sub_self]
    rw [integral_eq_zero_iff_of_nonneg_ae (hX.mono fun ω h => sub_nonneg.2 h.2)
      ((integrable_const _).sub (hX2.integrable one_le_two))] at h0
    rw [hx1, one_mul, hydef, ← one_smul ℝ a, ← probReal_univ (μ := μ), ← integral_const]
    refine integral_mono_ae (hY2.integrable one_le_two) (integrable_const a) ?_
    filter_upwards [h0, hXY] with ω h1 h2
    rwa [← sub_eq_zero.1 h1, one_mul] at h2
  rcases hy.eq_or_lt with hy | hy
  · rw [← hy]
    exact mul_le_of_le_one_left ha hx1.le
  set s := y - a with hs
  set t := 1 - x with ht
  have hs0 : 0 < s := sub_pos.2 hy
  have ht0 : 0 < t := sub_pos.2 hx1
  -- the means of the two sides
  have hXYi : Integrable (fun ω => X ω * Y ω) μ := hX2.integrable_mul hY2
  have hint {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) : Integrable (fun ω => (1 - Z ω) * (Z ω - a)) μ :=
    ((memLp_const 1).sub hZ).integrable_mul (hZ.sub (memLp_const a))
  have hprod : ∫ ω, (X ω - a) * (Y ω - a) ∂μ = (x - a) * (y - a) + cov[X, Y; μ] := by
    have h1 := hX2.integrable one_le_two
    have h2 := hY2.integrable one_le_two
    have : ∀ ω, (X ω - a) * (Y ω - a) = X ω * Y ω - a * X ω - a * Y ω + a ^ 2 := fun ω => by ring
    have h3 : Integrable (fun ω => X ω * Y ω - a * X ω) μ := hXYi.sub (h1.const_mul a)
    have h4 : Integrable (fun ω => X ω * Y ω - a * X ω - a * Y ω) μ := h3.sub (h2.const_mul a)
    simp only [this]
    rw [integral_add h4 (integrable_const _), integral_sub h3 (h2.const_mul a),
      integral_sub hXYi (h1.const_mul a), integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, covariance_eq_sub hX2 hY2, ← hxdef, ← hydef]
    simp only [Pi.mul_apply]
    ring
  have hmono := integral_mono_ae
    ((((hX2.sub (memLp_const a)).integrable_mul (hY2.sub (memLp_const a))).const_mul
      (2 * (s * t))))
    (((hint hX2).const_mul (s ^ 2)).add ((hint hY2).const_mul (a * t ^ 2)))
    ((hX.and (hY.and hXY)).mono fun ω h => two_mul_mul_sub_mul_sub_le ha h.1 h.2.1 h.2.2 s t)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add ((hint hX2).const_mul _) ((hint hY2).const_mul _),
    integral_const_mul, integral_const_mul, integral_one_sub_mul_sub hX2,
    integral_one_sub_mul_sub hY2, hprod, ← hxdef, ← hydef] at hmono
  -- the variances cancel
  have hvar : -(s ^ 2 * Var[X; μ] + a * t ^ 2 * Var[Y; μ]) ≤ 2 * (s * t) * cov[X, Y; μ] := by
    have h1 := mul_le_mul_of_nonneg_left hcov (by positivity : 0 ≤ 2 * (s * t))
    refine le_trans ?_ h1
    have h2 := two_mul_le_add_sq (s * √Var[X; μ]) (√a * t * √Var[Y; μ])
    simp only [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (variance_nonneg X μ),
      Real.sq_sqrt (variance_nonneg Y μ)] at h2
    linarith
  have hle : s * t * (s * (x - a)) ≤ s * t * (a * (t * (1 - y))) := by
    have e1 : 1 - x = t := rfl
    have e2 : y - a = s := rfl
    rw [e1, e2] at hmono
    linarith
  have hle' := le_of_mul_le_mul_left hle (mul_pos hs0 ht0)
  have h1a : 0 < 1 - a := by linarith
  have h3 : (1 - a) * (x * y) ≤ (1 - a) * a := by
    rw [hs, ht] at hle'
    linarith
  exact le_of_mul_le_mul_left h3 h1a

end PosetLaws.Tools
