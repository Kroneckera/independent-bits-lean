/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Percolation.Tools.Analysis.EndpointPrinciple
public import Percolation.Tools.Analysis.NegMulLog

/-!
# The entropy potential

Outline: `GUIDE.md` §7.6.

Let `u`, `δ`, `t`, `y`, `σ` be real numbers and `c₁`, `c₂` constants. The entropy potential is
`Ξ = δ (c₁ log (t / δ) + c₂ log u) - (σ - (1 - u) y)`. For a three-terminal network with the root
`a` and a root set `U`, the five numbers are `u = P(a ≁ U)`, `δ = P(a ≁ U, c ∼ U)`, the probability
`t` of `c ∼ U` after the edges at `a` have been deleted, `y = P(c ∼ U ∪ {a})`, and
`σ = P(a ∼ U, c ∼ U)`. Then `σ - (1 - u) y = v - (1 - u) δ`, where `v` is the covariance of `a ∼ U`
and `a ∼ c`, so `Ξ ≥ 0` is an upper bound for `v`.

This file contains the part of the argument that involves no networks.

* `concaveOn_entropyPotential`: if the five numbers are affine in a parameter `r ∈ [0, 1]` and
  satisfy the local inequality `u₀ ^ 2 (y₁ - y₀) ≤ u₀ δ₁ - u₁ δ₀` between their values at `r = 0`
  and `r = 1`, then `Ξ` is concave in `r`, for `c₂ > 2` and `c₁ ≥ c₂ + 1 / (c₂ - 2)`. The second
  derivative is at most `-δ Q`, where `Q` is a quadratic form that is nonnegative in the relevant
  cone (`entropyForm_nonneg`).
* `entropyPotential_scale`: closing an edge between the root and the root set with probability
  `1 - r` multiplies `Ξ` by at least `1 - r`.
* `entropyPotential_self_nonneg`: the value of `Ξ` when `c` is a root.

The source is Lemma 2 of the entropy bound for three-terminal laws of bond percolation.
-/

@[expose] public section

open Real Set

namespace Percolation

/-- The entropy potential `δ (c₁ log (t / δ) + c₂ log u) - (σ - (1 - u) y)`. With the convention
`log 0 = 0` it vanishes for `δ = 0` up to the term `σ - (1 - u) y`. -/
noncomputable def entropyPotential (c₁ c₂ u δ t y σ : ℝ) : ℝ :=
  δ * (c₁ * log (t / δ) + c₂ * log u) - (σ - (1 - u) * y)

/-- Unfolding of `entropyPotential`. -/
theorem entropyPotential_def (c₁ c₂ u δ t y σ : ℝ) : entropyPotential c₁ c₂ u δ t y σ =
    δ * (c₁ * log (t / δ) + c₂ * log u) - (σ - (1 - u) * y) :=
  rfl

/-- The potential at zero defect. -/
@[simp]
theorem entropyPotential_zero (c₁ c₂ u t y σ : ℝ) :
    entropyPotential c₁ c₂ u 0 t y σ = (1 - u) * y - σ := by
  simp [entropyPotential]

/-! ### The quadratic form -/

/-- `entropyForm_nonneg` for the least admissible `c₁`. -/
private theorem entropyForm_aux {c₂ A T D : ℝ} (hc₂ : 2 < c₂) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    0 ≤ (c₂ - 1) ^ 2 / (c₂ - 2) * (T - D + A) ^ 2 + c₂ * A * (2 * D - A) - 2 * A * D := by
  have hγ : 0 < c₂ - 2 := sub_pos.2 hc₂
  have hq : 0 ≤ (c₂ - 1) ^ 2 / (c₂ - 2) := div_nonneg (sq_nonneg _) hγ.le
  rcases le_total D A with h | h
  · have e : (c₂ - 1) ^ 2 / (c₂ - 2) * (T - D + A) ^ 2 + c₂ * A * (2 * D - A) - 2 * A * D =
        (A - (c₂ - 1) * D) ^ 2 / (c₂ - 2) +
          (c₂ - 1) ^ 2 / (c₂ - 2) * (T ^ 2 + 2 * T * (A - D)) := by
      field_simp
      ring
    have h1 : 0 ≤ T ^ 2 + 2 * T * (A - D) :=
      add_nonneg (sq_nonneg T) (mul_nonneg (mul_nonneg zero_le_two hT) (sub_nonneg.2 h))
    rw [e]
    exact add_nonneg (div_nonneg (sq_nonneg _) hγ.le) (mul_nonneg hq h1)
  · have e : (c₂ - 1) ^ 2 / (c₂ - 2) * (T - D + A) ^ 2 + c₂ * A * (2 * D - A) - 2 * A * D =
        (c₂ - 1) ^ 2 / (c₂ - 2) * (T - D + A) ^ 2 +
          (2 * (c₂ - 1) * A * (D - A) + (c₂ - 2) * A ^ 2) := by
      ring
    have h2 : 0 ≤ 2 * (c₂ - 1) * A * (D - A) + (c₂ - 2) * A ^ 2 := by
      have h3 : 0 ≤ 2 * (c₂ - 1) := by linarith
      have h4 : 0 ≤ (c₂ - 2) * A ^ 2 := mul_nonneg hγ.le (sq_nonneg A)
      exact add_nonneg (mul_nonneg (mul_nonneg h3 hA) (sub_nonneg.2 h)) h4
    rw [e]
    exact add_nonneg (mul_nonneg hq (sq_nonneg _)) h2

/-- **The quadratic form of the potential.** For `A, T ≥ 0`, `c₂ > 2` and
`c₁ ≥ c₂ + 1 / (c₂ - 2)`, the form `c₁ (T - D + A) ^ 2 + c₂ A (2 D - A) - 2 A D` is nonnegative.
With `γ = c₂ - 2` and `c₀ = c₂ + 1 / γ` it is a nonnegative multiple of `(T - D + A) ^ 2` plus
`(A - (1 + γ) D) ^ 2 / γ + c₀ (T ^ 2 + 2 T (A - D))` when `D ≤ A`, and plus
`c₀ (T - D + A) ^ 2 + 2 (1 + γ) A (D - A) + γ A ^ 2` when `D ≥ A`. -/
theorem entropyForm_nonneg {c₁ c₂ A T D : ℝ} (hc₂ : 2 < c₂) (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁)
    (hA : 0 ≤ A) (hT : 0 ≤ T) :
    0 ≤ c₁ * (T - D + A) ^ 2 + c₂ * A * (2 * D - A) - 2 * A * D := by
  have hne : c₂ - 2 ≠ 0 := (sub_pos.2 hc₂).ne'
  have hc0 : c₂ + 1 / (c₂ - 2) = (c₂ - 1) ^ 2 / (c₂ - 2) := by
    field_simp
    ring
  have hc₁' : (c₂ - 1) ^ 2 / (c₂ - 2) ≤ c₁ := by
    rw [← hc0]
    exact hc₁
  have h1 := mul_le_mul_of_nonneg_right hc₁' (sq_nonneg (T - D + A))
  linarith [entropyForm_aux (D := D) hc₂ hA hT]

/-- **The second derivative of the potential is nonpositive.** At a point where `δ, t, u > 0`, let
`δ'`, `t'`, `u'`, `y'` be the derivatives of the affine functions `δ`, `t`, `u`, `y`. If `t' ≥ 0`,
`u' ≤ 0` and `u ^ 2 y' ≤ u δ' - δ u'`, then the second derivative of the potential is
nonpositive. -/
theorem entropy_deriv2_nonpos {c₁ c₂ δ t u δ' t' u' y' : ℝ} (hc₂ : 2 < c₂)
    (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁) (hδ : 0 < δ) (ht : 0 < t) (hu : 0 < u) (ht' : 0 ≤ t')
    (hu' : u' ≤ 0) (hloc : u ^ 2 * y' ≤ u * δ' - δ * u') :
    c₁ * (2 * δ' * t' / t - δ * t' ^ 2 / t ^ 2 - δ' ^ 2 / δ) +
      c₂ * (2 * δ' * u' / u - δ * u' ^ 2 / u ^ 2) - 2 * u' * y' ≤ 0 := by
  have hu0 : u ≠ 0 := hu.ne'
  have hδ0 : δ ≠ 0 := hδ.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hA : 0 ≤ -u' / u := div_nonneg (by linarith) hu.le
  have hT : 0 ≤ t' / t := div_nonneg ht' ht.le
  have e1 : 2 * δ' * t' / t - δ * t' ^ 2 / t ^ 2 - δ' ^ 2 / δ =
      -δ * (t' / t - (δ' / δ - u' / u) + -u' / u) ^ 2 := by
    field_simp
    ring
  have e2 : 2 * δ' * u' / u - δ * u' ^ 2 / u ^ 2 =
      -δ * (-u' / u * (2 * (δ' / δ - u' / u) - -u' / u)) := by
    field_simp
    ring
  have h3 : -2 * u' * y' ≤ 2 * (-u' / u) * δ * (δ' / δ - u' / u) := by
    have e3 : 2 * (-u' / u) * δ * (δ' / δ - u' / u) = -2 * u' * (u * δ' - δ * u') / u ^ 2 := by
      field_simp
    rw [e3, le_div_iff₀ (pow_pos hu 2)]
    linarith only [mul_nonneg (neg_nonneg.2 hu') (sub_nonneg.2 hloc)]
  have key := entropyForm_nonneg (D := δ' / δ - u' / u) hc₂ hc₁ hA hT
  have h4 := mul_nonneg hδ.le key
  rw [e1, e2]
  linarith only [h3, h4]

/-! ### Continuity at the boundary -/

/-- For `0 ≤ δ ≤ t`, the term `δ log (t / δ)` is `δ log t + negMulLog δ`. -/
theorem mul_log_div_eq {δ t : ℝ} (hδ : 0 ≤ δ) (hδt : δ ≤ t) :
    δ * log (t / δ) = δ * log t + negMulLog δ := by
  rcases hδ.eq_or_lt with rfl | hpos
  · simp
  · have ht : 0 < t := hpos.trans_le hδt
    rw [Real.log_div ht.ne' hpos.ne', Real.negMulLog]
    ring

/-! ### Concavity along an edge -/

section Concave

variable {c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁ : ℝ}

/-- The potential along the segment between two values of the five numbers. -/
private noncomputable def potentialLine (c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁ : ℝ) (r : ℝ) : ℝ :=
  entropyPotential c₁ c₂ ((1 - r) * u₀ + r * u₁) ((1 - r) * d₀ + r * d₁) ((1 - r) * t₀ + r * t₁)
    ((1 - r) * y₀ + r * y₁) ((1 - r) * σ₀ + r * σ₁)

/-- At zero defect the potential is affine along the segment. -/
private theorem concaveOn_potentialLine_of_zero (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₀) (hy : y₀ ≤ y₁)
    (hloc : u₀ ^ 2 * (y₁ - y₀) ≤ 0) :
    ConcaveOn ℝ (Icc 0 1) (potentialLine c₁ c₂ u₀ u₁ 0 0 t₀ t₁ y₀ y₁ σ₀ σ₁) := by
  have key : (u₁ - u₀) * (y₁ - y₀) = 0 := by
    rcases (hu₁.trans hu).eq_or_lt with h | h
    · have hu1 : u₁ = 0 := by linarith
      simp [hu1, h.symm]
    · have hΔ : y₁ - y₀ ≤ 0 := by
        by_contra hc
        have := mul_pos (pow_pos h 2) (not_le.1 hc)
        linarith
      rw [le_antisymm hΔ (sub_nonneg.2 hy), mul_zero]
  have hf : ∀ r : ℝ, potentialLine c₁ c₂ u₀ u₁ 0 0 t₀ t₁ y₀ y₁ σ₀ σ₁ r =
      ((1 - u₀) * y₀ - σ₀) + ((1 - u₁) * y₁ - (1 - u₀) * y₀ - (σ₁ - σ₀)) * r := by
    intro r
    simp only [potentialLine, mul_zero, add_zero, entropyPotential_zero]
    linear_combination (r - r ^ 2) * key
  refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul, hf]
  apply le_of_eq
  linear_combination ((1 - u₀) * y₀ - σ₀) * hab

/-- For `a, b ≥ 0`, the segment value `(1 - r) a + r b` is nonnegative for `r ∈ [0, 1]`. -/
private theorem affineSeg_nonneg {a b r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ (1 - r) * a + r * b :=
  add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) ha) (mul_nonneg hr.1 hb)

/-- The segment value `(1 - r) a + r b` is monotone in the endpoint values, for `r ∈ [0, 1]`. -/
private theorem affineSeg_le {a b c d r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hac : a ≤ c)
    (hbd : b ≤ d) : (1 - r) * a + r * b ≤ (1 - r) * c + r * d :=
  add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.2 hr.2))
    (mul_le_mul_of_nonneg_left hbd hr.1)

/-- The segment value `(1 - r) a + r b` is continuous on `[0, 1]`. -/
private theorem continuousOn_affineSeg (a b : ℝ) :
    ContinuousOn (fun r : ℝ => (1 - r) * a + r * b) (Icc 0 1) := by
  have h : Continuous fun r : ℝ => (1 - r) * a + r * b := by fun_prop
  exact h.continuousOn

/-- Closing the defect term: `δ (c₁ log (t / δ) + c₂ log u)` is split for `0 ≤ δ ≤ t`. -/
private theorem entropyPotential_eq_split {c₁ c₂ u δ t y σ : ℝ} (hδ : 0 ≤ δ) (hδt : δ ≤ t) :
    entropyPotential c₁ c₂ u δ t y σ =
      c₁ * (δ * log t + negMulLog δ) + c₂ * (δ * log u) - (σ - (1 - u) * y) := by
  have h : δ * (c₁ * log (t / δ) + c₂ * log u) = c₁ * (δ * log (t / δ)) + c₂ * (δ * log u) := by
    ring
  rw [entropyPotential_def, h, mul_log_div_eq hδ hδt]

/-- The potential is continuous on the segment. -/
private theorem continuousOn_potentialLine (hu : u₁ ≤ u₀) (hu₀ : u₀ ≤ 1)
    (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hdu₀ : d₀ ≤ u₀) (hdu₁ : d₁ ≤ u₁)
    (hdt₀ : d₀ ≤ t₀) (hdt₁ : d₁ ≤ t₁) :
    ContinuousOn (potentialLine c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁) (Icc 0 1) := by
  have hu₁' : u₁ ≤ 1 := hu.trans hu₀
  have ht₀ : t₀ ≤ 1 := ht.trans ht₁
  have hfg_dt : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - r) * d₀ + r * d₁ ∧
      (1 - r) * d₀ + r * d₁ ≤ (1 - r) * t₀ + r * t₁ ∧ (1 - r) * t₀ + r * t₁ ≤ 1 := fun r hr =>
    ⟨affineSeg_nonneg hr hd₀ hd₁, affineSeg_le hr hdt₀ hdt₁,
      (affineSeg_le hr ht₀ ht₁).trans_eq (by ring)⟩
  have hfg_du : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - r) * d₀ + r * d₁ ∧
      (1 - r) * d₀ + r * d₁ ≤ (1 - r) * u₀ + r * u₁ ∧ (1 - r) * u₀ + r * u₁ ≤ 1 := fun r hr =>
    ⟨affineSeg_nonneg hr hd₀ hd₁, affineSeg_le hr hdu₀ hdu₁,
      (affineSeg_le hr hu₀ hu₁').trans_eq (by ring)⟩
  have hA : ContinuousOn (fun r : ℝ => ((1 - r) * d₀ + r * d₁) * log ((1 - r) * t₀ + r * t₁))
      (Icc 0 1) :=
    continuousOn_mul_log (continuousOn_affineSeg d₀ d₁) (continuousOn_affineSeg t₀ t₁) hfg_dt
  have hB : ContinuousOn (fun r : ℝ => negMulLog ((1 - r) * d₀ + r * d₁)) (Icc 0 1) :=
    Real.continuous_negMulLog.comp_continuousOn (continuousOn_affineSeg d₀ d₁)
  have hC : ContinuousOn (fun r : ℝ => ((1 - r) * d₀ + r * d₁) * log ((1 - r) * u₀ + r * u₁))
      (Icc 0 1) :=
    continuousOn_mul_log (continuousOn_affineSeg d₀ d₁) (continuousOn_affineSeg u₀ u₁) hfg_du
  have hD : ContinuousOn
      (fun r : ℝ => (1 - r) * σ₀ + r * σ₁ - (1 - ((1 - r) * u₀ + r * u₁)) * ((1 - r) * y₀ + r * y₁))
      (Icc 0 1) := by
    have h : Continuous fun r : ℝ =>
        (1 - r) * σ₀ + r * σ₁ - (1 - ((1 - r) * u₀ + r * u₁)) * ((1 - r) * y₀ + r * y₁) := by
      fun_prop
    exact h.continuousOn
  have hcomb : ContinuousOn (fun r : ℝ =>
      c₁ * (((1 - r) * d₀ + r * d₁) * log ((1 - r) * t₀ + r * t₁)
        + negMulLog ((1 - r) * d₀ + r * d₁))
        + c₂ * (((1 - r) * d₀ + r * d₁) * log ((1 - r) * u₀ + r * u₁))
        - ((1 - r) * σ₀ + r * σ₁ - (1 - ((1 - r) * u₀ + r * u₁)) * ((1 - r) * y₀ + r * y₁)))
      (Icc 0 1) :=
    ((continuousOn_const.mul (hA.add hB)).add (continuousOn_const.mul hC)).sub hD
  exact hcomb.congr fun r hr => entropyPotential_eq_split (affineSeg_nonneg hr hd₀ hd₁)
    (affineSeg_le hr hdt₀ hdt₁)

/-- The first derivative of the potential along the segment, where `δ, t, u > 0`. -/
private noncomputable def potentialLine' (c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁ : ℝ) (r : ℝ) : ℝ :=
  let δ := (1 - r) * d₀ + r * d₁
  let t := (1 - r) * t₀ + r * t₁
  let u := (1 - r) * u₀ + r * u₁
  let y := (1 - r) * y₀ + r * y₁
  c₁ * ((d₁ - d₀) * log t + δ * (t₁ - t₀) / t - (d₁ - d₀) * log δ - (d₁ - d₀)) +
    c₂ * ((d₁ - d₀) * log u + δ * (u₁ - u₀) / u) - (σ₁ - σ₀) - (u₁ - u₀) * y +
      (1 - u) * (y₁ - y₀)

/-- The second derivative of the potential along the segment, where `δ, t, u > 0`. -/
private noncomputable def potentialLine'' (c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ : ℝ) (r : ℝ) : ℝ :=
  let δ := (1 - r) * d₀ + r * d₁
  let t := (1 - r) * t₀ + r * t₁
  let u := (1 - r) * u₀ + r * u₁
  c₁ * (2 * (d₁ - d₀) * (t₁ - t₀) / t - δ * (t₁ - t₀) ^ 2 / t ^ 2 - (d₁ - d₀) ^ 2 / δ) +
    c₂ * (2 * (d₁ - d₀) * (u₁ - u₀) / u - δ * (u₁ - u₀) ^ 2 / u ^ 2) -
      2 * (u₁ - u₀) * (y₁ - y₀)

/-- The first derivative, at a point where `δ, t, u > 0`. -/
private theorem hasDerivAt_potentialLine {r : ℝ} (hδ : 0 < (1 - r) * d₀ + r * d₁)
    (ht : 0 < (1 - r) * t₀ + r * t₁) (hu : 0 < (1 - r) * u₀ + r * u₁) :
    HasDerivAt (potentialLine c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁)
      (potentialLine' c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁ r) r := by
  have hδ' := hasDerivAt_affineSegment d₀ d₁ r
  have ht' := hasDerivAt_affineSegment t₀ t₁ r
  have hu' := hasDerivAt_affineSegment u₀ u₁ r
  have hy' := hasDerivAt_affineSegment y₀ y₁ r
  have hσ' := hasDerivAt_affineSegment σ₀ σ₁ r
  have hdiv : HasDerivAt (fun y : ℝ => ((1 - y) * t₀ + y * t₁) / ((1 - y) * d₀ + y * d₁))
      (((t₁ - t₀) * ((1 - r) * d₀ + r * d₁) - ((1 - r) * t₀ + r * t₁) * (d₁ - d₀)) /
        ((1 - r) * d₀ + r * d₁) ^ 2) r := ht'.div hδ' hδ.ne'
  have hlog1 := hdiv.log (div_pos ht hδ).ne'
  have hlogu := hu'.log hu.ne'
  have hint := hδ'.mul ((hlog1.const_mul c₁).add (hlogu.const_mul c₂))
  have hfin := hint.sub (hσ'.sub ((hu'.const_sub 1).mul hy'))
  refine hfin.congr_deriv ?_
  simp only [Pi.add_apply, potentialLine']
  rw [Real.log_div ht.ne' hδ.ne']
  have h1 := hδ.ne'
  have h2 := ht.ne'
  have h3 := hu.ne'
  generalize (1 - r) * d₀ + r * d₁ = δ at h1 ⊢
  generalize (1 - r) * t₀ + r * t₁ = t at h2 ⊢
  generalize (1 - r) * u₀ + r * u₁ = u at h3 ⊢
  generalize (1 - r) * y₀ + r * y₁ = y
  field_simp
  ring

/-- The second derivative, at a point where `δ, t, u > 0`. -/
private theorem hasDerivAt_potentialLine' {r : ℝ} (hδ : 0 < (1 - r) * d₀ + r * d₁)
    (ht : 0 < (1 - r) * t₀ + r * t₁) (hu : 0 < (1 - r) * u₀ + r * u₁) :
    HasDerivAt (potentialLine' c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁)
      (potentialLine'' c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ r) r := by
  have hδ' := hasDerivAt_affineSegment d₀ d₁ r
  have ht' := hasDerivAt_affineSegment t₀ t₁ r
  have hu' := hasDerivAt_affineSegment u₀ u₁ r
  have hy' := hasDerivAt_affineSegment y₀ y₁ r
  have hlt := ht'.log ht.ne'
  have hlδ := hδ'.log hδ.ne'
  have hlu := hu'.log hu.ne'
  have hdt : HasDerivAt (fun y : ℝ => ((1 - y) * d₀ + y * d₁) * (t₁ - t₀) / ((1 - y) * t₀ + y * t₁))
      (((d₁ - d₀) * (t₁ - t₀) * ((1 - r) * t₀ + r * t₁) -
        ((1 - r) * d₀ + r * d₁) * (t₁ - t₀) * (t₁ - t₀)) / ((1 - r) * t₀ + r * t₁) ^ 2) r :=
    (hδ'.mul_const (t₁ - t₀)).div ht' ht.ne'
  have hdu : HasDerivAt (fun y : ℝ => ((1 - y) * d₀ + y * d₁) * (u₁ - u₀) / ((1 - y) * u₀ + y * u₁))
      (((d₁ - d₀) * (u₁ - u₀) * ((1 - r) * u₀ + r * u₁) -
        ((1 - r) * d₀ + r * d₁) * (u₁ - u₀) * (u₁ - u₀)) / ((1 - r) * u₀ + r * u₁) ^ 2) r :=
    (hδ'.mul_const (u₁ - u₀)).div hu' hu.ne'
  have C1 := (((hlt.const_mul (d₁ - d₀)).add hdt).sub (hlδ.const_mul (d₁ - d₀))).sub_const
    (d₁ - d₀)
  have C2 := (hlu.const_mul (d₁ - d₀)).add hdu
  have Q := ((((C1.const_mul c₁).add (C2.const_mul c₂)).sub_const (σ₁ - σ₀)).sub
    (hy'.const_mul (u₁ - u₀))).add ((hu'.const_sub 1).mul_const (y₁ - y₀))
  refine Q.congr_deriv ?_
  simp only [potentialLine'']
  have h1 := hδ.ne'
  have h2 := ht.ne'
  have h3 := hu.ne'
  generalize (1 - r) * d₀ + r * d₁ = δ at h1 ⊢
  generalize (1 - r) * t₀ + r * t₁ = t at h2 ⊢
  generalize (1 - r) * u₀ + r * u₁ = u at h3 ⊢
  generalize (1 - r) * y₀ + r * y₁ = y
  field_simp
  ring

/-- Where the defect is positive inside the segment, the second derivative is nonpositive. -/
private theorem concaveOn_potentialLine_of_pos (hc₂ : 2 < c₂) (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁)
    (hu : u₁ ≤ u₀) (hu₀ : u₀ ≤ 1) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 ≤ d₁) (hdu₀ : d₀ ≤ u₀) (hdu₁ : d₁ ≤ u₁) (hdt₀ : d₀ ≤ t₀) (hdt₁ : d₁ ≤ t₁)
    (hy : y₀ ≤ y₁) (hloc : u₀ ^ 2 * (y₁ - y₀) ≤ u₀ * d₁ - u₁ * d₀) (hpos : 0 < d₀ ∨ 0 < d₁) :
    ConcaveOn ℝ (Icc 0 1) (potentialLine c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁) := by
  -- at an inner point the defect, and hence `t` and `u`, are positive
  have hpos' : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < (1 - r) * d₀ + r * d₁ ∧ 0 < (1 - r) * t₀ + r * t₁ ∧
      0 < (1 - r) * u₀ + r * u₁ := fun r ⟨hr0, hr1⟩ => by
    have h1r : 0 < 1 - r := sub_pos.2 hr1
    have hδ : 0 < (1 - r) * d₀ + r * d₁ := by
      rcases hpos with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h1r h) (mul_nonneg hr0.le hd₁)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1r.le hd₀) (mul_pos hr0 h)
    refine ⟨hδ, hδ.trans_le ?_, hδ.trans_le ?_⟩
    · exact affineSeg_le ⟨hr0.le, hr1.le⟩ hdt₀ hdt₁
    · exact affineSeg_le ⟨hr0.le, hr1.le⟩ hdu₀ hdu₁
  rw [← interior_Icc] at hpos'
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (continuousOn_potentialLine hu hu₀ ht ht₁ hd₀ hd₁ hdu₀ hdu₁ hdt₀ hdt₁)
    (fun r hr => (hasDerivAt_potentialLine (hpos' r hr).1 (hpos' r hr).2.1
      (hpos' r hr).2.2).hasDerivWithinAt)
    (fun r hr => (hasDerivAt_potentialLine' (σ₀ := σ₀) (σ₁ := σ₁) (hpos' r hr).1 (hpos' r hr).2.1
      (hpos' r hr).2.2).hasDerivWithinAt) fun r hr => ?_
  obtain ⟨hδ, htr, hur⟩ := hpos' r hr
  rw [interior_Icc] at hr
  -- the local inequality at `r`: the Wronskian `u δ' - δ u'` does not depend on `r`
  have hu_le : (1 - r) * u₀ + r * u₁ ≤ u₀ := by nlinarith [hr.1, hr.2]
  have hloc' : ((1 - r) * u₀ + r * u₁) ^ 2 * (y₁ - y₀) ≤
      ((1 - r) * u₀ + r * u₁) * (d₁ - d₀) - ((1 - r) * d₀ + r * d₁) * (u₁ - u₀) := by
    have hsq : ((1 - r) * u₀ + r * u₁) ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hur.le hu_le 2
    calc ((1 - r) * u₀ + r * u₁) ^ 2 * (y₁ - y₀) ≤ u₀ ^ 2 * (y₁ - y₀) :=
          mul_le_mul_of_nonneg_right hsq (sub_nonneg.2 hy)
      _ ≤ u₀ * d₁ - u₁ * d₀ := hloc
      _ = _ := by ring
  exact entropy_deriv2_nonpos hc₂ hc₁ hδ htr hur (sub_nonneg.2 ht) (sub_nonpos.2 hu) hloc'

/-- **Concavity of the potential along an edge** (Lemma 2 of the source). Let the five numbers be
affine in `r ∈ [0, 1]`, with the values `u₀, d₀, t₀, y₀, σ₀` at `r = 0` and `u₁, d₁, t₁, y₁, σ₁` at
`r = 1`. Suppose that `u` decreases and `t`, `y` increase, that `0 ≤ δ ≤ u ≤ 1` and
`δ ≤ t ≤ 1` at both ends, and that the local inequality `u₀ ^ 2 (y₁ - y₀) ≤ u₀ δ₁ - u₁ δ₀` holds.
Then the potential is a concave function of `r` for `c₂ > 2` and `c₁ ≥ c₂ + 1 / (c₂ - 2)`. -/
theorem concaveOn_entropyPotential (hc₂ : 2 < c₂) (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁)
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₀) (hu₀ : u₀ ≤ 1) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 ≤ d₁) (hdu₀ : d₀ ≤ u₀) (hdu₁ : d₁ ≤ u₁) (hdt₀ : d₀ ≤ t₀) (hdt₁ : d₁ ≤ t₁)
    (hy : y₀ ≤ y₁) (hloc : u₀ ^ 2 * (y₁ - y₀) ≤ u₀ * d₁ - u₁ * d₀) :
    ConcaveOn ℝ (Icc 0 1) fun r => entropyPotential c₁ c₂ ((1 - r) * u₀ + r * u₁)
      ((1 - r) * d₀ + r * d₁) ((1 - r) * t₀ + r * t₁) ((1 - r) * y₀ + r * y₁)
      ((1 - r) * σ₀ + r * σ₁) := by
  change ConcaveOn ℝ (Icc 0 1) (potentialLine c₁ c₂ u₀ u₁ d₀ d₁ t₀ t₁ y₀ y₁ σ₀ σ₁)
  by_cases hpos : 0 < d₀ ∨ 0 < d₁
  · exact concaveOn_potentialLine_of_pos hc₂ hc₁ hu hu₀ ht ht₁ hd₀ hd₁ hdu₀ hdu₁ hdt₀ hdt₁ hy
      hloc hpos
  · obtain ⟨h0, h1⟩ := not_or.1 hpos
    obtain rfl : d₀ = 0 := le_antisymm (not_lt.1 h0) hd₀
    obtain rfl : d₁ = 0 := le_antisymm (not_lt.1 h1) hd₁
    exact concaveOn_potentialLine_of_zero hu₁ hu hy (by simpa using hloc)

/-- **The step of the induction along an edge.** Under the hypotheses of
`concaveOn_entropyPotential`, if the potential is nonnegative at both ends of the segment, then it
is nonnegative at every point of the segment. -/
theorem entropyPotential_nonneg_of_ends (hc₂ : 2 < c₂) (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁)
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₀) (hu₀ : u₀ ≤ 1) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ 1) (hd₀ : 0 ≤ d₀)
    (hd₁ : 0 ≤ d₁) (hdu₀ : d₀ ≤ u₀) (hdu₁ : d₁ ≤ u₁) (hdt₀ : d₀ ≤ t₀) (hdt₁ : d₁ ≤ t₁)
    (hy : y₀ ≤ y₁) (hloc : u₀ ^ 2 * (y₁ - y₀) ≤ u₀ * d₁ - u₁ * d₀)
    (h₀ : 0 ≤ entropyPotential c₁ c₂ u₀ d₀ t₀ y₀ σ₀)
    (h₁ : 0 ≤ entropyPotential c₁ c₂ u₁ d₁ t₁ y₁ σ₁) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ entropyPotential c₁ c₂ ((1 - r) * u₀ + r * u₁) ((1 - r) * d₀ + r * d₁)
      ((1 - r) * t₀ + r * t₁) ((1 - r) * y₀ + r * y₁) ((1 - r) * σ₀ + r * σ₁) := by
  have hc := concaveOn_entropyPotential hc₂ hc₁ hu₁ hu hu₀ ht ht₁ hd₀ hd₁ hdu₀ hdu₁ hdt₀ hdt₁ hy
    hloc (σ₀ := σ₀) (σ₁ := σ₁)
  have key := hc.2 (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, one_mul, zero_mul, add_zero,
    sub_self] at key
  refine le_trans ?_ key
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) h₀) (mul_nonneg hr.1 h₁)

end Concave

/-! ### Two special values -/

/-- **An edge from the root to a root.** If the edge is open with probability `r`, then `u`, `δ`
and `σ - y` are multiplied by `1 - r`, while `t` and `y` do not change. The potential is then at
least `1 - r` times its value without the edge, because `c₁ ≥ c₂`. -/
theorem entropyPotential_scale {c₁ c₂ r u δ t y σ : ℝ} (hc : c₂ ≤ c₁) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ : 0 ≤ δ) (hδu : δ ≤ u) (hδt : δ ≤ t) :
    (1 - r) * entropyPotential c₁ c₂ u δ t y σ ≤
      entropyPotential c₁ c₂ ((1 - r) * u) ((1 - r) * δ) t y ((1 - r) * σ + r * y) := by
  rcases eq_or_lt_of_le hδ with rfl | hδpos
  · apply le_of_eq
    simp only [entropyPotential]
    ring
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · apply le_of_eq
    simp only [entropyPotential]
    ring
  have h1r : 0 < 1 - r := sub_pos.2 hr1'
  have hu : 0 < u := hδpos.trans_le hδu
  have ht : 0 < t := hδpos.trans_le hδt
  have hL : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1r.le (by linarith)
  have e1 : log (t / ((1 - r) * δ)) = log t - log (1 - r) - log δ := by
    rw [Real.log_div ht.ne' (mul_pos h1r hδpos).ne', Real.log_mul h1r.ne' hδpos.ne']
    ring
  have e2 : log (t / δ) = log t - log δ := Real.log_div ht.ne' hδpos.ne'
  have e3 : log ((1 - r) * u) = log (1 - r) + log u := Real.log_mul h1r.ne' hu.ne'
  have key : entropyPotential c₁ c₂ ((1 - r) * u) ((1 - r) * δ) t y ((1 - r) * σ + r * y) -
      (1 - r) * entropyPotential c₁ c₂ u δ t y σ = (1 - r) * δ * (c₂ - c₁) * log (1 - r) := by
    simp only [entropyPotential]
    rw [e1, e2, e3]
    ring
  have hprod : 0 ≤ (1 - r) * δ * ((c₂ - c₁) * log (1 - r)) :=
    mul_nonneg (mul_nonneg h1r.le hδpos.le) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hc) hL)
  linarith [key, hprod]

/-- **The terminal `c` is a root.** Then `δ = u`, `t = y = 1` and `σ = 1 - u`, and the potential is
`(c₁ - c₂) u log (1 / u) ≥ 0`. -/
theorem entropyPotential_self_nonneg {c₁ c₂ u : ℝ} (hc : c₂ ≤ c₁) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ entropyPotential c₁ c₂ u u 1 1 (1 - u) := by
  have e : entropyPotential c₁ c₂ u u 1 1 (1 - u) = (c₁ - c₂) * negMulLog u := by
    simp only [entropyPotential, one_div, Real.log_inv, Real.negMulLog]
    ring
  rw [e]
  exact mul_nonneg (sub_nonneg.2 hc) (Real.negMulLog_nonneg hu0 hu1)

end Percolation
