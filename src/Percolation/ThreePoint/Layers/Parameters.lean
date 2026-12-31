/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Percolation.ThreePoint.Layers.Bounds
public import Percolation.Tools.Analysis.SequenceSlope

/-!
# Parameters of the layered network

Let `α > 0`, `0 < q < 1` and `μ > 0` satisfy `α q cosh μ = 1` and `q * exp (α (1 - q)) < 1`. For a
large number `D` take the layered network with `D ^ 3` layers and `n = D ^ 8` vertices in each of
them. The edges are open with probability `r = α / (2 n)`, and the contacts are closed with
probability `g = q / (1 - r + r q) ^ (2 n)`.

`LayerParams.eventually`: for large `D` these numbers, the lower value `q` and the upper value
`q + D ^ (-4)` for the probability of missing the root, and the rates `μ + D ^ (-2)` and
`μ - D ^ (-2)` satisfy the conditions in `LayerParams`. That the small margins are enough follows
from the first derivatives of the quantities in question.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace Percolation.LayerParams

/-! ### The parameters -/

/-- The probability of an edge between neighboring layers with `D ^ 8` vertices. -/
noncomputable def edgeProb (α : ℝ) (D : ℕ) : ℝ := α / 2 * ((D : ℝ)⁻¹) ^ 8

/-- The probability that an edge is closed or its end misses the root. -/
noncomputable def missEdgeProb (α q : ℝ) (D : ℕ) : ℝ := 1 - edgeProb α D + edgeProb α D * q

/-- The probability that a contact is closed. -/
noncomputable def contactProb (α q : ℝ) (D : ℕ) : ℝ := q / missEdgeProb α q D ^ (2 * D ^ 8)

/-- The upper value for the probability of missing the root. -/
noncomputable def upperProb (q : ℝ) (D : ℕ) : ℝ := q + ((D : ℝ)⁻¹) ^ 4

/-- The correction at the target. -/
noncomputable def correction (α q μ : ℝ) (D : ℕ) : ℝ :=
  4 * greenConst (μ + ((D : ℝ)⁻¹) ^ 2) (D ^ 3) * (edgeProb α D * q / missEdgeProb α q D) *
    (D ^ 2 : ℕ)

variable {α q μ : ℝ}

/-- Powers of `1 / D` tend to zero. -/
theorem tendsto_inv_pow {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun D : ℕ => ((D : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow k
  rwa [zero_pow hk] at h

private theorem eventually_pos_inv_pow (k : ℕ) : ∀ᶠ D : ℕ in atTop, 0 < ((D : ℝ)⁻¹) ^ k := by
  filter_upwards [eventually_gt_atTop 0] with D hD
  positivity

/-- The edges are closed in the limit. -/
theorem tendsto_edgeProb (α : ℝ) : Tendsto (edgeProb α) atTop (𝓝 0) := by
  have h := (tendsto_inv_pow (k := 8) (by norm_num)).const_mul (α / 2)
  rwa [mul_zero] at h

/-- An edge is of no use in the limit. -/
theorem tendsto_missEdgeProb (α q : ℝ) : Tendsto (missEdgeProb α q) atTop (𝓝 1) := by
  have h := ((tendsto_edgeProb α).const_sub 1).add ((tendsto_edgeProb α).mul_const q)
  rwa [sub_zero, zero_mul, add_zero] at h

/-- The upper value tends to the lower one. -/
theorem tendsto_upperProb (q : ℝ) : Tendsto (upperProb q) atTop (𝓝 q) := by
  have h := (tendsto_inv_pow (k := 4) (by norm_num)).const_add q
  rwa [add_zero] at h

/-- The number of neighbors times the probability of an edge is `α`. -/
theorem two_mul_edgeProb (α : ℝ) {D : ℕ} (hD : D ≠ 0) :
    2 * ((D ^ 8 : ℕ) : ℝ) * edgeProb α D = α := by
  have : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  rw [edgeProb]
  push_cast
  field_simp

/-- The contacts are closed with a probability that tends to `q * exp (α (1 - q))`. -/
theorem tendsto_contactProb (α q : ℝ) :
    Tendsto (contactProb α q) atTop (𝓝 (q * exp (α * (1 - q)))) := by
  have hN : Tendsto (fun D : ℕ => 2 * D ^ 8) atTop atTop :=
    tendsto_atTop_mono (fun D => (Nat.le_self_pow (n := 8) (by norm_num) D).trans
      (Nat.le_mul_of_pos_left _ two_pos)) tendsto_id
  have h := (Real.tendsto_one_add_div_pow_exp (-(α * (1 - q)))).comp hN
  have h' := (tendsto_const_nhds (x := q)).div h (exp_pos _).ne'
  rw [exp_neg, div_inv_eq_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with D hD
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  simp only [Pi.div_apply, Function.comp_apply, contactProb]
  congr 2
  rw [missEdgeProb, edgeProb]
  push_cast
  field_simp
  ring

/-- The constant in the Green functions tends to `1 / tanh μ`. -/
theorem tendsto_greenConst (hμ : 0 < μ) {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun D : ℕ => greenConst (ν D) (D ^ 3)) atTop (𝓝 (1 / tanh μ)) := by
  have ht : 0 < tanh μ := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ)
  have h1 : Tendsto (fun D => tanh (ν D)) atTop (𝓝 (tanh μ)) := by
    simp only [tanh_eq_sinh_div_cosh]
    exact ((continuous_sinh.tendsto μ).comp hν).div ((continuous_cosh.tendsto μ).comp hν)
      (cosh_pos μ).ne'
  have h3 : Tendsto (fun D : ℕ => ((D ^ 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun D : ℕ => exp (-ν D * (D ^ 3 : ℕ))) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (hν.pos_mul_atTop hμ h3)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div (h1.mul (h2.const_sub 1))
    (by rw [sub_zero, mul_one]; exact ht.ne')
  rwa [sub_zero, mul_one] at h

/-! ### The three conditions with a small margin -/

variable (hμ : 0 < μ) (hα : 0 < α) (hq : 0 < q) (hq₁ : q < 1) (hc : α * q * cosh μ = 1)
include hμ hα hq hq₁ hc

omit hμ hα hq hq₁ hc in
/-- The slope of `D ↦ c * u ^ k` with respect to `u ^ j` for `j < k`, where `u = 1 / D`. -/
private theorem tendsto_inv_pow_div {j k : ℕ} (hjk : j < k) {A : ℕ → ℝ} {a : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun D : ℕ => A D * ((D : ℝ)⁻¹) ^ k / ((D : ℝ)⁻¹) ^ j) atTop (𝓝 0) := by
  have h := hA.mul (tendsto_inv_pow (k := k - j) (by omega))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_pos_inv_pow j] with D hD
  rw [mul_div_assoc]
  congr 1
  rw [eq_div_iff hD.ne', ← pow_add, Nat.sub_add_cancel hjk.le]

omit hμ hα hq hq₁ hc in
/-- The probability `1 - r (1 - q')` is `1 + o(u ^ 2)`. -/
private theorem hasSlope_beta {Q : ℕ → ℝ} {a : ℝ} (hQ : Tendsto Q atTop (𝓝 a)) :
    HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 2) (fun D => 1 - edgeProb α D + edgeProb α D * Q D) 0 := by
  have h := tendsto_inv_pow_div (j := 2) (k := 8) (by norm_num)
    (((hQ.sub_const 1).const_mul (α / 2)))
  refine h.congr fun D => ?_
  simp only [edgeProb]
  ring

omit hμ hα hq hq₁ hc in
/-- `cosh (μ + s u ^ 2) / cosh μ` has the slope `s tanh μ`. -/
private theorem hasSlope_cosh (s : ℝ) : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 2)
    (fun D => cosh (μ + s * ((D : ℝ)⁻¹) ^ 2) / cosh μ) (sinh μ / cosh μ * s) := by
  have hf : HasDerivAt (fun t => cosh (μ + t) / cosh μ) (sinh μ / cosh μ) 0 := by
    have h1 : HasDerivAt (fun t => μ + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add μ
    have h := (h1.cosh).div_const (cosh μ)
    simpa using h
  refine HasSlope.of_hasDerivAt (tendsto_inv_pow two_ne_zero) (eventually_pos_inv_pow 2) hf
    (by rw [add_zero, div_self (cosh_pos μ).ne']) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pos_inv_pow 2] with D hD
  rw [mul_div_assoc, div_self hD.ne', mul_one]

omit hq hq₁ in
/-- The upper rate is small enough. -/
private theorem eventually_cosh_le : ∀ᶠ D : ℕ in atTop, 2 * ((D ^ 8 : ℕ) : ℝ) *
    (edgeProb α D * upperProb q D / (1 - edgeProb α D + edgeProb α D * upperProb q D)) *
      cosh (μ - ((D : ℝ)⁻¹) ^ 2) ≤ 1 := by
  have hζ := tendsto_inv_pow (k := 2) two_ne_zero
  have hζ₀ := eventually_pos_inv_pow 2
  have h1 : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 2) (fun D => 1 + q⁻¹ * ((D : ℝ)⁻¹) ^ 4) 0 :=
    hasSlope_one_add (tendsto_inv_pow_div (by norm_num) tendsto_const_nhds)
  have h2 := hasSlope_cosh (μ := μ) (-1)
  have h3 := (hasSlope_beta (α := α) (tendsto_upperProb q)).inv hζ hζ₀
  have h := (h1.mul hζ hζ₀ h2).mul hζ hζ₀ h3
  have hneg : 0 + sinh μ / cosh μ * -1 + -0 < 0 := by
    have := div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ)
    linarith
  filter_upwards [h.eventually_lt hζ₀ hneg, eventually_ne_atTop 0] with D hD hD0
  refine le_trans (le_of_eq ?_) hD.le
  have h4 := two_mul_edgeProb α hD0
  have hch := (cosh_pos μ).ne'
  have h5 : q⁻¹ = α * cosh μ := inv_eq_of_mul_eq_one_left (by linarith)
  have h6 : α * q = (cosh μ)⁻¹ := eq_inv_of_mul_eq_one_left hc
  have e1 : 2 * ((D ^ 8 : ℕ) : ℝ) * (edgeProb α D * upperProb q D /
      (1 - edgeProb α D + edgeProb α D * upperProb q D)) = (α * q + α * ((D : ℝ)⁻¹) ^ 4) *
        (1 - edgeProb α D + edgeProb α D * upperProb q D)⁻¹ := by
    rw [← mul_div_assoc, ← mul_assoc, h4, upperProb, div_eq_mul_inv]
    ring
  rw [e1, h5, h6, show μ + -1 * ((D : ℝ)⁻¹) ^ 2 = μ - ((D : ℝ)⁻¹) ^ 2 by ring]
  field_simp

omit hq₁ in
/-- The lower rate is large enough. -/
private theorem eventually_le_cosh : ∀ᶠ D : ℕ in atTop,
    1 + edgeProb α D * q / missEdgeProb α q D * (D ^ 2 : ℕ) ≤ 2 * ((D ^ 8 : ℕ) : ℝ) *
      (edgeProb α D * q / missEdgeProb α q D) * cosh (μ + ((D : ℝ)⁻¹) ^ 2) *
        (1 - (1 + 2 * (D ^ 2 : ℕ)) / (D ^ 8 : ℕ) - correction α q μ D) := by
  have hζ := tendsto_inv_pow (k := 2) two_ne_zero
  have hζ₀ := eventually_pos_inv_pow 2
  have hβ := tendsto_missEdgeProb α q
  -- `κ K` is of the order `u ^ 6`
  have hκ : Tendsto (fun D => α / 2 * q / missEdgeProb α q D) atTop (𝓝 (α / 2 * q / 1)) :=
    tendsto_const_nhds.div hβ one_ne_zero
  have hμ' : Tendsto (fun D : ℕ => μ + ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using hζ.const_add μ
  have hG := tendsto_greenConst hμ hμ'
  have h1 : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 2)
      (fun D => 1 + α / 2 * q / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 6) 0 :=
    hasSlope_one_add (tendsto_inv_pow_div (by norm_num) hκ)
  have h2 : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 2) (fun D => 1 +
      -((D : ℝ)⁻¹ ^ 2 + 2 + 4 * greenConst (μ + ((D : ℝ)⁻¹) ^ 2) (D ^ 3) *
        (α / 2 * q / missEdgeProb α q D)) * ((D : ℝ)⁻¹) ^ 6) 0 :=
    hasSlope_one_add (tendsto_inv_pow_div (by norm_num)
      ((hζ.add_const 2).add ((hG.const_mul 4).mul hκ)).neg)
  have h3 := (hasSlope_beta (α := α) (tendsto_const_nhds (x := q))).inv hζ hζ₀
  have h4 := hasSlope_cosh (μ := μ) 1
  have h := ((h3.mul hζ hζ₀ h4).mul hζ hζ₀ h2).mul hζ hζ₀ (h1.inv hζ hζ₀)
  have hpos : 0 < -0 + sinh μ / cosh μ * 1 + 0 + -0 := by
    have := div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ)
    linarith
  filter_upwards [h.eventually_gt hζ₀ hpos, eventually_ne_atTop 0,
    hβ.eventually_const_lt zero_lt_one] with D hD hD0 hβD
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD0
  have h6 : α * q = (cosh μ)⁻¹ := eq_inv_of_mul_eq_one_left hc
  have e1 : edgeProb α D * q / missEdgeProb α q D * (D ^ 2 : ℕ) =
      α / 2 * q / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 6 := by
    rw [edgeProb]
    push_cast
    field_simp
  have e2 : 2 * ((D ^ 8 : ℕ) : ℝ) * (edgeProb α D * q / missEdgeProb α q D) =
      (cosh μ)⁻¹ * (missEdgeProb α q D)⁻¹ := by
    rw [← h6, ← mul_div_assoc, ← mul_assoc, two_mul_edgeProb α hD0, div_eq_mul_inv]
  have e3 : 1 - (1 + 2 * ((D ^ 2 : ℕ) : ℝ)) / (D ^ 8 : ℕ) - correction α q μ D = 1 +
      -((D : ℝ)⁻¹ ^ 2 + 2 + 4 * greenConst (μ + ((D : ℝ)⁻¹) ^ 2) (D ^ 3) *
        (α / 2 * q / missEdgeProb α q D)) * ((D : ℝ)⁻¹) ^ 6 := by
    have e4 : (1 + 2 * ((D ^ 2 : ℕ) : ℝ)) / (D ^ 8 : ℕ) =
        ((D : ℝ)⁻¹ ^ 2 + 2) * ((D : ℝ)⁻¹) ^ 6 := by
      push_cast
      field_simp
    rw [correction, mul_assoc _ _ ((D ^ 2 : ℕ) : ℝ), e1, e4]
    ring
  have hX : 0 < 1 + α / 2 * q / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 6 := by positivity
  rw [← div_eq_mul_inv, lt_div_iff₀ hX, one_mul, one_mul] at hD
  rw [e1, e2, e3]
  refine hD.le.trans (le_of_eq ?_)
  rw [missEdgeProb]
  ring

omit hμ hα hq hq₁ hc in
/-- The factor for the edges that are lost at a set of `D ^ 2` vertices. -/
private theorem one_le_exp_mul_pow {D : ℕ} (hD : D ≠ 0) (hr : 0 ≤ edgeProb α D)
    (hr₂ : edgeProb α D ≤ 1 / 2) {b : ℝ} (hb : 1 - edgeProb α D ≤ b) :
    1 ≤ exp (3 * α * ((D : ℝ)⁻¹) ^ 6) * b ^ (3 * D ^ 2) := by
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have h1 : 1 ≤ exp (2 * edgeProb α D) * b := by
    have h2 := mul_le_mul (add_one_le_exp (2 * edgeProb α D)) hb (by linarith) (exp_pos _).le
    have h3 := mul_nonneg hr (sub_nonneg.2 hr₂)
    linarith
  refine (one_le_pow₀ h1 (n := 3 * D ^ 2)).trans_eq ?_
  rw [mul_pow, ← exp_natCast_mul]
  congr 2
  rw [edgeProb]
  push_cast
  field_simp

/-- The upper value for the probability of missing the root is large enough. -/
private theorem eventually_le_upperProb : ∀ᶠ D : ℕ in atTop, contactProb α q D *
    (1 - edgeProb α D + edgeProb α D * upperProb q D) ^ (2 * D ^ 8 - 3 * D ^ 2) ≤
      upperProb q D := by
  have hζ := tendsto_inv_pow (k := 4) four_ne_zero
  have hζ₀ := eventually_pos_inv_pow 4
  have hβ := tendsto_missEdgeProb α q
  have hexp : HasDerivAt exp 1 0 := by simpa using hasDerivAt_exp 0
  -- three factors: the change of `β`, the lost edges, and the change of `q`
  have h1 : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 4)
      (fun D => exp (α / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 4)) (1 * (α / 1)) := by
    refine HasSlope.of_hasDerivAt hζ hζ₀ hexp exp_zero ?_
    refine (tendsto_const_nhds.div hβ one_ne_zero).congr' ?_
    filter_upwards [hζ₀] with D hD
    simp only [Pi.div_apply]
    rw [mul_div_assoc, div_self hD.ne', mul_one]
  have h2 : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 4)
      (fun D => exp (3 * α * ((D : ℝ)⁻¹) ^ 6)) (1 * 0) :=
    HasSlope.of_hasDerivAt hζ hζ₀ hexp exp_zero
      (tendsto_inv_pow_div (by norm_num) tendsto_const_nhds)
  have h3 : HasSlope (fun D : ℕ => ((D : ℝ)⁻¹) ^ 4) (fun D => 1 + q⁻¹ * ((D : ℝ)⁻¹) ^ 4) q⁻¹ := by
    refine hasSlope_one_add (tendsto_const_nhds.congr' ?_)
    filter_upwards [hζ₀] with D hD
    rw [mul_div_assoc, div_self hD.ne', mul_one]
  have h := (h1.mul hζ hζ₀ h2).mul hζ hζ₀ (h3.inv hζ hζ₀)
  have hneg : 1 * (α / 1) + 1 * 0 + -q⁻¹ < 0 := by
    have h5 : q⁻¹ = α * cosh μ := inv_eq_of_mul_eq_one_left (by linarith)
    have h6 : 1 < cosh μ := one_lt_cosh.2 hμ.ne'
    rw [h5]
    nlinarith
  filter_upwards [h.eventually_lt hζ₀ hneg, eventually_ge_atTop 2,
    hβ.eventually_const_lt zero_lt_one,
    (tendsto_edgeProb α).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    (tendsto_upperProb q).eventually_lt_const hq₁] with D hD hD2 hβD hr2 hq'
  have hD0 : D ≠ 0 := by omega
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD0
  have hr : 0 ≤ edgeProb α D := by
    rw [edgeProb]
    positivity
  have hη : 0 < ((D : ℝ)⁻¹) ^ 4 := by positivity
  set β' := 1 - edgeProb α D + edgeProb α D * upperProb q D with hβ'
  have hβ'β : β' = missEdgeProb α q D + edgeProb α D * ((D : ℝ)⁻¹) ^ 4 := by
    rw [hβ', missEdgeProb, upperProb]
    ring
  have hβ'0 : 0 < β' := by
    rw [hβ'β]
    positivity
  have hMN : 3 * D ^ 2 ≤ 2 * D ^ 8 := by
    have h7 : 2 ^ 6 ≤ D ^ 6 := Nat.pow_le_pow_left hD2 6
    calc 3 * D ^ 2 ≤ 2 * D ^ 6 * D ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * D ^ 8 := by ring
  -- the change of `β`
  have k1 : (β' / missEdgeProb α q D) ^ (2 * D ^ 8) ≤
      exp (α / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 4) := by
    have h7 : β' / missEdgeProb α q D =
        edgeProb α D * ((D : ℝ)⁻¹) ^ 4 / missEdgeProb α q D + 1 := by
      rw [hβ'β, add_div, div_self hβD.ne', add_comm]
    refine (pow_le_pow_left₀ (div_nonneg hβ'0.le hβD.le) (h7.le.trans (add_one_le_exp _)) _).trans
      (le_of_eq ?_)
    rw [← exp_natCast_mul]
    congr 1
    have h8 := two_mul_edgeProb α hD0
    push_cast at h8 ⊢
    calc _ = 2 * (D : ℝ) ^ 8 * edgeProb α D * ((D : ℝ)⁻¹) ^ 4 / missEdgeProb α q D := by ring
      _ = _ := by rw [h8]; ring
  -- the lost edges
  have k2 : 1 ≤ exp (3 * α * ((D : ℝ)⁻¹) ^ 6) * β' ^ (3 * D ^ 2) := by
    have h7 : 1 ≤ exp (2 * edgeProb α D) * β' := by
      have h8 : 1 - edgeProb α D ≤ β' := by
        have : 0 ≤ upperProb q D := by rw [upperProb]; positivity
        rw [hβ']
        exact le_add_of_nonneg_right (mul_nonneg hr this)
      have h9 := mul_le_mul (add_one_le_exp (2 * edgeProb α D)) h8 (by linarith) (exp_pos _).le
      nlinarith
    refine (one_le_pow₀ h7 (n := 3 * D ^ 2)).trans_eq ?_
    rw [mul_pow, ← exp_natCast_mul]
    congr 2
    rw [edgeProb]
    push_cast
    field_simp
  have k3 : exp (α / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 4) * exp (3 * α * ((D : ℝ)⁻¹) ^ 6) <
      1 + q⁻¹ * ((D : ℝ)⁻¹) ^ 4 := by
    have h7 : 0 < 1 + q⁻¹ * ((D : ℝ)⁻¹) ^ 4 := by positivity
    rwa [← div_eq_mul_inv, div_lt_one h7] at hD
  have hpow : β' ^ (2 * D ^ 8 - 3 * D ^ 2) * β' ^ (3 * D ^ 2) = β' ^ (2 * D ^ 8) := by
    rw [← pow_add, Nat.sub_add_cancel hMN]
  calc contactProb α q D * β' ^ (2 * D ^ 8 - 3 * D ^ 2)
      ≤ contactProb α q D * β' ^ (2 * D ^ 8 - 3 * D ^ 2) *
          (exp (3 * α * ((D : ℝ)⁻¹) ^ 6) * β' ^ (3 * D ^ 2)) := by
        refine le_mul_of_one_le_right (mul_nonneg ?_ (pow_nonneg hβ'0.le _)) k2
        exact div_nonneg hq.le (pow_nonneg hβD.le _)
    _ = q * ((β' / missEdgeProb α q D) ^ (2 * D ^ 8) * exp (3 * α * ((D : ℝ)⁻¹) ^ 6)) := by
        rw [contactProb, div_pow, ← hpow]
        ring
    _ ≤ q * (exp (α / missEdgeProb α q D * ((D : ℝ)⁻¹) ^ 4) * exp (3 * α * ((D : ℝ)⁻¹) ^ 6)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 (exp_pos _).le) hq.le
    _ ≤ q * (1 + q⁻¹ * ((D : ℝ)⁻¹) ^ 4) := mul_le_mul_of_nonneg_left k3.le hq.le
    _ = upperProb q D := by
        rw [upperProb]
        field_simp


omit hq₁ hc in
/-- The correction at the target tends to zero. -/
private theorem tendsto_correction : Tendsto (correction α q μ) atTop (𝓝 0) := by
  have hμ' : Tendsto (fun D : ℕ => μ + ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using (tendsto_inv_pow (k := 2) two_ne_zero).const_add μ
  have h := (((tendsto_greenConst hμ hμ').const_mul 4).mul
    ((tendsto_const_nhds (x := α / 2 * q)).div (tendsto_missEdgeProb α q) one_ne_zero)).mul
      (tendsto_inv_pow (k := 6) (by norm_num))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with D hD
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  simp only [Pi.div_apply]
  rw [correction, edgeProb]
  push_cast
  field_simp

/-- **The parameters are admissible** for large `D`. -/
theorem eventually (hh : q * exp (α * (1 - q)) < 1) : ∀ᶠ D : ℕ in atTop,
    LayerParams (D ^ 3) (D ^ 8) (D ^ 2) D (edgeProb α D) (contactProb α q D) q (missEdgeProb α q D)
      (μ + ((D : ℝ)⁻¹) ^ 2) (correction α q μ D) (upperProb q D)
      (1 - edgeProb α D + edgeProb α D * upperProb q D) (μ - ((D : ℝ)⁻¹) ^ 2) := by
  have hβ' : Tendsto (fun D => 1 - edgeProb α D + edgeProb α D * upperProb q D) atTop (𝓝 1) := by
    have h := ((tendsto_edgeProb α).const_sub 1).add
      ((tendsto_edgeProb α).mul (tendsto_upperProb q))
    rwa [sub_zero, zero_mul, add_zero] at h
  have hμ' : Tendsto (fun D : ℕ => μ - ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using (tendsto_inv_pow (k := 2) two_ne_zero).const_sub μ
  filter_upwards [eventually_ge_atTop 2, (tendsto_edgeProb α).eventually_lt_const zero_lt_one,
    (tendsto_contactProb α q).eventually_lt_const hh,
    (tendsto_missEdgeProb α q).eventually_const_lt zero_lt_one,
    (tendsto_correction hμ hα hq).eventually_lt_const zero_lt_one,
    (tendsto_upperProb q).eventually_lt_const hq₁, hβ'.eventually_const_lt zero_lt_one,
    hμ'.eventually_const_lt hμ, eventually_le_cosh hμ hα hq hc, eventually_cosh_le hμ hα hc,
    eventually_le_upperProb hμ hα hq hq₁ hc]
    with D hD hr hg hβ hm hq' hβ'D hμ'D h₁ h₂ h₃
  have hD0 : D ≠ 0 := by omega
  have hr0 : 0 ≤ edgeProb α D := by
    rw [edgeProb]
    positivity
  have hμ1 : 0 < μ + ((D : ℝ)⁻¹) ^ 2 := by positivity
  have : NeZero (D ^ 3) := ⟨pow_ne_zero 3 hD0⟩
  exact
    { three_le := by nlinarith [Nat.pow_le_pow_left hD 3]
      n_ne_zero := pow_ne_zero 8 hD0
      one_le_K := Nat.one_le_pow _ _ (by omega)
      K_le := by
        have h7 : 2 ^ 6 ≤ D ^ 6 := Nat.pow_le_pow_left hD 6
        calc 3 * D ^ 2 ≤ 2 * D ^ 6 * D ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * D ^ 8 := by ring
      D_lt := by
        calc D = D ^ 1 := (pow_one D).symm
          _ < D ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      r_mem := ⟨hr0, hr.le⟩
      g_mem := ⟨div_nonneg hq.le (pow_nonneg hβ.le _), hg.le⟩
      q_mem := ⟨hq.le, hq₁.le⟩
      β_eq := rfl
      β_pos := hβ
      μ_pos := hμ1
      m_mem := ⟨by
        rw [correction]
        have := (greenConst_pos (L := D ^ 3) hμ1).le
        positivity, hm.le⟩
      q_le := by rw [contactProb, div_mul_cancel₀ _ (pow_pos hβ _).ne']
      le_m := le_rfl
      le_cosh := h₁
      q'_mem := ⟨by rw [upperProb]; positivity, hq'.le⟩
      β'_eq := rfl
      β'_pos := hβ'D
      μ'_pos := hμ'D
      le_q' := h₃
      cosh_le := h₂ }

end Percolation.LayerParams
