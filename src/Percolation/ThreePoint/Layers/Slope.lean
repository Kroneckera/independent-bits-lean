/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Percolation.ThreePoint.Entropy.Constant
public import Percolation.ThreePoint.Layers.Parameters
public import Percolation.Tools.Analysis.NegMulLog

/-!
# Layers: the entropy constant is at least one

* `div_mul_tanh_le_entropySlope`: for `α > 0` and `0 < q < 1` with `q * exp (α (1 - q)) < 1` and for
  the number `μ > 0` with `α q cosh μ = 1`, the number `(1 - q) / (μ tanh μ)` is at most the entropy
  constant `entropySlope` of bond percolation.
* `layers_le_entropySlope`: the case `q = 1 - ϑ`, `α = 1 + ϑ / 2`.
* `one_le_entropySlope`: the entropy constant is at least one. This is the limit `ϑ → 0`.

For the proof take the layered network of `Percolation.ThreePoint.Layers.Parameters` with
`n = D ^ 8` vertices in each layer, and let `D → ∞`. A vertex misses the root with probability
about `q`. By the bounds of `Percolation.ThreePoint.Layers.Bounds` the defect of a vertex in the
layer `0` and one in the layer `D` is at most about `(q / tanh μ) exp (-μ D) / n`, and the
covariance is at least about
`(1 - q) q / tanh μ ^ 2 * D exp (-μ D) / n`. The logarithm of the defect is about `-μ D`, because
`log n` is much smaller than `D`.

The bounds hold for finite `D` with rates `μ ± D ^ (-2)`, by `LayerParams.eventually`.
-/

@[expose] public section

open BernoulliCube Filter Finset Real
open scoped Topology

namespace Percolation

open LayerParams

section Limits

variable {α q μ : ℝ} (hμ : 0 < μ) (hα : 0 < α) (hq : 0 < q) (hq₁ : q < 1) (hc : α * q * cosh μ = 1)
include hμ hα hq hq₁ hc

/-! ### The limits of the two bounds -/

/-- The factor `n exp (μ D)` by which the bounds are multiplied. -/
private noncomputable def scale (μ : ℝ) (D : ℕ) : ℝ := (D : ℝ) ^ 8 * exp (μ * D)

omit hμ hα hq hq₁ hc in
/-- An error `g ^ (D ^ 2)` is negligible if `g` stays away from one. -/
private theorem tendsto_scale_mul_pow {G : ℕ → ℝ} {g : ℝ} (hG : Tendsto G atTop (𝓝 g)) (hg : g < 1)
    (hG₀ : ∀ᶠ D in atTop, 0 ≤ G D) :
    Tendsto (fun D : ℕ => scale μ D * G D ^ (D ^ 2)) atTop (𝓝 0) := by
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_between (max_lt hg zero_lt_one)
  have hg₀ : 0 < g₁ := (le_max_right g 0).trans_lt hg₁
  have h1 : Tendsto (fun D : ℕ => exp μ * g₁ ^ D) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg₀.le hg₁').const_mul (exp μ)
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 (r := 1 / 2)
    (by rw [abs_of_pos] <;> norm_num)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [hG₀] with D hD
    exact mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (pow_nonneg hD _)
  · filter_upwards [hG₀, hG.eventually_lt_const ((le_max_left g 0).trans_lt hg₁),
      h1.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with D hD hD₁ hD₂
    calc scale μ D * G D ^ (D ^ 2) ≤ scale μ D * g₁ ^ (D ^ 2) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hD₁.le _) ?_
          exact mul_nonneg (by positivity) (exp_pos _).le
      _ = (D : ℝ) ^ 8 * (exp μ * g₁ ^ D) ^ D := by
          rw [scale, mul_pow, ← exp_natCast_mul, ← pow_mul, sq, mul_comm μ]
          ring
      _ ≤ (D : ℝ) ^ 8 * (1 / 2) ^ D :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD₂.le _) (by positivity)

/-- The upper bound for the defect. -/
private noncomputable def defectBound (α q μ : ℝ) (D : ℕ) : ℝ :=
  upperProb q D * (greenConst (μ - ((D : ℝ)⁻¹) ^ 2) (D ^ 3) *
    (exp (-(μ - ((D : ℝ)⁻¹) ^ 2) * D) +
      exp (-(μ - ((D : ℝ)⁻¹) ^ 2) * ((D ^ 3 : ℕ) - D))) / (D ^ 8 : ℕ)) +
    contactProb α q D ^ (D ^ 2)

/-- The lower bound for the covariance. -/
private noncomputable def covBound (α q μ : ℝ) (D : ℕ) : ℝ :=
  edgeProb α D * (1 - edgeProb α D) ^ (D ^ 2 * D ^ 2) *
    (1 - upperProb q D - contactProb α q D ^ (D ^ 2)) *
    ((D - 2 : ℕ) * (D ^ 8 : ℕ) * ((D ^ 8 - D ^ 2 : ℕ) *
      layerFactor (D ^ 8) (D ^ 2) D (contactProb α q D) q (μ + ((D : ℝ)⁻¹) ^ 2) ^ 2 *
        (2 * cosh (μ + ((D : ℝ)⁻¹) ^ 2)) * exp (-(μ + ((D : ℝ)⁻¹) ^ 2) * D)))

omit hμ hα hq hq₁ hc in
private theorem tendsto_exp_inv : Tendsto (fun D : ℕ => exp ((D : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := (continuous_exp.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [exp_zero] at h
  exact h

omit hμ hα hq₁ hc in
private theorem tendsto_scale_mul_contact (hh : q * exp (α * (1 - q)) < 1) :
    Tendsto (fun D => scale μ D * contactProb α q D ^ (D ^ 2)) atTop (𝓝 0) := by
  refine tendsto_scale_mul_pow (tendsto_contactProb α q) hh ?_
  filter_upwards [(tendsto_missEdgeProb α q).eventually_const_lt zero_lt_one] with D hD
  exact div_nonneg hq.le (pow_nonneg hD.le _)

omit hα hq₁ hc in
/-- The upper bound for the defect is about `q / tanh μ` times `exp (-μ D) / n`. -/
private theorem tendsto_scale_mul_defectBound (hh : q * exp (α * (1 - q)) < 1) :
    Tendsto (fun D => scale μ D * defectBound α q μ D) atTop (𝓝 (q / tanh μ)) := by
  have hμ' : Tendsto (fun D : ℕ => μ - ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using (tendsto_inv_pow (k := 2) two_ne_zero).const_sub μ
  have h1 := tendsto_exp_inv
  have h2 : Tendsto (fun D : ℕ => exp ((D : ℝ) * (μ - (μ - ((D : ℝ)⁻¹) ^ 2) * ((D : ℝ) ^ 2 - 1))))
      atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_atBot₀ ?_)
    have h3 : Tendsto (fun D : ℕ => (D : ℝ) ^ 2 - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    exact tendsto_atBot_add_const_left _ μ
      (tendsto_neg_atTop_atBot.comp (hμ'.pos_mul_atTop hμ h3))
  have h := (((tendsto_upperProb q).mul (tendsto_greenConst hμ hμ')).mul (h1.add h2)).add
    (tendsto_scale_mul_contact (α := α) (μ := μ) hq hh)
  rw [add_zero, add_zero, mul_one, mul_one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with D hD
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have e1 : exp ((D : ℝ)⁻¹) = exp (μ * D) * exp (-(μ - ((D : ℝ)⁻¹) ^ 2) * D) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have e2 : exp ((D : ℝ) * (μ - (μ - ((D : ℝ)⁻¹) ^ 2) * ((D : ℝ) ^ 2 - 1))) =
      exp (μ * D) * exp (-(μ - ((D : ℝ)⁻¹) ^ 2) * ((D ^ 3 : ℕ) - D)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, defectBound, scale]
  push_cast
  field_simp

omit hα hq₁ hc in
/-- The factor in the lower bounds for two vertices is about `q / (n tanh μ)`. -/
private theorem tendsto_mul_layerFactor (hh : q * exp (α * (1 - q)) < 1) :
    Tendsto (fun D : ℕ => (D : ℝ) ^ 8 * layerFactor (D ^ 8) (D ^ 2) D (contactProb α q D) q
      (μ + ((D : ℝ)⁻¹) ^ 2)) atTop (𝓝 (q / tanh μ)) := by
  have hμ' : Tendsto (fun D : ℕ => μ + ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using (tendsto_inv_pow (k := 2) two_ne_zero).const_add μ
  have ht : 0 < tanh μ := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ)
  have h1 : Tendsto (fun D : ℕ => tanh (μ + ((D : ℝ)⁻¹) ^ 2)) atTop (𝓝 (tanh μ)) := by
    simp only [tanh_eq_sinh_div_cosh]
    exact ((continuous_sinh.tendsto μ).comp hμ').div ((continuous_cosh.tendsto μ).comp hμ')
      (cosh_pos μ).ne'
  have h := ((tendsto_const_nhds (x := q)).div h1 ht.ne').sub
    ((tendsto_scale_mul_contact (α := α) (μ := μ) hq hh).mul tendsto_exp_inv)
  rw [zero_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0, h1.eventually_const_lt ht] with D hD ht'
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
  have e1 : exp ((μ + ((D : ℝ)⁻¹) ^ 2) * D) = exp (μ * D) * exp ((D : ℝ)⁻¹) := by
    rw [← exp_add]
    congr 1
    field_simp
  simp only [Pi.div_apply]
  rw [layerFactor_def, e1, scale]
  push_cast
  field_simp

omit hα hq₁ hc in
/-- The probability that a vertex is joined to the root is about `1 - q`. -/
private theorem tendsto_root (hh : q * exp (α * (1 - q)) < 1) :
    Tendsto (fun D => 1 - upperProb q D - contactProb α q D ^ (D ^ 2)) atTop (𝓝 (1 - q)) := by
  have hg0 : Tendsto (fun D => contactProb α q D ^ (D ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_scale_mul_contact (α := α) (μ := μ) hq hh)
    · filter_upwards [(tendsto_missEdgeProb α q).eventually_const_lt zero_lt_one] with D hD
      exact pow_nonneg (div_nonneg hq.le (pow_nonneg hD.le _)) _
    · filter_upwards [(tendsto_missEdgeProb α q).eventually_const_lt zero_lt_one,
        eventually_ge_atTop 1] with D hD hD1
      refine le_mul_of_one_le_left (pow_nonneg (div_nonneg hq.le (pow_nonneg hD.le _)) _) ?_
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hD1))
        (one_le_exp (by positivity))
  have h := ((tendsto_upperProb q).const_sub 1).sub hg0
  rwa [sub_zero] at h

omit hμ hq hq₁ hc in
/-- No edge between two small sets is open in the limit. -/
private theorem tendsto_one_sub_edgeProb_pow :
    Tendsto (fun D : ℕ => (1 - edgeProb α D) ^ (D ^ 2 * D ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun D : ℕ => 1 - α / 2 * ((D : ℝ)⁻¹) ^ 4) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_pow (k := 4) four_ne_zero).const_mul (α / 2)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ne_atTop 0,
      (tendsto_edgeProb α).eventually_lt_const zero_lt_one] with D hD hr
    have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
    have h2 := one_add_mul_le_pow (a := -edgeProb α D) (by linarith) (D ^ 2 * D ^ 2)
    rw [← sub_eq_add_neg] at h2
    refine le_trans (le_of_eq ?_) h2
    rw [edgeProb]
    push_cast
    field_simp
    ring
  · filter_upwards [(tendsto_edgeProb α).eventually_lt_const zero_lt_one] with D hr
    have hr0 : 0 ≤ edgeProb α D := by
      rw [edgeProb]
      positivity
    exact pow_le_one₀ (by linarith) (by linarith)

omit hq₁ hc in
/-- The lower bound for the covariance is about `(α / 2) (1 - q) (q / tanh μ) ^ 2 (2 cosh μ)` times
`D exp (-μ D) / n`. -/
private theorem tendsto_scale_mul_covBound (hh : q * exp (α * (1 - q)) < 1) :
    Tendsto (fun D : ℕ => scale μ D * covBound α q μ D / D) atTop
      (𝓝 (α / 2 * (1 - q) * (q / tanh μ) ^ 2 * (2 * cosh μ))) := by
  have hμ' : Tendsto (fun D : ℕ => μ + ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using (tendsto_inv_pow (k := 2) two_ne_zero).const_add μ
  have hpow := tendsto_one_sub_edgeProb_pow hα
  have hϑ := tendsto_root hμ hq hh
  have h1 : Tendsto (fun D : ℕ => 1 - 2 * ((D : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_sub 1
  have h2 : Tendsto (fun D : ℕ => 1 - ((D : ℝ)⁻¹) ^ 6) atTop (𝓝 1) := by
    simpa using (tendsto_inv_pow (k := 6) (by norm_num)).const_sub 1
  have h3 : Tendsto (fun D : ℕ => exp (-((D : ℝ)⁻¹))) atTop (𝓝 1) := by
    have h := tendsto_exp_inv.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun D => (exp_neg _).symm
  have h4 := ((continuous_cosh.tendsto μ).comp hμ').const_mul 2
  have h := (((((hpow.const_mul (α / 2)).mul hϑ).mul (h1.mul h2)).mul
    ((tendsto_mul_layerFactor hμ hq hh).pow 2)).mul h4).mul h3
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with D hD
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hle : D ^ 2 ≤ D ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : exp (-((D : ℝ)⁻¹)) = exp (μ * D) * exp (-(μ + ((D : ℝ)⁻¹) ^ 2) * D) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [e1, covBound, scale, Nat.cast_sub hD, Nat.cast_sub hle, edgeProb, Function.comp_apply]
  push_cast
  field_simp

/-! ### The entropy constant -/

/-- For large `D` the two bounds are compared by the entropy constant. -/
private theorem eventually_covBound_le (hh : q * exp (α * (1 - q)) < 1) : ∀ᶠ D : ℕ in atTop,
    covBound α q μ D ≤ defectBound α q μ D + entropySlope * negMulLog (defectBound α q μ D) := by
  have hμ' : Tendsto (fun D : ℕ => μ + ((D : ℝ)⁻¹) ^ 2) atTop (𝓝 μ) := by
    simpa using (tendsto_inv_pow (k := 2) two_ne_zero).const_add μ
  have ht : 0 < q / tanh μ := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos hq (div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ))
  have hF := tendsto_mul_layerFactor (α := α) hμ hq hh
  -- the bound for the defect tends to zero
  have hU : Tendsto (defectBound α q μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D => (scale μ D)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with D hD
      have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
      calc (D : ℝ) = D ^ 1 * 1 := by ring
        _ ≤ D ^ 8 * exp (μ * D) := mul_le_mul (pow_le_pow_right₀ hD' (by norm_num))
            (one_le_exp (by positivity)) zero_le_one (by positivity)
    have h := h1.mul (tendsto_scale_mul_defectBound (α := α) hμ hq hh)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with D hD
    have : scale μ D ≠ 0 := by
      rw [scale]
      positivity
    rw [inv_mul_cancel_left₀ this]
  -- the weights in the lower bound for the covariance are small
  have hw : Tendsto (fun D : ℕ => α / 2 * ((D : ℝ)⁻¹) ^ 6 * ((D : ℝ) ^ 8 * layerFactor (D ^ 8)
      (D ^ 2) D (contactProb α q D) q (μ + ((D : ℝ)⁻¹) ^ 2) *
        (2 * cosh (μ + ((D : ℝ)⁻¹) ^ 2)))) atTop (𝓝 0) := by
    have h := ((tendsto_inv_pow (k := 6) (by norm_num)).const_mul (α / 2)).mul
      (hF.mul (((continuous_cosh.tendsto μ).comp hμ').const_mul 2))
    rwa [mul_zero, zero_mul] at h
  filter_upwards [LayerParams.eventually hμ hα hq hq₁ hc hh, eventually_ge_atTop 2,
    (tendsto_root (μ := μ) hμ hq hh).eventually_const_lt (sub_pos.2 hq₁),
    hF.eventually_const_lt ht, hw.eventually_lt_const zero_lt_one,
    hU.eventually_lt_const (exp_pos (-1))] with D hP hD hϑ hFD hwD hUD
  have hD0 : D ≠ 0 := by omega
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD0
  have : NeZero (D ^ 3) := ⟨pow_ne_zero 3 hD0⟩
  obtain ⟨i₀⟩ : Nonempty (Fin (D ^ 8)) := ⟨⟨0, Nat.pow_pos (by omega)⟩⟩
  -- the law of the three terminals
  set G := rootedNetwork (layerGraph (D ^ 3) (D ^ 8))
  set p := rootedBias (ZMod (D ^ 3) × Fin (D ^ 8)) (edgeProb α D) (contactProb α q D)
  set t : Fin 3 → Option (ZMod (D ^ 3) × Fin (D ^ 8)) :=
    ![none, some (0, i₀), some ((D : ZMod (D ^ 3)), i₀)] with htdef
  have hp : IsBias p := isBias_rootedBias hP.r_mem hP.g_mem
  have hlaw : G.termLaw t p ∈ bondLaws (Fin 3) :=
    Network.termLaw_mem_bondLaws G (isBond_rootedNetwork _) t hp
  have hv := rootCov_termLaw G t p (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hδ := termLaw_alone G t p (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hdef := hP.bernProb_defect_le hD0 (b := (0, i₀)) (c := ((D : ZMod (D ^ 3)), i₀)) rfl rfl
  have hcov := hP.le_bernCov hϑ.le (nonneg_of_mul_nonneg_right hFD.le (by positivity)) (by
    refine le_trans (le_of_eq ?_) hwD.le
    rw [edgeProb]
    push_cast
    field_simp) (b := (0, i₀)) (c := ((D : ZMod (D ^ 3)), i₀)) rfl rfl
  have hΛ := rootCov_le_entropySlope_of_mem_bondLaws hlaw
  have hδ0 : 0 ≤ G.termLaw t p (alone 0) := G.termLaw_nonneg _ hp _
  have hle : G.termLaw t p (alone 0) ≤ defectBound α q μ D := hδ.trans_le hdef
  have hmono := monotoneOn_negMulLog ⟨hδ0, hle.trans hUD.le⟩ ⟨hδ0.trans hle, hUD.le⟩ hle
  have hΛ0 : 0 ≤ entropySlope := le_trans (by norm_num) quarter_le_entropySlope
  calc covBound α q μ D ≤ rootCov (G.termLaw t p) 0 1 2 := hcov.trans_eq hv.symm
    _ ≤ G.termLaw t p (alone 0) + entropySlope * negMulLog (G.termLaw t p (alone 0)) := by
        refine hΛ.trans_eq ?_
        rw [one_div, log_inv, negMulLog]
        ring
    _ ≤ _ := add_le_add hle (mul_le_mul_of_nonneg_left hmono hΛ0)

/-- **Layers.** Let `α > 0` and `0 < q < 1` satisfy `q * exp (α (1 - q)) < 1`, and let `μ > 0` be
the number with `α q cosh μ = 1`. Then `(1 - q) / (μ tanh μ)` is at most the entropy constant. In
the networks behind this bound a vertex has about `α` open edges to the neighboring layers, and it
misses the root with probability about `q`. -/
theorem div_mul_tanh_le_entropySlope (hh : q * exp (α * (1 - q)) < 1) :
    (1 - q) / (μ * tanh μ) ≤ entropySlope := by
  have ht : 0 < tanh μ := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 hμ) (cosh_pos μ)
  have ha : 0 < q / tanh μ := div_pos hq ht
  have hU := tendsto_scale_mul_defectBound (α := α) hμ hq hh
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- the logarithm of the bound for the defect
  have hlog : Tendsto (fun D : ℕ => -log (defectBound α q μ D) / D) atTop (𝓝 μ) := by
    have h1 : Tendsto (fun D : ℕ => log D / D) atTop (𝓝 0) :=
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h2 := ((h1.const_mul 8).add_const μ).sub ((hU.log ha.ne').mul hinv)
    rw [mul_zero, zero_add, mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0, hU.eventually_const_lt ha] with D hD hUD
    have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hD
    have hs : scale μ D ≠ 0 := by
      rw [scale]
      positivity
    have hd : defectBound α q μ D ≠ 0 := fun h => by rw [h, mul_zero] at hUD; exact hUD.false
    rw [log_mul hs hd, scale, log_mul (pow_ne_zero 8 hD') (exp_pos _).ne', log_pow, log_exp]
    push_cast
    field_simp
    ring
  have hR := (hU.mul hinv).add ((hU.mul hlog).const_mul entropySlope)
  have h := le_of_tendsto_of_tendsto (tendsto_scale_mul_covBound hμ hα hq hh) hR (by
    filter_upwards [eventually_covBound_le hμ hα hq hq₁ hc hh, eventually_ne_atTop 0] with D hD hD0
    have hs : 0 ≤ scale μ D / D := by
      rw [scale]
      positivity
    calc scale μ D * covBound α q μ D / D = scale μ D / D * covBound α q μ D := by ring
      _ ≤ scale μ D / D * (defectBound α q μ D +
          entropySlope * negMulLog (defectBound α q μ D)) := mul_le_mul_of_nonneg_left hD hs
      _ = _ := by
          rw [negMulLog]
          ring)
  rw [mul_zero, zero_add] at h
  have e : α / 2 * (1 - q) * (q / tanh μ) ^ 2 * (2 * cosh μ) = q / tanh μ * ((1 - q) / tanh μ) := by
    have := ht.ne'
    field_simp
    linear_combination hc
  rw [e, mul_left_comm] at h
  have h' := le_of_mul_le_mul_left h ha
  rw [div_mul_eq_div_div_swap, div_le_iff₀ hμ]
  exact h'

end Limits

/-- **The proposition on layers.** Let `0 < ϑ < 1` and `μ > 0` with
`cosh μ = 1 / ((1 + ϑ / 2) (1 - ϑ))`. Then `ϑ / (μ tanh μ)` is at most the entropy constant. -/
theorem layers_le_entropySlope {ϑ μ : ℝ} (hϑ₀ : 0 < ϑ) (hϑ₁ : ϑ < 1) (hμ : 0 < μ)
    (hc : cosh μ = 1 / ((1 + ϑ / 2) * (1 - ϑ))) : ϑ / (μ * tanh μ) ≤ entropySlope := by
  have h1 : 0 < 1 - ϑ := sub_pos.2 hϑ₁
  have h2 : 0 < 1 + ϑ / 2 := by positivity
  have h := div_mul_tanh_le_entropySlope (α := 1 + ϑ / 2) (q := 1 - ϑ) hμ h2 h1 (by linarith)
    (by rw [hc, mul_one_div, div_self (mul_pos h2 h1).ne']) ?_
  · rwa [sub_sub_cancel] at h
  -- `ϑ + ϑ ^ 2 / 2 < log (1 / (1 - ϑ))`
  rw [sub_sub_cancel]
  have hlog : (1 + ϑ / 2) * ϑ < -log (1 - ϑ) := by
    have h3 := sum_le_hasSum (Finset.range 3) (fun n _ => by positivity)
      (hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hϑ₁⟩))
    norm_num [Finset.sum_range_succ] at h3
    have : 0 < ϑ ^ 3 := by positivity
    linarith
  calc (1 - ϑ) * exp ((1 + ϑ / 2) * ϑ) < (1 - ϑ) * exp (-log (1 - ϑ)) :=
        mul_lt_mul_of_pos_left (exp_lt_exp.2 hlog) h1
    _ = 1 := by rw [exp_neg, exp_log h1, mul_inv_cancel₀ h1.ne']

/-- **`Λ ≥ 1`**: the entropy constant of bond percolation is at least one. -/
theorem one_le_entropySlope : 1 ≤ entropySlope := by
  -- an explicit lower bound for `ϑ / (μ tanh μ)`, with `y = 1 / cosh μ`
  have key : ∀ ϑ ∈ Set.Ioo (0 : ℝ) 1,
      2 * ((1 + ϑ / 2) * (1 - ϑ)) / ((1 + ϑ) * (1 + (1 + ϑ / 2) * (1 - ϑ))) ≤ entropySlope := by
    rintro ϑ ⟨hϑ₀, hϑ₁⟩
    have h1 : 0 < 1 - ϑ := sub_pos.2 hϑ₁
    set y := (1 + ϑ / 2) * (1 - ϑ) with hy
    have hy0 : 0 < y := by positivity
    have hy1 : 1 - y = ϑ * (1 + ϑ) / 2 := by rw [hy]; ring
    have hy2 : y < 1 := by
      have : 0 < ϑ * (1 + ϑ) / 2 := by positivity
      linarith
    have hx : 1 < 1 / y := one_lt_one_div hy0 hy2
    have hμ := arcosh_pos hx
    have hch := cosh_arcosh hx.le
    refine le_trans ?_ (layers_le_entropySlope hϑ₀ hϑ₁ hμ hch)
    have hsinh : arcosh (1 / y) * tanh (arcosh (1 / y)) ≤ 1 / y - y := by
      have h3 := self_le_sinh_iff.2 hμ.le
      have h4 := cosh_sq (arcosh (1 / y))
      rw [tanh_eq_sinh_div_cosh, hch] at *
      have h5 := mul_le_mul_of_nonneg_right h3 (sinh_nonneg_iff.2 hμ.le)
      calc arcosh (1 / y) * (sinh (arcosh (1 / y)) / (1 / y))
          = arcosh (1 / y) * sinh (arcosh (1 / y)) * y := by field_simp
        _ ≤ sinh (arcosh (1 / y)) * sinh (arcosh (1 / y)) * y :=
            mul_le_mul_of_nonneg_right h5 hy0.le
        _ = ((1 / y) ^ 2 - 1) * y := by rw [h4]; ring
        _ = 1 / y - y := by field_simp
    have ht : 0 < tanh (arcosh (1 / y)) := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.2 hμ) (cosh_pos _)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hϑ₀.le (mul_pos hμ ht) hsinh)
    have h6 : 1 / y - y = ϑ * (1 + ϑ) / 2 * (1 + y) / y := by
      rw [← hy1]
      field_simp
      ring
    rw [h6]
    field_simp
  have hlim : Tendsto (fun ϑ : ℝ => 2 * ((1 + ϑ / 2) * (1 - ϑ)) /
      ((1 + ϑ) * (1 + (1 + ϑ / 2) * (1 - ϑ)))) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun ϑ : ℝ => 2 * ((1 + ϑ / 2) * (1 - ϑ)) /
        ((1 + ϑ) * (1 + (1 + ϑ / 2) * (1 - ϑ)))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    norm_num at h'
    exact h'
  exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) key)

end Percolation
