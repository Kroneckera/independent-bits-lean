/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpMoments
public import Percolation.Tools.Probability.DonskerVaradhan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Integral

/-!
# Gibbs bounds for mixtures of exponential sequences

A countable mixture of bounded densities gives a lower bound on a tilted exponential
averaged over a compact scale interval.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

private theorem expWait_intervalIntegrable {f g : ℝ → ℝ} (a b : ℝ) (hf : Measurable f)
    (hg : Continuous g) (hfg : ∀ L, |f L| ≤ g L) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hg.continuousOn
  refine IntegrableOn.intervalIntegrable
    (Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_)
  · exact (isCompact_uIcc (a := a) (b := b)).measure_lt_top.ne
  · refine (ae_restrict_iff' measurableSet_uIcc).2 (ae_of_all _ fun x hx => ?_)
    rw [Real.norm_eq_abs]
    calc |f x| ≤ g x := hfg x
      _ ≤ |g x| := le_abs_self _
      _ = ‖g x‖ := (Real.norm_eq_abs _).symm
      _ ≤ C := hC x hx

/-- Bound on `u log u` for `0 ≤ u ≤ M`. -/
private theorem expWait_ulogu_bound {u M : ℝ} (hu : 0 ≤ u) (hM : u ≤ M) :
    |u * Real.log u| ≤ 1 + M ^ 2 := by
  by_cases hu0 : u = 0
  · rw [hu0]
    simp only [zero_mul, abs_zero]
    nlinarith [sq_nonneg M]
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hlog1 := Real.log_le_sub_one_of_pos hpos
    have hlog2 := Real.one_sub_inv_le_log_of_pos hpos
    have hup : u * Real.log u ≤ M ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog1 hu]
    have hlow : -1 ≤ u * Real.log u := by
      have h4 := mul_le_mul_of_nonneg_left hlog2 hu
      have h5 : u * (1 - u⁻¹) = u - 1 := by
        field_simp
      nlinarith [h4, h5]
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg M]
    · nlinarith [sq_nonneg M]

/-- Summability of `ρ_i c_i` for a uniformly bounded family. -/
private theorem expWait_summable_of_bdd {ι : Type*} (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρs : Summable ρ)
    (c : ι → ℝ) {K : ℝ} (hc : ∀ i, |c i| ≤ K) : Summable (fun i => ρ i * c i) := by
  refine Summable.of_norm_bounded (hρs.mul_right K) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ i)]
  exact mul_le_mul_of_nonneg_left (hc i) (hρ i)

/-- Summability of the mixture integrals `ρ_i ∫ Φ_i g`. -/
private theorem expWait_summable_mix {ι : Type*} (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρs : Summable ρ) (Φ : ι → (ℕ → ℝ) → ℝ) (hΦm : ∀ i, Measurable (Φ i)) {C : ℝ}
    (hΦ0 : ∀ i W, 0 ≤ Φ i W) (hΦC : ∀ i W, Φ i W ≤ C) (g : (ℕ → ℝ) → ℝ)
    (hg : Integrable g (expSeqLaw 1)) :
    Summable (fun i => ρ i * ∫ W, Φ i W * g W ∂(expSeqLaw 1)) := by
  have hbd : ∀ i, Integrable (fun W => Φ i W * g W) (expSeqLaw 1) := fun i =>
    hg.bdd_mul (hΦm i).aestronglyMeasurable (ae_of_all _ fun W => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 i W)]
      exact hΦC i W)
  refine expWait_summable_of_bdd ρ hρ hρs (fun i => ∫ W, Φ i W * g W ∂(expSeqLaw 1))
    (K := C * ∫ W, ‖g W‖ ∂(expSeqLaw 1)) fun i => ?_
  calc |∫ W, Φ i W * g W ∂(expSeqLaw 1)|
      = ‖∫ W, Φ i W * g W ∂(expSeqLaw 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ W, ‖Φ i W * g W‖ ∂(expSeqLaw 1) := norm_integral_le_integral_norm _
    _ ≤ ∫ W, C * ‖g W‖ ∂(expSeqLaw 1) := by
        refine integral_mono (hbd i).norm (hg.norm.const_mul C) (fun W => ?_)
        rw [norm_mul, Real.norm_eq_abs (Φ i W), abs_of_nonneg (hΦ0 i W)]
        exact mul_le_mul_of_nonneg_right (hΦC i W) (norm_nonneg _)
    _ = C * ∫ W, ‖g W‖ ∂(expSeqLaw 1) := integral_const_mul _ _

/-- Uniform bound on the mean of a bounded function under the exponential-wait law. -/
private theorem expWait_abs_integral_le {f : (ℕ → ℝ) → ℝ} {K : ℝ} (hK : ∀ W, |f W| ≤ K) :
    |∫ W, f W ∂(expSeqLaw 1)| ≤ K := by
  have h := norm_integral_le_of_norm_le_const (μ := expSeqLaw 1) (f := f) (C := K)
    (ae_of_all _ fun W => by rw [Real.norm_eq_abs]; exact hK W)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
  exact h

/-- Gibbs–Jensen step for a mixture: `∑_i ρ_i ∫ Φ_i v ≤ Z · Hb` whenever `∫ e^v ≤ 1`. -/
private theorem expWait_gibbs_mix {ι : Type*} (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∑' i, ρ i = 1) (Φ : ι → (ℕ → ℝ) → ℝ) (hΦm : ∀ i, Measurable (Φ i))
    (hΦ0 : ∀ i W, 0 ≤ Φ i W) {C : ℝ} (hΦC : ∀ i W, Φ i W ≤ C) {Z : ℝ} (hZ : 0 < Z)
    (hZs : ∑' i, ρ i * ∫ W, Φ i W ∂(expSeqLaw 1) = Z) {Hb : ℝ}
    (hH : ∑' i, ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1) ≤ Hb)
    (v : (ℕ → ℝ) → ℝ) (hv : Integrable v (expSeqLaw 1))
    (hev : Integrable (fun W => Real.exp (v W)) (expSeqLaw 1))
    (hev1 : ∫ W, Real.exp (v W) ∂(expSeqLaw 1) ≤ 1) :
    ∑' i, ρ i * ∫ W, Φ i W * v W ∂(expSeqLaw 1) ≤ Z * Hb := by
  have hρs : Summable ρ := expWait_summable_of_tsum_eq_one ρ hρ1
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [tsum_empty] at hρ1
    norm_num at hρ1
  obtain ⟨i0⟩ := hne
  have hC0 : 0 ≤ C := le_trans (hΦ0 i0 0) (hΦC i0 0)
  have hu_bd : ∀ i W, |Φ i W / Z| ≤ C / Z := fun i W => by
    rw [abs_of_nonneg (div_nonneg (hΦ0 i W) hZ.le)]
    exact div_le_div_of_nonneg_right (hΦC i W) hZ.le
  have hulog_bd : ∀ i W, |(Φ i W / Z) * Real.log (Φ i W / Z)| ≤ 1 + (C / Z) ^ 2 := fun i W =>
    expWait_ulogu_bound (div_nonneg (hΦ0 i W) hZ.le)
      (div_le_div_of_nonneg_right (hΦC i W) hZ.le)
  have hu_m : ∀ i, Measurable (fun W => Φ i W / Z) := fun i => (hΦm i).div_const Z
  have hulog_m : ∀ i, Measurable (fun W => (Φ i W / Z) * Real.log (Φ i W / Z)) := fun i =>
    (hu_m i).mul (hu_m i).log
  have hI_u : ∀ i, Integrable (fun W => Φ i W / Z) (expSeqLaw 1) := fun i =>
    Integrable.of_bound (hu_m i).aestronglyMeasurable (C / Z)
      (ae_of_all _ fun W => by rw [Real.norm_eq_abs]; exact hu_bd i W)
  have hI_ulog : ∀ i, Integrable (fun W => (Φ i W / Z) * Real.log (Φ i W / Z)) (expSeqLaw 1) :=
    fun i => Integrable.of_bound (hulog_m i).aestronglyMeasurable (1 + (C / Z) ^ 2)
      (ae_of_all _ fun W => by rw [Real.norm_eq_abs]; exact hulog_bd i W)
  have hI_uv : ∀ i, Integrable (fun W => (Φ i W / Z) * v W) (expSeqLaw 1) := fun i =>
    hv.bdd_mul (hu_m i).aestronglyMeasurable (ae_of_all _ fun W => by
      rw [Real.norm_eq_abs]; exact hu_bd i W)
  have hper : ∀ i, ∫ W, (Φ i W / Z) * v W ∂(expSeqLaw 1) ≤
      (∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) - (∫ W, Φ i W / Z ∂(expSeqLaw 1))
        + ∫ W, Real.exp (v W) ∂(expSeqLaw 1) := by
    intro i
    have hA : Integrable (fun W => Φ i W / Z * Real.log (Φ i W / Z) - Φ i W / Z)
        (expSeqLaw 1) := (hI_ulog i).sub (hI_u i)
    have hB : Integrable (fun W => (Φ i W / Z * Real.log (Φ i W / Z) - Φ i W / Z) +
        Real.exp (v W)) (expSeqLaw 1) := hA.add hev
    have hm := integral_mono (hI_uv i) hB
      (fun W => mul_le_mul_log_sub_add_exp (b := v W) (div_nonneg (hΦ0 i W) hZ.le))
    rw [integral_add hA hev, integral_sub (hI_ulog i) (hI_u i)] at hm
    exact hm
  have hΦv : ∀ i, ∫ W, Φ i W * v W ∂(expSeqLaw 1) =
      Z * ∫ W, (Φ i W / Z) * v W ∂(expSeqLaw 1) := fun i => by
    rw [← integral_const_mul]
    congr 1
    funext W
    field_simp
  have hper' : ∀ i, ∫ W, Φ i W * v W ∂(expSeqLaw 1) ≤
      Z * ((∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ∫ W, Real.exp (v W) ∂(expSeqLaw 1)) := fun i => by
    rw [hΦv i]
    exact mul_le_mul_of_nonneg_left (hper i) hZ.le
  have hE0 : 0 ≤ ∫ W, Real.exp (v W) ∂(expSeqLaw 1) :=
    integral_nonneg fun W => (Real.exp_pos _).le
  have hsL : Summable (fun i => ρ i * ∫ W, Φ i W * v W ∂(expSeqLaw 1)) :=
    expWait_summable_mix ρ hρ hρs Φ hΦm hΦ0 hΦC v hv
  have hsA : Summable (fun i => ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) :=
    expWait_summable_of_bdd ρ hρ hρs _ (K := 1 + (C / Z) ^ 2) fun i =>
      expWait_abs_integral_le (hulog_bd i)
  have hsB : Summable (fun i => ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1)) :=
    expWait_summable_of_bdd ρ hρ hρs _ (K := C / Z) fun i => expWait_abs_integral_le (hu_bd i)
  have hsE : Summable (fun i => ρ i * ∫ W, Real.exp (v W) ∂(expSeqLaw 1)) :=
    expWait_summable_of_bdd ρ hρ hρs _ (K := 1) fun i => by
      rw [abs_of_nonneg hE0]
      exact hev1
  have hsplit : ∑' i, ρ i * (Z * ((∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ∫ W, Real.exp (v W) ∂(expSeqLaw 1))) =
      Z * ((∑' i, ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∑' i, ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1)) +
        ∑' i, ρ i * ∫ W, Real.exp (v W) ∂(expSeqLaw 1)) := by
    have e1 : (fun i => ρ i * (Z * ((∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ∫ W, Real.exp (v W) ∂(expSeqLaw 1)))) =
        fun i => Z * ((ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
          (ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ρ i * ∫ W, Real.exp (v W) ∂(expSeqLaw 1)) :=
      funext fun i => by ring
    rw [e1, tsum_mul_left, Summable.tsum_add (hsA.sub hsB) hsE, Summable.tsum_sub hsA hsB]
  have hBsum : ∑' i, ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1) = 1 := by
    have e2 : (fun i => ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1)) =
        fun i => (ρ i * ∫ W, Φ i W ∂(expSeqLaw 1)) / Z := funext fun i => by
      rw [integral_div]
      ring
    rw [e2, tsum_div_const, hZs, div_self hZ.ne']
  have hEsum : ∑' i, ρ i * ∫ W, Real.exp (v W) ∂(expSeqLaw 1) =
      ∫ W, Real.exp (v W) ∂(expSeqLaw 1) := by
    rw [tsum_mul_right, hρ1, one_mul]
  have hsum1 : ∑' i, ρ i * ∫ W, Φ i W * v W ∂(expSeqLaw 1) ≤
      ∑' i, ρ i * (Z * ((∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ∫ W, Real.exp (v W) ∂(expSeqLaw 1))) := by
    refine Summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hper' i) (hρ i)) hsL ?_
    have e3 : (fun i => ρ i * (Z * ((∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ∫ W, Real.exp (v W) ∂(expSeqLaw 1)))) =
        fun i => Z * ((ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
          (ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1)) + ρ i * ∫ W, Real.exp (v W) ∂(expSeqLaw 1)) :=
      funext fun i => by ring
    rw [e3]
    exact ((((hsA.sub hsB).add hsE)).mul_left Z)
  calc ∑' i, ρ i * ∫ W, Φ i W * v W ∂(expSeqLaw 1)
      ≤ _ := hsum1
    _ = Z * ((∑' i, ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂(expSeqLaw 1)) -
        (∑' i, ρ i * ∫ W, Φ i W / Z ∂(expSeqLaw 1)) +
        ∑' i, ρ i * ∫ W, Real.exp (v W) ∂(expSeqLaw 1)) := hsplit
    _ ≤ Z * Hb := by
        rw [hBsum, hEsum]
        exact mul_le_mul_of_nonneg_left (by linarith) hZ.le

/-- Gibbs upper bound on the tilted mean `μX`: `μX ≤ √(2 Hb ∑ abar_k^2)`. -/
private theorem expWait_gibbs_mu_le_sqrt {ι : Type*} (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∑' i, ρ i = 1) (Φ : ι → (ℕ → ℝ) → ℝ) (hΦm : ∀ i, Measurable (Φ i))
    (hΦ0 : ∀ i W, 0 ≤ Φ i W) {C : ℝ} (hΦC : ∀ i W, Φ i W ≤ C) {Z : ℝ} (hZ : 0 < Z)
    (hZs : ∑' i, ρ i * ∫ W, Φ i W ∂expSeqLaw 1 = Z) {Hb : ℝ} (hHb : 0 ≤ Hb)
    (hH : ∑' i, ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂expSeqLaw 1 ≤ Hb)
    (N : ℕ) (abar : ℕ → ℝ) (habar0 : ∀ k, 0 ≤ abar k)
    (Φbar : (ℕ → ℝ) → ℝ) (hΦbar_I : Integrable Φbar (expSeqLaw 1))
    (hΦbar_int : ∫ W, Φbar W ∂expSeqLaw 1 = Z)
    (hΦbar_mul : ∀ g : (ℕ → ℝ) → ℝ, Integrable g (expSeqLaw 1) →
      Integrable (fun W => Φbar W * g W) (expSeqLaw 1))
    (hex : ∀ g : (ℕ → ℝ) → ℝ, Integrable g (expSeqLaw 1) →
      ∑' i, ρ i * ∫ W, Φ i W * g W ∂expSeqLaw 1 = ∫ W, Φbar W * g W ∂expSeqLaw 1)
    (hX_int : Integrable (fun W : ℕ → ℝ => ∑ k ∈ Finset.range N, abar k * (1 - W k)) (expSeqLaw 1))
    {μX : ℝ}
    (hμXZ : ∫ W, Φbar W * (∑ k ∈ Finset.range N, abar k * (1 - W k)) ∂expSeqLaw 1 = μX * Z) :
    μX ≤ Real.sqrt (2 * Hb * ∑ k ∈ Finset.range N, abar k ^ 2) := by
  have hPP : IsProbabilityMeasure (expSeqLaw 1) := isProbabilityMeasure_expSeqLaw_one
  have hGibbs : ∀ lam : ℝ, 0 ≤ lam →
      lam * μX - lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2) ≤ Hb := by
    intro lam hlam
    obtain ⟨v, hv⟩ : ∃ f : (ℕ → ℝ) → ℝ, f = fun W => lam *
        (∑ k ∈ Finset.range N, abar k * (1 - W k)) - lam ^ 2 / 2 *
          (∑ k ∈ Finset.range N, abar k ^ 2) := ⟨_, rfl⟩
    have hv_int : Integrable v (expSeqLaw 1) := by
      rw [hv]
      exact (hX_int.const_mul lam).sub (integrable_const _)
    have hprod := (expWait_prod_expSeq (Finset.range N) (fun k => lam * abar k)
      (fun k _ => by have := mul_nonneg hlam (habar0 k); linarith)).1
    have hexp_eq : (fun W => Real.exp (v W)) = fun W =>
        Real.exp (-(lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2))) *
          ∏ k ∈ Finset.range N, Real.exp (lam * abar k * (1 - W k)) := by
      funext W
      simp only [hv]
      have hsum : lam * (∑ k ∈ Finset.range N, abar k * (1 - W k)) =
          ∑ k ∈ Finset.range N, lam * abar k * (1 - W k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h1 : Real.exp (lam * (∑ k ∈ Finset.range N, abar k * (1 - W k)) -
          lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2)) =
          Real.exp (-(lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2))) *
            Real.exp (lam * (∑ k ∈ Finset.range N, abar k * (1 - W k))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h1, hsum, Real.exp_sum]
    have hexp_int : Integrable (fun W => Real.exp (v W)) (expSeqLaw 1) := by
      rw [hexp_eq]
      exact hprod.const_mul _
    have hexp_le : ∫ W, Real.exp (v W) ∂(expSeqLaw 1) ≤ 1 := by
      rw [hexp_eq, integral_const_mul]
      have hmgf := expWait_mgf_le N abar habar0 lam hlam
      have hprod_eq : ∫ W, ∏ k ∈ Finset.range N, Real.exp (lam * abar k * (1 - W k))
          ∂(expSeqLaw 1) = ∫ W, Real.exp (lam * ∑ k ∈ Finset.range N, abar k * (1 - W k))
          ∂(expSeqLaw 1) := by
        refine integral_congr_ae (ae_of_all _ fun W => ?_)
        dsimp only
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hprod_eq]
      calc Real.exp (-(lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2))) *
            ∫ W, Real.exp (lam * ∑ k ∈ Finset.range N, abar k * (1 - W k)) ∂(expSeqLaw 1)
          ≤ Real.exp (-(lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2))) *
            Real.exp (lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2)) :=
            mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hmix := expWait_gibbs_mix ρ hρ hρ1 Φ hΦm hΦ0 hΦC hZ hZs hH v hv_int hexp_int hexp_le
    rw [hex v hv_int] at hmix
    have hΦv : ∫ W, Φbar W * v W ∂(expSeqLaw 1) = lam * (μX * Z) -
        lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2) * Z := by
      have hsplit : (fun W => Φbar W * v W) = fun W => lam *
          (Φbar W * (∑ k ∈ Finset.range N, abar k * (1 - W k))) -
          (lam ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2)) * Φbar W := by
        funext W
        rw [hv]
        ring
      rw [hsplit, integral_sub ((hΦbar_mul _ hX_int).const_mul lam) (hΦbar_I.const_mul _),
        integral_const_mul, integral_const_mul, hμXZ, hΦbar_int]
    rw [hΦv] at hmix
    refine le_of_mul_le_mul_right ?_ hZ
    linarith
  by_contra hcon
  rw [not_le] at hcon
  have hT0 : 0 ≤ ∑ k ∈ Finset.range N, abar k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsqrt0 := Real.sqrt_nonneg (2 * Hb * ∑ k ∈ Finset.range N, abar k ^ 2)
  have hμpos : 0 < μX := lt_of_le_of_lt hsqrt0 hcon
  have hsq : 2 * Hb * (∑ k ∈ Finset.range N, abar k ^ 2) < μX ^ 2 := by
    have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Hb * (∑ k ∈ Finset.range N, abar k ^ 2) by
      positivity)
    have h2 : Real.sqrt (2 * Hb * ∑ k ∈ Finset.range N, abar k ^ 2) ^ 2 < μX ^ 2 :=
      pow_lt_pow_left₀ hcon hsqrt0 two_ne_zero
    linarith
  rcases hT0.eq_or_lt with hT | hTpos
  · have h := hGibbs ((Hb + 1) / μX) (div_nonneg (by linarith) hμpos.le)
    rw [← hT] at h
    have e : (Hb + 1) / μX * μX = Hb + 1 := div_mul_cancel₀ _ hμpos.ne'
    nlinarith [h, e]
  · have h := hGibbs (μX / (∑ k ∈ Finset.range N, abar k ^ 2)) (div_nonneg hμpos.le hTpos.le)
    have key : μX / (∑ k ∈ Finset.range N, abar k ^ 2) * μX -
        (μX / (∑ k ∈ Finset.range N, abar k ^ 2)) ^ 2 / 2 * (∑ k ∈ Finset.range N, abar k ^ 2) =
        μX ^ 2 / (2 * (∑ k ∈ Finset.range N, abar k ^ 2)) := by
      field_simp
      ring
    rw [key, div_le_iff₀ (by positivity)] at h
    linarith

/-- Tangent-line lower bound in the Gibbs–Jensen core (§7):
`Z * exp (-βbar - μX) * J ≤ ∫ L in L₀..L₁, w L * Gf L`. -/
private theorem expWait_gibbs_tangent_lb {L₀ L₁ : ℝ} (hL : L₀ ≤ L₁) (w : ℝ → ℝ) (hw0 : ∀ L, 0 ≤ w L)
    (N : ℕ) (a : ℕ → ℝ → ℝ) (β : ℝ → ℝ) {Z J βbar μX : ℝ} (hJ : J = ∫ L in L₀..L₁, w L)
    (Φbar : (ℕ → ℝ) → ℝ) (hΦbar_0 : ∀ W, 0 ≤ Φbar W) (hΦbar_I : Integrable Φbar (expSeqLaw 1))
    (hΦbar_int : ∫ W, Φbar W ∂expSeqLaw 1 = Z)
    (hΦbar_mul : ∀ g : (ℕ → ℝ) → ℝ, Integrable g (expSeqLaw 1) →
      Integrable (fun W => Φbar W * g W) (expSeqLaw 1))
    (abar M : ℕ → ℝ) (hM : ∀ k, M k = ∫ W, Φbar W * (1 - W k) ∂expSeqLaw 1)
    (hint_a : ∀ k, ∫ L in L₀..L₁, w L * a k L = abar k * J)
    (hwa_int : ∀ k, IntervalIntegrable (fun L => w L * a k L) MeasureTheory.volume L₀ L₁)
    (hw_int : IntervalIntegrable w MeasureTheory.volume L₀ L₁)
    (hwβ_int : IntervalIntegrable (fun L => w L * β L) MeasureTheory.volume L₀ L₁)
    (hwβ_eq : ∫ L in L₀..L₁, w L * β L = βbar * J)
    (hsumM : ∑ k ∈ Finset.range N, abar k * M k = μX * Z)
    (Gf : ℝ → ℝ)
    (hΨint : ∀ L, Integrable (fun W : ℕ → ℝ =>
      Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k))) (expSeqLaw 1))
    (hGf_eq : ∀ L, Gf L = ∫ W, Φbar W *
      Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂expSeqLaw 1)
    (hwG_int : IntervalIntegrable (fun L => w L * Gf L) MeasureTheory.volume L₀ L₁) :
    Z * Real.exp (-βbar - μX) * J ≤ ∫ L in L₀..L₁, w L * Gf L := by
  have hPP : IsProbabilityMeasure (expSeqLaw 1) := isProbabilityMeasure_expSeqLaw_one
  have hA : ∀ L, Real.exp (-βbar - μX) * ((1 + (βbar - β L) + μX) * Z -
      ∑ k ∈ Finset.range N, a k L * M k) ≤ Gf L := by
    intro L
    have hY : Integrable (fun W : ℕ → ℝ => ∑ k ∈ Finset.range N, a k L * (1 - W k))
        (expSeqLaw 1) :=
      integrable_finsetSum _ fun k _ => (expWait_one_sub_integrable k).const_mul (a k L)
    have hAY : Integrable (fun W : ℕ → ℝ =>
        (1 + (βbar - β L) + μX) - ∑ k ∈ Finset.range N, a k L * (1 - W k)) (expSeqLaw 1) :=
      (integrable_const _).sub hY
    have hcomp : ∫ W, Φbar W * ((1 + (βbar - β L) + μX) -
        ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) =
        (1 + (βbar - β L) + μX) * Z - ∑ k ∈ Finset.range N, a k L * M k := by
      have hsplit : (fun W => Φbar W * ((1 + (βbar - β L) + μX) -
          ∑ k ∈ Finset.range N, a k L * (1 - W k))) =
          fun W => (1 + (βbar - β L) + μX) * Φbar W -
            ∑ k ∈ Finset.range N, a k L * (Φbar W * (1 - W k)) := by
        funext W; rw [mul_sub, Finset.mul_sum]; congr 1
        · ring
        · exact Finset.sum_congr rfl fun k _ => by ring
      have hI2 : Integrable (fun W => ∑ k ∈ Finset.range N, a k L * (Φbar W * (1 - W k)))
          (expSeqLaw 1) :=
        integrable_finsetSum _ fun k _ => (hΦbar_mul _ (expWait_one_sub_integrable k)).const_mul _
      rw [hsplit, integral_sub (hΦbar_I.const_mul _) hI2, integral_const_mul, hΦbar_int,
        integral_finsetSum _ fun k _ => (hΦbar_mul _ (expWait_one_sub_integrable k)).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, ← hM k]
    have hlow : ∫ W, Real.exp (-βbar - μX) * (Φbar W * ((1 + (βbar - β L) + μX) -
        ∑ k ∈ Finset.range N, a k L * (1 - W k))) ∂(expSeqLaw 1) ≤ Gf L := by
      rw [hGf_eq]
      refine integral_mono ((hΦbar_mul _ hAY).const_mul _) (hΦbar_mul _ (hΨint L)) fun W => ?_
      have key : Real.exp (-βbar - μX) * ((1 + (βbar - β L) + μX) -
          ∑ k ∈ Finset.range N, a k L * (1 - W k)) ≤
          Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) := by
        have h1 := Real.add_one_le_exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k) -
          (-βbar - μX))
        have h2 : Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) =
            Real.exp (-βbar - μX) * Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k) -
              (-βbar - μX)) := by rw [← Real.exp_add]; congr 1; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      calc Real.exp (-βbar - μX) * (Φbar W * ((1 + (βbar - β L) + μX) -
              ∑ k ∈ Finset.range N, a k L * (1 - W k)))
          = Φbar W * (Real.exp (-βbar - μX) * ((1 + (βbar - β L) + μX) -
              ∑ k ∈ Finset.range N, a k L * (1 - W k))) := by ring
        _ ≤ Φbar W * Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) :=
            mul_le_mul_of_nonneg_left key (hΦbar_0 W)
    calc Real.exp (-βbar - μX) * ((1 + (βbar - β L) + μX) * Z - ∑ k ∈ Finset.range N, a k L * M k)
        = Real.exp (-βbar - μX) * ∫ W, Φbar W * ((1 + (βbar - β L) + μX) -
            ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) := by rw [hcomp]
      _ = ∫ W, Real.exp (-βbar - μX) * (Φbar W * ((1 + (βbar - β L) + μX) -
            ∑ k ∈ Finset.range N, a k L * (1 - W k))) ∂(expSeqLaw 1) :=
          (integral_const_mul _ _).symm
      _ ≤ Gf L := hlow
  have hpt : ∀ L, w L * ((1 + (βbar - β L) + μX) * Z - ∑ k ∈ Finset.range N, a k L * M k) =
      ((1 + βbar + μX) * Z) * w L - Z * (w L * β L) -
        ∑ k ∈ Finset.range N, M k * (w L * a k L) := by
    intro L; rw [mul_sub, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hG1 := hw_int.const_mul ((1 + βbar + μX) * Z)
  have hG2 := hwβ_int.const_mul Z
  have hG3 : IntervalIntegrable (fun L => ∑ k ∈ Finset.range N, M k * (w L * a k L))
      MeasureTheory.volume L₀ L₁ := by
    have h := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := L₀) (b := L₁)
      (Finset.range N) (f := fun k L => M k * (w L * a k L)) (fun k _ => (hwa_int k).const_mul _)
    convert h using 1; funext L; rw [Finset.sum_apply]
  have hRint : IntervalIntegrable (fun L => w L * ((1 + (βbar - β L) + μX) * Z -
      ∑ k ∈ Finset.range N, a k L * M k)) MeasureTheory.volume L₀ L₁ := by
    rw [show (fun L => w L * ((1 + (βbar - β L) + μX) * Z - ∑ k ∈ Finset.range N, a k L * M k)) =
        fun L => ((1 + βbar + μX) * Z) * w L - Z * (w L * β L) -
          ∑ k ∈ Finset.range N, M k * (w L * a k L) from funext hpt]
    exact (hG1.sub hG2).sub hG3
  have hLint : ∫ L in L₀..L₁, w L * ((1 + (βbar - β L) + μX) * Z -
      ∑ k ∈ Finset.range N, a k L * M k) = Z * J := by
    simp only [hpt]
    rw [intervalIntegral.integral_sub (hG1.sub hG2) hG3,
      intervalIntegral.integral_sub hG1 hG2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← hJ, hwβ_eq, intervalIntegral.integral_finsetSum]
    · have hsumJ : ∑ k ∈ Finset.range N, ∫ L in L₀..L₁, M k * (w L * a k L) =
          ∑ k ∈ Finset.range N, M k * (abar k * J) :=
        Finset.sum_congr rfl fun k _ => by rw [intervalIntegral.integral_const_mul, ← hint_a k]
      rw [hsumJ, show ∑ k ∈ Finset.range N, M k * (abar k * J) = J * (μX * Z) by
        rw [← hsumM, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
      ring
    · intro k _; exact (hwa_int k).const_mul _
  calc Z * Real.exp (-βbar - μX) * J
      = Real.exp (-βbar - μX) * ∫ L in L₀..L₁, w L * ((1 + (βbar - β L) + μX) * Z -
          ∑ k ∈ Finset.range N, a k L * M k) := by rw [hLint]; ring
    _ = ∫ L in L₀..L₁, Real.exp (-βbar - μX) * (w L * ((1 + (βbar - β L) + μX) * Z -
          ∑ k ∈ Finset.range N, a k L * M k)) := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ L in L₀..L₁, w L * Gf L := by
        refine intervalIntegral.integral_mono_on hL (hRint.const_mul _) hwG_int fun L _ => ?_
        calc Real.exp (-βbar - μX) * (w L * ((1 + (βbar - β L) + μX) * Z -
                ∑ k ∈ Finset.range N, a k L * M k))
            = w L * (Real.exp (-βbar - μX) * ((1 + (βbar - β L) + μX) * Z -
                ∑ k ∈ Finset.range N, a k L * M k)) := by ring
          _ ≤ w L * Gf L := mul_le_mul_of_nonneg_left (hA L) (hw0 L)

/-- Gibbs–Jensen core (§7): for a countable mixture of exterior weights `Φ i` (normalized by `Z`),
the scale-averaged tilted exponential is at least `Z · exp (-(β̄ + √(2 H S))) · J`. -/
theorem gibbsMixture_lower_bound {ι : Type*} [Countable ι] (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρ1 : ∑' i, ρ i = 1) (Φ : ι → (ℕ → ℝ) → ℝ) (hΦm : ∀ i, Measurable (Φ i))
    (hΦ0 : ∀ i W, 0 ≤ Φ i W) {C : ℝ} (hΦC : ∀ i W, Φ i W ≤ C) {Z : ℝ} (hZ : 0 < Z)
    (hZs : ∑' i, ρ i * ∫ W, Φ i W ∂expSeqLaw 1 = Z) {Hb : ℝ} (hHb : 0 ≤ Hb)
    (hH : ∑' i, ρ i * ∫ W, (Φ i W / Z) * Real.log (Φ i W / Z) ∂expSeqLaw 1 ≤ Hb)
    {L₀ L₁ : ℝ} (hL : L₀ ≤ L₁) (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ L, 0 ≤ w L)
    (N : ℕ) (a : ℕ → ℝ → ℝ) (β : ℝ → ℝ) (ha : ∀ k, Measurable (a k))
    (ha0 : ∀ k L, 0 ≤ a k L) (ha1 : ∀ k L, a k L ≤ 1 / 2) (hβ : Measurable β)
    (hβ0 : ∀ L, 0 ≤ β L) (hβb : ∀ L, β L ≤ 1) {J : ℝ} (hJ : J = ∫ L in L₀..L₁, w L)
    (hJpos : 0 < J) :
    Z * Real.exp (-((∫ L in L₀..L₁, w L * β L) / J +
        Real.sqrt (2 * Hb * ∑ k ∈ Finset.range N, ((∫ L in L₀..L₁, w L * a k L) / J) ^ 2))) * J ≤
      ∫ L in L₀..L₁, w L * ∑' i, ρ i * ∫ W, Φ i W *
        Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂expSeqLaw 1 := by
  have hPP : IsProbabilityMeasure (expSeqLaw 1) := isProbabilityMeasure_expSeqLaw_one
  have hρs : Summable ρ := expWait_summable_of_tsum_eq_one ρ hρ1
  obtain ⟨Φbar, hΦbar⟩ : ∃ f : (ℕ → ℝ) → ℝ, f = fun W => ∑' i, ρ i * Φ i W := ⟨_, rfl⟩
  have hΦsum : ∀ W, Summable (fun i => ρ i * Φ i W) := fun W =>
    expWait_summable_of_bdd ρ hρ hρs (fun i => Φ i W) (K := C) fun i => by
      rw [abs_of_nonneg (hΦ0 i W)]; exact hΦC i W
  have hΦbar_m : Measurable Φbar := by
    rw [hΦbar]; exact Measurable.tsum fun i => (hΦm i).const_mul (ρ i)
  have hΦbar_0 : ∀ W, 0 ≤ Φbar W := fun W => by
    rw [hΦbar]; exact tsum_nonneg fun i => mul_nonneg (hρ i) (hΦ0 i W)
  have hΦbar_C : ∀ W, Φbar W ≤ C := fun W => by
    rw [hΦbar]
    calc ∑' i, ρ i * Φ i W ≤ ∑' i, ρ i * C :=
          (hΦsum W).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (hΦC i W) (hρ i))
            (hρs.mul_right C)
      _ = C := by rw [tsum_mul_right, hρ1, one_mul]
  have hΦbar_I : Integrable (fun W => Φbar W) (expSeqLaw 1) :=
    Integrable.of_bound hΦbar_m.aestronglyMeasurable C (ae_of_all _ fun W => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦbar_0 W)]; exact hΦbar_C W)
  have hΦbar_mul : ∀ g : (ℕ → ℝ) → ℝ, Integrable g (expSeqLaw 1) →
      Integrable (fun W => Φbar W * g W) (expSeqLaw 1) := fun g hg =>
    hg.bdd_mul hΦbar_m.aestronglyMeasurable (ae_of_all _ fun W => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦbar_0 W)]; exact hΦbar_C W)
  have hex : ∀ g : (ℕ → ℝ) → ℝ, Integrable g (expSeqLaw 1) →
      ∑' i, ρ i * ∫ W, Φ i W * g W ∂(expSeqLaw 1) = ∫ W, Φbar W * g W ∂(expSeqLaw 1) :=
    fun g hg => by rw [hΦbar]; exact expWait_exchange ρ hρ hρs Φ hΦm hΦ0 hΦC g hg
  have hΦbar_int : ∫ W, Φbar W ∂(expSeqLaw 1) = Z := by
    have h := hex (fun _ => (1 : ℝ)) (integrable_const 1)
    simp only [mul_one] at h; rw [hZs] at h; exact h.symm
  obtain ⟨abar, habar⟩ : ∃ f : ℕ → ℝ, f = fun k => (∫ L in L₀..L₁, w L * a k L) / J := ⟨_, rfl⟩
  have hab_eq : ∀ k, (∫ L in L₀..L₁, w L * a k L) / J = abar k := fun k => by rw [habar]
  have hint_a : ∀ k, ∫ L in L₀..L₁, w L * a k L = abar k * J := fun k => by
    rw [← hab_eq k, div_mul_cancel₀ _ hJpos.ne']
  have hwa_int : ∀ k, IntervalIntegrable (fun L => w L * a k L) MeasureTheory.volume L₀ L₁ :=
    fun k => expWait_intervalIntegrable L₀ L₁ (hw.measurable.mul (ha k))
      (g := fun L => w L * (1 / 2)) (hw.mul continuous_const) fun L => by
        rw [abs_of_nonneg (mul_nonneg (hw0 L) (ha0 k L))]
        exact mul_le_mul_of_nonneg_left (ha1 k L) (hw0 L)
  have hw_int : IntervalIntegrable w MeasureTheory.volume L₀ L₁ := hw.intervalIntegrable L₀ L₁
  have hwβ_int : IntervalIntegrable (fun L => w L * β L) MeasureTheory.volume L₀ L₁ :=
    expWait_intervalIntegrable L₀ L₁ (hw.measurable.mul hβ) (g := w) hw fun L => by
      rw [abs_of_nonneg (mul_nonneg (hw0 L) (hβ0 L))]
      exact mul_le_of_le_one_right (hw0 L) (hβb L)
  have habar0 : ∀ k, 0 ≤ abar k := fun k => by
    rw [← hab_eq k]
    exact div_nonneg (intervalIntegral.integral_nonneg hL fun L _ =>
      mul_nonneg (hw0 L) (ha0 k L)) hJpos.le
  have habar1 : ∀ k, abar k ≤ 1 / 2 := fun k => by
    have h := intervalIntegral.integral_mono_on hL (hwa_int k) (hw_int.mul_const (1 / 2))
      (fun L _ => mul_le_mul_of_nonneg_left (ha1 k L) (hw0 L))
    rw [intervalIntegral.integral_mul_const, ← hJ] at h
    rw [← hab_eq k, div_le_iff₀ hJpos]; linarith
  have hX_int : Integrable (fun W : ℕ → ℝ => ∑ k ∈ Finset.range N, abar k * (1 - W k))
      (expSeqLaw 1) :=
    expWait_X_integrable (Finset.range N) abar (fun k _ => habar0 k) (fun k _ => habar1 k)
  obtain ⟨M, hM⟩ : ∃ f : ℕ → ℝ, f = fun k => ∫ W, Φbar W * (1 - W k) ∂(expSeqLaw 1) := ⟨_, rfl⟩
  have hΦX : ∫ W, Φbar W * (∑ k ∈ Finset.range N, abar k * (1 - W k)) ∂(expSeqLaw 1) =
      ∑ k ∈ Finset.range N, abar k * M k := by
    have hsplit : (fun W => Φbar W * (∑ k ∈ Finset.range N, abar k * (1 - W k))) =
        fun W => ∑ k ∈ Finset.range N, abar k * (Φbar W * (1 - W k)) := by
      funext W; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, hM]
    · intro k _; exact (hΦbar_mul _ (expWait_one_sub_integrable k)).const_mul (abar k)
  obtain ⟨μX, hμX⟩ : ∃ x : ℝ, x = (∫ W, Φbar W * (∑ k ∈ Finset.range N, abar k * (1 - W k))
      ∂(expSeqLaw 1)) / Z := ⟨_, rfl⟩
  have hμXZ : ∫ W, Φbar W * (∑ k ∈ Finset.range N, abar k * (1 - W k)) ∂(expSeqLaw 1) =
      μX * Z := by rw [hμX, div_mul_cancel₀ _ hZ.ne']
  have hsumM : ∑ k ∈ Finset.range N, abar k * M k = μX * Z := by rw [← hΦX, hμXZ]
  obtain ⟨βbar, hβbar⟩ : ∃ x : ℝ, x = (∫ L in L₀..L₁, w L * β L) / J := ⟨_, rfl⟩
  have hwβ_eq : ∫ L in L₀..L₁, w L * β L = βbar * J := by rw [hβbar, div_mul_cancel₀ _ hJpos.ne']
  obtain ⟨Gf, hGf⟩ : ∃ f : ℝ → ℝ, f = fun L => ∑' i, ρ i * ∫ W, Φ i W *
      Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) := ⟨_, rfl⟩
  have hΨint : ∀ L, Integrable (fun W : ℕ → ℝ =>
      Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k))) (expSeqLaw 1) :=
    fun L => expWait_Psi_integrable (β L) N (fun k => a k L) (fun k => ha1 k L)
  have hGf_eq : ∀ L, Gf L = ∫ W, Φbar W *
      Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) :=
    fun L => by rw [hGf]; exact hex _ (hΨint L)
  have hΨm : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      Real.exp (-β p.1 - ∑ k ∈ Finset.range N, a k p.1 * (1 - p.2 k))) :=
    ((hβ.comp measurable_fst).neg.sub (Finset.measurable_sum _ fun k _ =>
      ((ha k).comp measurable_fst).mul
        (measurable_const.sub ((measurable_pi_apply k).comp measurable_snd)))).exp
  have hGf_m : Measurable Gf := by
    have hF : StronglyMeasurable (Function.uncurry fun (L : ℝ) (W : ℕ → ℝ) =>
        Φbar W * Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k))) :=
      ((hΦbar_m.comp measurable_snd).mul hΨm).stronglyMeasurable
    rw [show Gf = fun L => ∫ W, Φbar W *
        Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) from funext hGf_eq]
    exact (StronglyMeasurable.integral_prod_right (ν := expSeqLaw 1) hF).measurable
  have hC0 : 0 ≤ C := le_trans (hΦbar_0 0) (hΦbar_C 0)
  have hGf_0 : ∀ L, 0 ≤ Gf L := fun L => by
    rw [hGf_eq]; exact integral_nonneg fun W => mul_nonneg (hΦbar_0 W) (Real.exp_pos _).le
  have hGf_B : ∀ L, Gf L ≤ C * 2 ^ N := fun L => by
    rw [hGf_eq]
    calc ∫ W, Φbar W * Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1)
        ≤ ∫ W, C * Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) :=
          integral_mono (hΦbar_mul _ (hΨint L)) ((hΨint L).const_mul C)
            (fun W => mul_le_mul_of_nonneg_right (hΦbar_C W) (Real.exp_pos _).le)
      _ = C * ∫ W, Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1) :=
          integral_const_mul _ _
      _ ≤ C * 2 ^ N := mul_le_mul_of_nonneg_left
          (expWait_Psi_integral_le (β L) (hβ0 L) N (fun k => a k L) (fun k => ha0 k L)
            (fun k => ha1 k L)) hC0
  have hwG_int : IntervalIntegrable (fun L => w L * Gf L) MeasureTheory.volume L₀ L₁ :=
    expWait_intervalIntegrable L₀ L₁ (hw.measurable.mul hGf_m) (g := fun L => w L * (C * 2 ^ N))
      (hw.mul continuous_const) fun L => by
        rw [abs_of_nonneg (mul_nonneg (hw0 L) (hGf_0 L))]
        exact mul_le_mul_of_nonneg_left (hGf_B L) (hw0 L)
  have hμ_bound := expWait_gibbs_mu_le_sqrt ρ hρ hρ1 Φ hΦm hΦ0 hΦC hZ hZs hHb hH N abar habar0
    Φbar hΦbar_I hΦbar_int hΦbar_mul hex hX_int hμXZ
  have hcexp : Real.exp (-(βbar + Real.sqrt (2 * Hb * ∑ k ∈ Finset.range N, abar k ^ 2))) ≤
      Real.exp (-βbar - μX) := Real.exp_le_exp.2 (by linarith)
  have htan := expWait_gibbs_tangent_lb hL w hw0 N a β hJ Φbar hΦbar_0 hΦbar_I hΦbar_int hΦbar_mul
    abar M (fun k => by rw [hM]) hint_a hwa_int hw_int hwβ_int hwβ_eq hsumM Gf hΨint hGf_eq hwG_int
  have hGoalL : (∫ L in L₀..L₁, w L * β L) / J + Real.sqrt (2 * Hb *
      ∑ k ∈ Finset.range N, ((∫ L in L₀..L₁, w L * a k L) / J) ^ 2) =
      βbar + Real.sqrt (2 * Hb * ∑ k ∈ Finset.range N, abar k ^ 2) := by
    simp only [hab_eq, ← hβbar]
  have hGoalR : (∫ L in L₀..L₁, w L * ∑' i, ρ i * ∫ W, Φ i W *
      Real.exp (-β L - ∑ k ∈ Finset.range N, a k L * (1 - W k)) ∂(expSeqLaw 1)) =
      ∫ L in L₀..L₁, w L * Gf L := by congr 1; funext L; rw [hGf]
  rw [hGoalL, hGoalR]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcexp hZ.le) hJpos.le).trans htan

end ProbabilityTheory
