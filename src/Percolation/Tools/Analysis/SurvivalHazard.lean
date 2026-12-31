/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrated hazards and survival functions

For a bounded measurable nonnegative speed we compute the survival density and
truncated age integrals on finite and infinite intervals.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset Filter

namespace MeasureTheory

private theorem absolutelyContinuousOnInterval_comp_contDiff {f S : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 1 f) (hS : AbsolutelyContinuousOnInterval S a b) :
    AbsolutelyContinuousOnInterval (fun v => f (S v)) a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hS.continuousOn
  have hmaps : Set.MapsTo S (Set.uIcc a b) (Set.Icc (-M) M) := fun x hx =>
    abs_le.1 (by simpa [Real.norm_eq_abs] using hM x hx)
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval hmaps hS

private theorem absolutelyContinuousOnInterval_exp_comp {S : ℝ → ℝ} {a b w : ℝ}
    (hS : AbsolutelyContinuousOnInterval S a b) :
    AbsolutelyContinuousOnInterval (fun v => Real.exp (-S v / w)) a b :=
  absolutelyContinuousOnInterval_comp_contDiff (f := fun y : ℝ => Real.exp (-y / w))
    (Real.contDiff_exp.comp (contDiff_id.neg.div_const w)) hS

private theorem intervalIntegrable_of_bounds {U : ℝ → ℝ} {a b : ℝ}
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1) :
    IntervalIntegrable U volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hUm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => by
      dsimp only; rw [Real.norm_of_nonneg (hU0 u)]; exact hU1 u)

/-- **Measurable finite-horizon normalization**: for any measurable `U : ℝ → ℝ` with `0 ≤ U ≤ 1`,
`a ≤ b`, `w > 0`, and `S v := ∫ u in a..v, U u`,
`(∫ v in a..b, U v * exp (-S v / w) / w) + exp (-S b / w) = 1`. -/
theorem integral_surv_density_add_atom_meas {U : ℝ → ℝ} {a b w : ℝ} (_hab : a ≤ b) (_hw : 0 < w)
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1) :
    let S : ℝ → ℝ := fun v => ∫ u in a..v, U u
    (∫ v in a..b, U v * Real.exp (-S v / w) / w) + Real.exp (-S b / w) = 1 := by
  intro S
  have hUint := intervalIntegrable_of_bounds (a := a) (b := b) hUm hU0 hU1
  have hSac : AbsolutelyContinuousOnInterval S a b :=
    hUint.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hFac : AbsolutelyContinuousOnInterval (fun v => -Real.exp (-S v / w)) a b :=
    (absolutelyContinuousOnInterval_exp_comp hSac).neg
  have hftc := hFac.integral_deriv_eq_sub
  have hae : ∀ᵐ v ∂volume, v ∈ Set.uIoc a b →
      deriv (fun x => -Real.exp (-S x / w)) v = U v * Real.exp (-S v / w) / w := by
    filter_upwards [hUint.ae_hasDerivAt_integral] with v hv hv_mem
    have hSv : HasDerivAt S (U v) v := hv (Set.uIoc_subset_uIcc hv_mem) a (by simp)
    have h2 : HasDerivAt (fun x => -Real.exp (-S x / w))
        (-(Real.exp (-S v / w) * (-U v / w))) v := (hSv.neg.div_const w).exp.neg
    rw [h2.deriv]; ring
  rw [intervalIntegral.integral_congr_ae hae] at hftc
  have hSa : S a = 0 := intervalIntegral.integral_same
  rw [hftc, hSa, neg_zero, zero_div, Real.exp_zero]
  ring

/-- **Measurable finite-horizon truncated exponential identity**: for measurable `0 ≤ U ≤ 1`,
`a ≤ b`, `w > 0`, and `S v := ∫ u in a..v, U u`,
`(∫ v in a..b, (S v / w) * (U v * exp (-S v / w) / w)) + (S b / w) * exp (-S b / w)
  = 1 - exp (-S b / w)`. -/
theorem integral_surv_trunc_exp_meas {U : ℝ → ℝ} {a b w : ℝ} (_hab : a ≤ b) (_hw : 0 < w)
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1) :
    let S : ℝ → ℝ := fun v => ∫ u in a..v, U u
    (∫ v in a..b, (S v / w) * (U v * Real.exp (-S v / w) / w)) +
      (S b / w) * Real.exp (-S b / w) = 1 - Real.exp (-S b / w) := by
  intro S
  have hUint := intervalIntegrable_of_bounds (a := a) (b := b) hUm hU0 hU1
  have hSac : AbsolutelyContinuousOnInterval S a b :=
    hUint.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hEac : AbsolutelyContinuousOnInterval (fun v => Real.exp (-S v / w)) a b :=
    absolutelyContinuousOnInterval_exp_comp hSac
  have hLac : AbsolutelyContinuousOnInterval (fun v => -(1 + S v / w)) a b :=
    absolutelyContinuousOnInterval_comp_contDiff (f := fun y : ℝ => -(1 + y / w))
      ((contDiff_const.add (contDiff_id.div_const w)).neg) hSac
  have hFac : AbsolutelyContinuousOnInterval
      (fun v => -(1 + S v / w) * Real.exp (-S v / w)) a b := hLac.fun_mul hEac
  have hftc := hFac.integral_deriv_eq_sub
  have hae : ∀ᵐ v ∂volume, v ∈ Set.uIoc a b →
      deriv (fun x => -(1 + S x / w) * Real.exp (-S x / w)) v =
        (S v / w) * (U v * Real.exp (-S v / w) / w) := by
    filter_upwards [hUint.ae_hasDerivAt_integral] with v hv hv_mem
    have hSv : HasDerivAt S (U v) v := hv (Set.uIoc_subset_uIcc hv_mem) a (by simp)
    have h1 : HasDerivAt (fun x => -(1 + S x / w)) (-(0 + U v / w)) v :=
      ((hasDerivAt_const v (1 : ℝ)).add (hSv.div_const w)).neg
    have h2 : HasDerivAt (fun x => Real.exp (-S x / w)) (Real.exp (-S v / w) * (-U v / w)) v :=
      (hSv.neg.div_const w).exp
    have hprod : HasDerivAt (fun x => -(1 + S x / w) * Real.exp (-S x / w))
        (-(0 + U v / w) * Real.exp (-S v / w) +
          -(1 + S v / w) * (Real.exp (-S v / w) * (-U v / w))) v := h1.mul h2
    rw [hprod.deriv]; ring
  rw [intervalIntegral.integral_congr_ae hae] at hftc
  have hSa : S a = 0 := intervalIntegral.integral_same
  rw [hftc, hSa, zero_div, add_zero, neg_zero, zero_div, Real.exp_zero]
  ring

/-- **Measurable finite-horizon age identity**: for measurable `0 ≤ U ≤ 1`, `a ≤ b`, `w > 0`, and
`S v := ∫ u in a..v, U u`,
`(∫ v in a..b, (v - a) * (U v * exp (-S v / w) / w)) + (b - a) * exp (-S b / w)
  = ∫ v in a..b, exp (-S v / w)`. -/
theorem integral_age_eq_integral_surv_meas {U : ℝ → ℝ} {a b w : ℝ} (hab : a ≤ b) (hw : 0 < w)
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1) :
    let S : ℝ → ℝ := fun v => ∫ u in a..v, U u
    (∫ v in a..b, (v - a) * (U v * Real.exp (-S v / w) / w)) + (b - a) * Real.exp (-S b / w) =
      ∫ v in a..b, Real.exp (-S v / w) := by
  intro S
  have hUint := intervalIntegrable_of_bounds (a := a) (b := b) hUm hU0 hU1
  have hSac : AbsolutelyContinuousOnInterval S a b :=
    hUint.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hEac : AbsolutelyContinuousOnInterval (fun v => Real.exp (-S v / w)) a b :=
    absolutelyContinuousOnInterval_exp_comp hSac
  have hLac : AbsolutelyContinuousOnInterval (fun v => -(v - a)) a b :=
    (contDiffOn_id.sub contDiffOn_const).neg.absolutelyContinuousOnInterval
  have hFac : AbsolutelyContinuousOnInterval
      (fun v => -(v - a) * Real.exp (-S v / w)) a b := hLac.fun_mul hEac
  have hftc := hFac.integral_deriv_eq_sub
  have hae : ∀ᵐ v ∂volume, v ∈ Set.uIoc a b →
      deriv (fun x => -(x - a) * Real.exp (-S x / w)) v =
        (v - a) * (U v * Real.exp (-S v / w) / w) - Real.exp (-S v / w) := by
    filter_upwards [hUint.ae_hasDerivAt_integral] with v hv hv_mem
    have hSv : HasDerivAt S (U v) v := hv (Set.uIoc_subset_uIcc hv_mem) a (by simp)
    have h1 : HasDerivAt (fun x => -(x - a)) (-(1 - 0)) v :=
      ((hasDerivAt_id v).sub (hasDerivAt_const v a)).neg
    have h2 : HasDerivAt (fun x => Real.exp (-S x / w)) (Real.exp (-S v / w) * (-U v / w)) v :=
      (hSv.neg.div_const w).exp
    have hprod : HasDerivAt (fun x => -(x - a) * Real.exp (-S x / w))
        (-(1 - 0) * Real.exp (-S v / w) +
          -(v - a) * (Real.exp (-S v / w) * (-U v / w))) v := h1.mul h2
    rw [hprod.deriv]; ring
  have hScont : ContinuousOn S (Set.uIcc a b) := hSac.continuousOn
  have hWint : IntervalIntegrable (fun v => Real.exp (-S v / w)) volume a b :=
    (Real.continuous_exp.comp_continuousOn (hScont.neg.div_const w)).intervalIntegrable
  have hDint : IntervalIntegrable
      (fun v => (v - a) * (U v * Real.exp (-S v / w) / w)) volume a b := by
    have hbd : ∀ v ∈ Set.uIoc a b,
        ‖(v - a) * (U v * Real.exp (-S v / w) / w)‖ ≤ |b - a| * (1 / w) := fun v hv => by
      have hvcc : v ∈ Set.Icc a b := by
        rw [Set.uIoc_of_le hab] at hv; exact ⟨hv.1.le, hv.2⟩
      have hS0 : 0 ≤ S v := intervalIntegral.integral_nonneg hvcc.1 (fun u _ => hU0 u)
      have hexp1 : Real.exp (-S v / w) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hS0) hw.le)
      have hDnn : 0 ≤ U v * Real.exp (-S v / w) / w :=
        div_nonneg (mul_nonneg (hU0 v) (Real.exp_pos _).le) hw.le
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hvcc.1),
        Real.norm_of_nonneg hDnn]
      have hsub : v - a ≤ |b - a| := (sub_le_sub_right hvcc.2 a).trans (le_abs_self _)
      have hfrac : U v * Real.exp (-S v / w) / w ≤ 1 / w :=
        div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hexp1 (hU0 v)).trans
          (by simpa using hU1 v)) hw.le
      exact mul_le_mul hsub hfrac hDnn (abs_nonneg _)
    have hmeas : AEStronglyMeasurable
        (fun v => (v - a) * (U v * Real.exp (-S v / w) / w))
        (volume.restrict (Set.uIoc a b)) := by
      have h1 : AEStronglyMeasurable (fun v : ℝ => v - a) (volume.restrict (Set.uIoc a b)) :=
        (continuous_id.sub continuous_const).aestronglyMeasurable
      have h2 : AEStronglyMeasurable U (volume.restrict (Set.uIoc a b)) :=
        hUm.aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun v => Real.exp (-S v / w))
          (volume.restrict (Set.uIoc a b)) :=
        ((Real.continuous_exp.comp_continuousOn (hScont.neg.div_const w)).aestronglyMeasurable
          measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc
      have hdiv : (fun v => (v - a) * (U v * Real.exp (-S v / w) / w)) =
          fun v => (v - a) * ((U v * Real.exp (-S v / w)) * w⁻¹) := by
        funext v; simp [div_eq_mul_inv]
      rw [hdiv]
      exact h1.mul ((h2.mul h3).mul aestronglyMeasurable_const)
    exact IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := |b - a| * (1 / w)))
      hmeas (ae_restrict_of_forall_mem measurableSet_uIoc hbd)
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub hDint hWint] at hftc
  simp only [sub_self, neg_zero, zero_mul, sub_zero] at hftc
  linarith

private theorem measurable_setIntegral_Ioo_of_bounds {U : ℝ → ℝ} (a : ℝ)
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1) :
    Measurable fun v => ∫ u in Set.Ioo a v, U u := by
  refine Monotone.measurable fun v₁ v₂ hv => ?_
  by_cases h1 : a ≤ v₁
  · have hsub : Set.Ioo a v₁ ⊆ Set.Ioo a v₂ := Set.Ioo_subset_Ioo_right hv
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall hU0)
      (Filter.Eventually.of_forall hsub)
    exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
      hUm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun u _ => by
        rw [Real.norm_of_nonneg (hU0 u)]; exact hU1 u)
  · rw [Set.Ioo_eq_empty_of_le (le_of_not_ge h1), Measure.restrict_empty, integral_zero_measure]
    exact setIntegral_nonneg measurableSet_Ioo fun u _ => hU0 u

private theorem tendsto_setIntegral_Ioc_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Set.Ioi a)) :
    Filter.Tendsto (fun N : ℕ => ∫ v in Set.Ioc a (a + N), f v)
      Filter.atTop (nhds (∫ v in Set.Ioi a, f v)) := by
  have ht : Filter.Tendsto (fun n : ℕ => a + n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
  have h := intervalIntegral_tendsto_integral_Ioi a hf ht
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  exact intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg n))

/-- Part 1 of infinite-horizon survival: `∫ v in Ioi a, D v ≤ 1` and `IntegrableOn D (Ioi a)`. -/
theorem integrableOn_and_integral_Ioi_surv_le_one {U : ℝ → ℝ} {a w : ℝ} (hw : 0 < w)
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1) :
    let S : ℝ → ℝ := fun v => ∫ u in Set.Ioo a v, U u
    IntegrableOn (fun v => U v * Real.exp (-S v / w) / w) (Set.Ioi a) ∧
    (∫ v in Set.Ioi a, U v * Real.exp (-S v / w) / w) ≤ 1 := by
  intro S
  let D : ℝ → ℝ := fun v => U v * Real.exp (-S v / w) / w
  have hSeq : ∀ v ≥ a, S v = ∫ u in a..v, U u := fun v hv => by
    dsimp only [S]
    rw [intervalIntegral.integral_of_le hv, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hS_nn : ∀ v, 0 ≤ S v := fun v => setIntegral_nonneg measurableSet_Ioo fun u _ => hU0 u
  have hS_meas : Measurable S := measurable_setIntegral_Ioo_of_bounds a hUm hU0 hU1
  have hD_nn : ∀ v, 0 ≤ D v := fun v => div_nonneg (mul_nonneg (hU0 v) (Real.exp_pos _).le) hw.le
  have hD_meas : Measurable D :=
    (hUm.mul (Real.measurable_exp.comp (hS_meas.neg.div_const w))).div_const w
  have hD_part : ∀ N : ℕ, ∫ v in Set.Ioc a (a + N), D v = 1 - Real.exp (-S (a + N) / w) := by
    intro N
    have hab : a ≤ a + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [← intervalIntegral.integral_of_le hab]
    have hcongr : ∫ v in a..(a + N), D v =
        ∫ v in a..(a + N), U v * Real.exp (-(∫ u in a..v, U u) / w) / w :=
      intervalIntegral.integral_congr fun v hv => by
        rw [Set.uIcc_of_le hab] at hv; dsimp only [D]; rw [hSeq v hv.1]
    rw [hcongr]
    have h1 := integral_surv_density_add_atom_meas hab hw hUm hU0 hU1
    dsimp only at h1; rw [hSeq (a + N) hab]; linarith
  have hD_lint : ∫⁻ v in Set.Ioi a, ENNReal.ofReal (D v) ≤ 1 := by
    have hunion : Set.Ioi a = ⋃ N : ℕ, Set.Ioc a (a + N) := by
      ext v; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun hv => let ⟨N, hN⟩ := exists_nat_gt (v - a); ⟨N, hv, by linarith⟩,
        fun ⟨_, h1, _⟩ => h1⟩
    have hmono : Monotone fun N : ℕ => Set.Ioc a (a + N) := fun m n hmn =>
      Set.Ioc_subset_Ioc_right (by linarith [Nat.cast_le (α := ℝ).2 hmn])
    rw [hunion, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
    have hlim : (fun v => Set.indicator (⋃ N : ℕ, Set.Ioc a (a + N))
        (fun v => ENNReal.ofReal (D v)) v) =
        fun v => ⨆ N : ℕ, Set.indicator (Set.Ioc a (a + N)) (fun v => ENNReal.ofReal (D v)) v := by
      funext v
      by_cases hv : v ∈ ⋃ N : ℕ, Set.Ioc a (a + N)
      · rw [Set.indicator_of_mem hv]
        obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.1 hv
        refine le_antisymm (le_iSup_of_le N₀ (by rw [Set.indicator_of_mem hN₀]))
          (iSup_le fun N => ?_)
        by_cases hN : v ∈ Set.Ioc a (a + N)
        · rw [Set.indicator_of_mem hN]
        · rw [Set.indicator_of_notMem hN]; exact bot_le
      · rw [Set.indicator_of_notMem hv]
        symm; exact ENNReal.iSup_eq_zero.2 fun N =>
          Set.indicator_of_notMem (fun h => hv (Set.mem_iUnion.2 ⟨N, h⟩)) _
    rw [hlim, lintegral_iSup (fun N => hD_meas.ennreal_ofReal.indicator measurableSet_Ioc)
      (fun m n hmn v => by
        by_cases hm : v ∈ Set.Ioc a (a + m)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmono hmn hm)]
        · rw [Set.indicator_of_notMem hm]; exact bot_le)]
    refine iSup_le fun N => ?_
    rw [lintegral_indicator measurableSet_Ioc]
    have hDintN : IntegrableOn D (Set.Ioc a (a + N)) := by
      refine IntegrableOn.mono_set (t := Set.Icc a (a + N)) ?_ Set.Ioc_subset_Icc_self
      exact (integrableOn_const (C := 1 / w) (hs := measure_Icc_lt_top.ne)).mono'
        hD_meas.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_Icc fun v _ => by
          rw [Real.norm_of_nonneg (hD_nn v)]
          have hexp1 : Real.exp (-S v / w) ≤ 1 :=
            Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hS_nn v)) hw.le)
          exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hexp1 (hU0 v)).trans
            (by simpa using hU1 v)) hw.le)
    rw [← ofReal_integral_eq_lintegral_ofReal hDintN (Filter.Eventually.of_forall hD_nn), hD_part N]
    exact ENNReal.ofReal_le_one.2 (by linarith [Real.exp_pos (-S (a + N) / w)])
  have hD_int : IntegrableOn D (Set.Ioi a) := by
    refine ⟨hD_meas.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ v in Set.Ioi a, ‖D v‖ₑ = ∫⁻ v in Set.Ioi a, ENNReal.ofReal (D v) :=
      lintegral_congr fun v => Real.eNorm_eq_ofReal (hD_nn v)
    rw [HasFiniteIntegral, h1]
    exact lt_of_le_of_lt hD_lint ENNReal.one_lt_top
  refine ⟨hD_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
    ofReal_integral_eq_lintegral_ofReal hD_int (Filter.Eventually.of_forall hD_nn)]
  exact hD_lint

private theorem integrableOn_exp_tail_and_moment (a : ℝ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun v => Real.exp (-(v - a) / w)) (Set.Ioi a) ∧
    IntegrableOn (fun v => (v - a) * Real.exp (-(v - a) / w)) (Set.Ioi a) := by
  have hInt_exp : IntegrableOn (fun v => Real.exp (-(v - a) / w)) (Set.Ioi a) := by
    have h1 : IntegrableOn (fun v : ℝ => Real.exp ((-w⁻¹) * v)) (Set.Ioi a) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hw)) a
    have heq : (fun v : ℝ => Real.exp (-(v - a) / w)) =
        fun v => Real.exp (a / w) * Real.exp ((-w⁻¹) * v) := by
      funext v; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact h1.const_mul _
  have hInt_lin_exp : IntegrableOn (fun v => (v - a) * Real.exp (-(v - a) / w)) (Set.Ioi a) := by
    have hpos : 0 < 1 / (2 * w) := by positivity
    have h1 : IntegrableOn (fun v : ℝ => Real.exp ((-(1 / (2 * w))) * v)) (Set.Ioi a) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.2 hpos) a
    refine (h1.const_mul ((2 * w) * Real.exp (a / (2 * w)))).mono'
      ((continuous_id.sub continuous_const).mul
        (Real.continuous_exp.comp
          ((continuous_id.sub continuous_const).neg.div_const w))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    have hv0 : 0 ≤ v - a := sub_nonneg.2 (Set.mem_Ioi.1 hv).le
    rw [Real.norm_of_nonneg (mul_nonneg hv0 (Real.exp_pos _).le)]
    have hle : (v - a) / (2 * w) ≤ Real.exp ((v - a) / (2 * w)) := by
      linarith [Real.add_one_le_exp ((v - a) / (2 * w))]
    have hmul : v - a ≤ (2 * w) * Real.exp ((v - a) / (2 * w)) := by
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * w by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc (v - a) * Real.exp (-(v - a) / w)
        ≤ ((2 * w) * Real.exp ((v - a) / (2 * w))) * Real.exp (-(v - a) / w) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (2 * w) * (Real.exp ((v - a) / (2 * w)) * Real.exp (-(v - a) / w)) := by ring
      _ = (2 * w) * Real.exp (a / (2 * w)) * Real.exp (-(1 / (2 * w)) * v) := by
          rw [← Real.exp_add, mul_assoc (2 * w), ← Real.exp_add]; congr 2; ring
  exact ⟨hInt_exp, hInt_lin_exp⟩

/-- **Measurable infinite-horizon (`Set.Ioi a`) survival identities**: when `U v = 1` for all
`v ≥ L₁` (`a ≤ L₁`), normalization, expected hazard, and expected duration hold exactly on
`Set.Ioi a`. -/
theorem integral_Ioi_surv_identities {U : ℝ → ℝ} {a w L₁ : ℝ} (hw : 0 < w) (haL₁ : a ≤ L₁)
    (hUm : Measurable U) (hU0 : ∀ u, 0 ≤ U u) (hU1 : ∀ u, U u ≤ 1)
    (hU_one : ∀ v ≥ L₁, U v = 1) :
    let S : ℝ → ℝ := fun v => ∫ u in Set.Ioo a v, U u
    (∫ v in Set.Ioi a, U v * Real.exp (-S v / w) / w) = 1 ∧
    (∫ v in Set.Ioi a, (S v / w) * (U v * Real.exp (-S v / w) / w)) = 1 ∧
    (∫ v in Set.Ioi a, (v - a) * (U v * Real.exp (-S v / w) / w)) =
      ∫ v in Set.Ioi a, Real.exp (-S v / w) := by
  intro S
  let D : ℝ → ℝ := fun v => U v * Real.exp (-S v / w) / w
  have hSeq : ∀ v ≥ a, S v = ∫ u in a..v, U u := fun v hv => by
    dsimp only [S]
    rw [intervalIntegral.integral_of_le hv, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hS_nn : ∀ v, 0 ≤ S v := fun v => setIntegral_nonneg measurableSet_Ioo fun u _ => hU0 u
  have hS_meas : Measurable S := measurable_setIntegral_Ioo_of_bounds a hUm hU0 hU1
  have hD_nn : ∀ v, 0 ≤ D v := fun v => div_nonneg (mul_nonneg (hU0 v) (Real.exp_pos _).le) hw.le
  have hD_meas : Measurable D :=
    (hUm.mul (Real.measurable_exp.comp (hS_meas.neg.div_const w))).div_const w
  have hD_int : IntegrableOn D (Set.Ioi a) :=
    (integrableOn_and_integral_Ioi_surv_le_one hw hUm hU0 hU1).1
  have hS_ge : ∀ v ≥ L₁, v - L₁ ≤ S v := fun v hv => by
    have hsub : Set.Ioo L₁ v ⊆ Set.Ioo a v := Set.Ioo_subset_Ioo_left haL₁
    have h1 : ∫ _ in Set.Ioo L₁ v, (1 : ℝ) ≤ ∫ u in Set.Ioo a v, U u := by
      calc ∫ _ in Set.Ioo L₁ v, (1 : ℝ)
          = ∫ u in Set.Ioo L₁ v, U u :=
            setIntegral_congr_fun measurableSet_Ioo fun u hu => (hU_one u hu.1.le).symm
        _ ≤ ∫ u in Set.Ioo a v, U u := by
            refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall hU0)
              (Filter.Eventually.of_forall hsub)
            exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
              hUm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun u _ => by
                rw [Real.norm_of_nonneg (hU0 u)]; exact hU1 u)
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hv] at h1
    exact h1
  have hS_le : ∀ v ≥ a, S v ≤ v - a := fun v hv => by
    calc S v = ∫ u in Set.Ioo a v, U u := rfl
      _ ≤ ∫ _ in Set.Ioo a v, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun u _ => hU1 u
          exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
            hUm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun u _ => by
              rw [Real.norm_of_nonneg (hU0 u)]; exact hU1 u)
      _ = v - a := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hv]
  have hexp_tail : ∀ v ≥ a, Real.exp (-S v / w) ≤
      Real.exp ((L₁ - a) / w) * Real.exp (-(v - a) / w) := fun v hv => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    by_cases hvL : L₁ ≤ v
    · have := hS_ge v hvL
      rw [show (L₁ - a) / w + -(v - a) / w = -(v - L₁) / w by ring]
      exact div_le_div_of_nonneg_right (by linarith) hw.le
    · push Not at hvL
      rw [show (L₁ - a) / w + -(v - a) / w = (L₁ - v) / w by ring]
      exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hS_nn v)) hw.le).trans
        (div_nonneg (by linarith) hw.le)
  have hlim_tail : Filter.Tendsto (fun N : ℕ => Real.exp (-S (a + N) / w))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => (Real.exp_pos _).le)
      (fun N => hexp_tail (a + N) (by linarith [Nat.cast_nonneg (α := ℝ) N])) ?_
    have h1 : Filter.Tendsto (fun N : ℕ => Real.exp (-(N : ℝ) / w)) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun N : ℕ => -(N : ℝ) / w) Filter.atTop Filter.atBot := by
        have hcomp := Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.atTop_mul_const (inv_pos.2 hw) tendsto_natCast_atTop_atTop)
        simpa [Function.comp_def, div_eq_mul_inv, neg_mul] using hcomp
      exact Real.tendsto_exp_atBot.comp hneg
    simpa [add_sub_cancel_left] using h1.const_mul (Real.exp ((L₁ - a) / w))
  have hlim_mul_tail : Filter.Tendsto (fun N : ℕ => ((N : ℝ) / w) * Real.exp (-S (a + N) / w))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero
      (g := fun N : ℕ => Real.exp ((L₁ - a) / w) * (((N : ℝ) / w) * Real.exp (-(N : ℝ) / w)))
      (fun N => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hw.le) (Real.exp_pos _).le)
      (fun N => ?_) ?_
    · have h1 := hexp_tail (a + N) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have := mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg N) hw.le)
      simpa [add_sub_cancel_left, mul_assoc, mul_left_comm] using this
    · have h0 : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x)) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) / w) Filter.atTop Filter.atTop := by
        simpa [div_eq_mul_inv] using
          Filter.Tendsto.atTop_mul_const (inv_pos.2 hw) tendsto_natCast_atTop_atTop
      have h2 := (h0.comp h1).const_mul (Real.exp ((L₁ - a) / w))
      simpa [Function.comp_def, neg_div] using h2
  -- 1. Normalization `= 1`
  have hnorm : ∫ v in Set.Ioi a, D v = 1 := by
    have h1 := tendsto_setIntegral_Ioc_Ioi hD_int
    have hD_part : ∀ N : ℕ, ∫ v in Set.Ioc a (a + N), D v = 1 - Real.exp (-S (a + N) / w) := by
      intro N
      have hab : a ≤ a + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [← intervalIntegral.integral_of_le hab]
      have hcongr : ∫ v in a..(a + N), D v =
          ∫ v in a..(a + N), U v * Real.exp (-(∫ u in a..v, U u) / w) / w :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hab] at hv; dsimp only [D]; rw [hSeq v hv.1]
      rw [hcongr]
      have hEq := integral_surv_density_add_atom_meas hab hw hUm hU0 hU1
      dsimp only at hEq; rw [hSeq (a + N) hab]; linarith
    simp_rw [hD_part] at h1
    exact tendsto_nhds_unique h1 (by simpa using tendsto_const_nhds.sub hlim_tail)
  -- Domination on `Ioi a` for `W`, `S * D`, and `(v - a) * D`
  obtain ⟨hInt_exp, hInt_lin_exp⟩ := integrableOn_exp_tail_and_moment a hw
  have hW_int : IntegrableOn (fun v => Real.exp (-S v / w)) (Set.Ioi a) :=
    (hInt_exp.const_mul (Real.exp ((L₁ - a) / w))).mono'
      (Real.measurable_exp.comp (hS_meas.neg.div_const w)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hexp_tail v (Set.mem_Ioi.1 hv).le)
  have hD_dom : ∀ v ≥ a, D v ≤ Real.exp ((L₁ - a) / w) * Real.exp (-(v - a) / w) / w := fun v hv =>
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (hexp_tail v hv) (hU0 v)).trans
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right (hU1 v) (by positivity))) hw.le
  have hSD_int : IntegrableOn (fun v => (S v / w) * D v) (Set.Ioi a) :=
    (hInt_lin_exp.const_mul (Real.exp ((L₁ - a) / w) / w ^ 2)).mono'
      ((hS_meas.div_const w).mul hD_meas).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
        have hv0 : a ≤ v := (Set.mem_Ioi.1 hv).le
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hS_nn v) hw.le) (hD_nn v))]
        calc (S v / w) * D v
            ≤ ((v - a) / w) * (Real.exp ((L₁ - a) / w) * Real.exp (-(v - a) / w) / w) :=
              mul_le_mul (div_le_div_of_nonneg_right (hS_le v hv0) hw.le) (hD_dom v hv0) (hD_nn v)
                (div_nonneg (sub_nonneg.2 hv0) hw.le)
          _ = Real.exp ((L₁ - a) / w) / w ^ 2 * ((v - a) * Real.exp (-(v - a) / w)) := by ring)
  have hVD_int : IntegrableOn (fun v => (v - a) * D v) (Set.Ioi a) :=
    (hInt_lin_exp.const_mul (Real.exp ((L₁ - a) / w) / w)).mono'
      ((measurable_id.sub measurable_const).mul hD_meas).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
        have hv0 : a ≤ v := (Set.mem_Ioi.1 hv).le
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 hv0) (hD_nn v))]
        calc (v - a) * D v
            ≤ (v - a) * (Real.exp ((L₁ - a) / w) * Real.exp (-(v - a) / w) / w) :=
              mul_le_mul_of_nonneg_left (hD_dom v hv0) (sub_nonneg.2 hv0)
          _ = Real.exp ((L₁ - a) / w) / w * ((v - a) * Real.exp (-(v - a) / w)) := by ring)
  -- 2. Expected hazard `= 1`
  have htrunc : ∫ v in Set.Ioi a, (S v / w) * D v = 1 := by
    have h1 := tendsto_setIntegral_Ioc_Ioi hSD_int
    have hpart : ∀ N : ℕ, ∫ v in Set.Ioc a (a + N), (S v / w) * D v =
        1 - Real.exp (-S (a + N) / w) - (S (a + N) / w) * Real.exp (-S (a + N) / w) := by
      intro N
      have hab : a ≤ a + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [← intervalIntegral.integral_of_le hab]
      have hcongr : ∫ v in a..(a + N), (S v / w) * D v =
          ∫ v in a..(a + N), ((∫ u in a..v, U u) / w) *
            (U v * Real.exp (-(∫ u in a..v, U u) / w) / w) :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hab] at hv; dsimp only [D]; rw [hSeq v hv.1]
      rw [hcongr]
      have hEq := integral_surv_trunc_exp_meas hab hw hUm hU0 hU1
      dsimp only at hEq; rw [hSeq (a + N) hab]; linarith
    have hlim_S : Filter.Tendsto (fun N : ℕ => (S (a + N) / w) * Real.exp (-S (a + N) / w))
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun N => mul_nonneg (div_nonneg (hS_nn _) hw.le) (Real.exp_pos _).le)
        (fun N => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by simpa using hS_le (a + N) (by linarith [Nat.cast_nonneg (α := ℝ) N])) hw.le)
          (Real.exp_pos _).le) hlim_mul_tail
    simp_rw [hpart] at h1
    exact tendsto_nhds_unique h1 (by simpa using (tendsto_const_nhds.sub hlim_tail).sub hlim_S)
  -- 3. Expected age `= ∫ exp (-S v / w)`
  have hage : ∫ v in Set.Ioi a, (v - a) * D v = ∫ v in Set.Ioi a, Real.exp (-S v / w) := by
    have h1 := tendsto_setIntegral_Ioc_Ioi hVD_int
    have h2 := tendsto_setIntegral_Ioc_Ioi hW_int
    have hpart : ∀ N : ℕ, ∫ v in Set.Ioc a (a + N), (v - a) * D v =
        (∫ v in Set.Ioc a (a + N), Real.exp (-S v / w)) -
          (N : ℝ) * Real.exp (-S (a + N) / w) := by
      intro N
      have hab : a ≤ a + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
      have hcongr1 : ∫ v in a..(a + N), (v - a) * D v =
          ∫ v in a..(a + N), (v - a) * (U v * Real.exp (-(∫ u in a..v, U u) / w) / w) :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hab] at hv; dsimp only [D]; rw [hSeq v hv.1]
      have hcongr2 : ∫ v in a..(a + N), Real.exp (-S v / w) =
          ∫ v in a..(a + N), Real.exp (-(∫ u in a..v, U u) / w) :=
        intervalIntegral.integral_congr fun v hv => by
          rw [Set.uIcc_of_le hab] at hv; rw [hSeq v hv.1]
      rw [hcongr1, hcongr2]
      have hEq := integral_age_eq_integral_surv_meas hab hw hUm hU0 hU1
      dsimp only at hEq; rw [hSeq (a + N) hab]; linarith
    have hlim_N : Filter.Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-S (a + N) / w))
        Filter.atTop (nhds 0) := by
      have hmul := hlim_mul_tail.const_mul w
      have hEq : (fun N : ℕ => w * ((N : ℝ) / w * Real.exp (-S (a + N) / w))) =
          fun N : ℕ => (N : ℝ) * Real.exp (-S (a + N) / w) := by
        funext N; field_simp [hw.ne']
      rw [hEq, mul_zero] at hmul; exact hmul
    simp_rw [hpart] at h1
    exact tendsto_nhds_unique h1 (by simpa using h2.sub hlim_N)
  exact ⟨hnorm, htrunc, hage⟩

end MeasureTheory
