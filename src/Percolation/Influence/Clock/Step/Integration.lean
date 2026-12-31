/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Percolation.Influence.Clock.Step.Placement

/-!
# Integrating a single marked placement

An integrable signed functional has integral `ProbabilityTheory.markedPoissonExp` with one
unused mark. The nonnegative formula also tests integrability directly on words. All
measurability tests can be made on the mark fibers. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} [Fintype E] {r : E → ℝ}

/-- Finiteness of a placement integral can be tested on the word representation. -/
theorem hasFiniteIntegral_placementLaw_iff {Y : Type*} [ENorm Y] {f : Placement E → Y} :
    HasFiniteIntegral f (placementLaw r) ↔
      poissonLIntegral r (fun w => ‖f (Placement.ofWord w)‖ₑ) < ∞ := by
  rw [hasFiniteIntegral_iff_eNorm, lintegral_placementLaw]

/-- A nonnegative measurable word functional is integrable exactly when its nonnegative
Poisson integral is finite. -/
theorem integrable_placementLaw_word_iff {F : List (E × ℝ) → ℝ}
    (hF0 : ∀ᵐ p ∂placementLaw r, 0 ≤ F p.word)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))) :
    Integrable (fun p => F p.word) (placementLaw r) ↔
      poissonLIntegral r (fun w => ENNReal.ofReal (F w)) < ∞ := by
  have hm : Measurable fun p : Placement E => F p.word := Placement.measurable_iff.mpr hFm
  rw [← lintegral_placementLaw_word, ← hasFiniteIntegral_iff_ofReal hF0]
  exact ⟨Integrable.hasFiniteIntegral, fun h => ⟨hm.aestronglyMeasurable, h⟩⟩

/-- Real integration of a nonnegative word functional, with the same convention at infinity
on both sides. -/
theorem integral_placementLaw_word {F : List (E × ℝ) → ℝ}
    (hF0 : ∀ᵐ p ∂placementLaw r, 0 ≤ F p.word)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k))) :
    ∫ p, F p.word ∂placementLaw r =
      (poissonLIntegral r (fun w => ENNReal.ofReal (F w))).toReal := by
  have hm : Measurable fun p : Placement E => F p.word := Placement.measurable_iff.mpr hFm
  rw [integral_eq_lintegral_of_nonneg_ae hF0 hm.aestronglyMeasurable, ← lintegral_placementLaw_word]

/-- Integrability gives actual convergence of the signed Poisson series, not just equality
of its totalized sum with the integral. The unused first mark integrates to one. -/
theorem hasSum_poissonTerm_placementLaw (hr : ∀ e, 0 ≤ r e) {f : Placement E → ℝ}
    (hf : Integrable f (placementLaw r)) :
    HasSum (poissonTerm r fun m π _ u => f ⟨m, π, u⟩) (∫ p, f p ∂placementLaw r) := by
  unfold placementLaw at hf ⊢
  refine (hasSum_integral_measure hf).congr_fun fun m => ?_
  have hc : 0 < Real.exp (-∑ e, r e) / (m.factorial : ℝ) := by positivity
  have hm := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
    ((integrable_sum_measure_iff.mp hf).1 m)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    integral_sum_measure hm, tsum_fintype, poissonTerm]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have hπ : 0 ≤ ∏ k, r (π k) := Finset.prod_nonneg fun k _ => hr _
  rw [integral_const, probReal_univ, one_smul, integral_smul_measure, ENNReal.toReal_ofReal hπ,
    smul_eq_mul, (Placement.measurableEmbedding_mk m π).integral_map]

/-- The signed integral equals the marked Poisson expectation with the first mark ignored. -/
theorem integral_placementLaw (hr : ∀ e, 0 ≤ r e) {f : Placement E → ℝ}
    (hf : Integrable f (placementLaw r)) :
    ∫ p, f p ∂placementLaw r = markedPoissonExp r (fun m π _ u => f ⟨m, π, u⟩) :=
  (hasSum_poissonTerm_placementLaw hr hf).tsum_eq.symm

/-- A measurable placement functional bounded almost surely in absolute value is integrable. -/
theorem integrable_placementLaw_of_bounded (hr : ∀ e, 0 ≤ r e) {f : Placement E → ℝ}
    {C : ℝ} (hm : Measurable f) (hb : ∀ᵐ p ∂placementLaw r, |f p| ≤ C) :
    Integrable f (placementLaw r) := by
  have := isProbabilityMeasure_placementLaw hr
  exact Integrable.of_mem_Icc (-C) C hm.aemeasurable (hb.mono fun _ h => abs_le.mp h)

/-- Write a bounded nonnegative expectation as an integral. Only measurability in the marks
is required; the label type carries no measurable structure. -/
theorem markedPoissonExp_eq_integral_placementLaw (hr : ∀ e, 0 ≤ r e)
    {f : Placement E → ℝ} {C : ℝ} (hf0 : ∀ p, 0 ≤ f p) (hfC : ∀ p, f p ≤ C)
    (hfm : Measurable f) :
    markedPoissonExp r (fun m π _ u => f ⟨m, π, u⟩) = ∫ p, f p ∂placementLaw r := by
  refine (integral_placementLaw hr (integrable_placementLaw_of_bounded hr (C := C) hfm ?_)).symm
  exact ae_of_all _ fun p => (abs_of_nonneg (hf0 p)).trans_le (hfC p)

/-- The real probability of a placement event, evaluated as a marked Poisson expectation. -/
theorem placementLaw_real (hr : ∀ e, 0 ≤ r e) {s : Set (Placement E)} (hs : MeasurableSet s) :
    (placementLaw r).real s = markedPoissonExp r (fun m π _ u => s.indicator 1 ⟨m, π, u⟩) := by
  have := isProbabilityMeasure_placementLaw hr
  rw [← integral_indicator_one hs]
  exact integral_placementLaw hr ((integrable_const (1 : ℝ)).indicator hs)

/-- A parameter integral is measurable if the integrand is jointly measurable in the parameter
and the marks for each fixed label sequence. -/
theorem measurable_integral_placementLaw {X : Type*} [MeasurableSpace X] (hr : ∀ e, 0 ≤ r e)
    {f : X → Placement E → ℝ} (hf : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun z : X × (Fin m → ℝ) => f z.1 ⟨m, π, z.2⟩) :
    Measurable fun x => ∫ p, f x p ∂placementLaw r := by
  have := isProbabilityMeasure_placementLaw hr
  have hm : Measurable (Function.uncurry f) := Placement.measurable_prod_iff.mpr hf
  exact hm.stronglyMeasurable.integral_prod_right.measurable

end Percolation.Influence.Clock
