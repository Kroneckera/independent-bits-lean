/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Screen

/-!
# Stability of uniform averaging under a shift

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- A measurable function with values in `[0, 1]` is integrable on a set of finite measure. -/
private theorem integrableOn_of_unit {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {s : Set ℝ} (hs : volume s < ∞) :
    IntegrableOn f s volume :=
  MeasureTheory.IntegrableOn.of_bound hs hf.aestronglyMeasurable 1
    (MeasureTheory.ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ x).1]
      exact (hf₀ x).2)

/-- A loss of a prefix of length `d` costs at most `d` for a unit-bounded integrand. -/
private theorem integral_short_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (∫ x in Set.Ioo a b, f x) ≤ b - a := by
  have h : ‖∫ x in Set.Ioo a b, f x‖ ≤ 1 * volume.real (Set.Ioo a b) :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
      exact (hf x).2)
  rw [one_mul, Real.volume_real_Ioo_of_le hab] at h
  exact (Real.le_norm_self _).trans h

/-- Comparing the unshifted part of the window with the translated test. -/
private theorem integral_shift_window {a b d : ℝ} (hd : 0 ≤ d) (h : a + d ≤ b)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg₀ : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ x ∈ Set.Ioo (a + d) b, g x ≤ f (x - d)) :
    (∫ x in Set.Ioo (a + d) b, g x) ≤ ∫ x in Set.Ioo a b, f x := by
  have hI : IntegrableOn f (Set.Ioo a b) volume :=
    integrableOn_of_unit hf hf₀ measure_Ioo_lt_top
  have hgI : IntegrableOn g (Set.Ioo (a + d) b) volume :=
    integrableOn_of_unit hg hg₀ measure_Ioo_lt_top
  have hfd : Measurable (fun x => f (x - d)) := hf.comp (measurable_sub_const d)
  have hfdI : IntegrableOn (fun x => f (x - d)) (Set.Ioo (a + d) b) volume :=
    integrableOn_of_unit hfd (fun x => hf₀ _) measure_Ioo_lt_top
  have e1 : ∫ x in Set.Ioo (a + d) b, f (x - d) = ∫ x in (a + d)..b, f (x - d) := by
    rw [intervalIntegral.integral_of_le (show a + d ≤ b by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have e2 : ∫ x in (a + d)..b, f (x - d) = ∫ x in a..(b - d), f x := by
    rw [intervalIntegral.integral_comp_sub_right, add_sub_cancel_right]
  have e3 : ∫ x in a..(b - d), f x = ∫ x in Set.Ioo a (b - d), f x := by
    rw [intervalIntegral.integral_of_le (show a ≤ b - d by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hsub : ∫ x in Set.Ioo a (b - d), f x ≤ ∫ x in Set.Ioo a b, f x :=
    MeasureTheory.setIntegral_mono_set hI (MeasureTheory.ae_of_all _ fun x => (hf₀ x).1)
      (MeasureTheory.ae_of_all _ (Set.Ioo_subset_Ioo le_rfl (by linarith)))
  calc (∫ x in Set.Ioo (a + d) b, g x) ≤ ∫ x in Set.Ioo (a + d) b, f (x - d) :=
        MeasureTheory.setIntegral_mono_on hgI hfdI measurableSet_Ioo hle
    _ = ∫ x in Set.Ioo a (b - d), f x := e1.trans (e2.trans e3)
    _ ≤ ∫ x in Set.Ioo a b, f x := hsub

/-- A shifted comparison on the interior of a bounded window controls its total increase. -/
theorem integral_window_le_add {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg₀ : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (hle : ∀ x ∈ Set.Ioo (a + d) b, g x ≤ f (x - d)) :
    (∫ x in Set.Ioo a b, g x) ≤ (∫ x in Set.Ioo a b, f x) + d := by
  rcases le_or_gt (a + d) b with h | h
  · have hc : Set.Ioc a b = Set.Ioc a (a + d) ∪ Set.Ioc (a + d) b :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) h).symm
    have hdisj : Disjoint (Set.Ioc a (a + d)) (Set.Ioc (a + d) b) :=
      Set.disjoint_left.2 fun x hx1 hx2 => absurd hx2.1 (not_lt.2 hx1.2)
    have hgI1 : IntegrableOn g (Set.Ioc a (a + d)) volume :=
      integrableOn_of_unit hg hg₀ measure_Ioc_lt_top
    have hgI2 : IntegrableOn g (Set.Ioc (a + d) b) volume :=
      integrableOn_of_unit hg hg₀ measure_Ioc_lt_top
    have e0 : ∫ x in Set.Ioo a b, g x = ∫ x in Set.Ioc a b, g x :=
      (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    have e1 : ∫ x in Set.Ioo a (a + d), g x = ∫ x in Set.Ioc a (a + d), g x :=
      (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    have e2 : ∫ x in Set.Ioo (a + d) b, g x = ∫ x in Set.Ioc (a + d) b, g x :=
      (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    have hsplitInt : ∫ x in Set.Ioo a b, g x
        = (∫ x in Set.Ioo a (a + d), g x) + ∫ x in Set.Ioo (a + d) b, g x := by
      rw [e0, hc, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hgI1 hgI2, e1, e2]
    have hshort : ∫ x in Set.Ioo a (a + d), g x ≤ d := by
      have := integral_short_le (f := g) (show a ≤ a + d by linarith) hg₀
      linarith
    have hlong := integral_shift_window hd h hf hg hf₀ hg₀ hle
    rw [hsplitInt]
    linarith
  · have h1 : ∫ x in Set.Ioo a b, g x ≤ b - a := integral_short_le hab hg₀
    have h2 : 0 ≤ ∫ x in Set.Ioo a b, f x :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo (fun x _ => (hf₀ x).1)
    linarith

end Percolation.Influence.Clock
