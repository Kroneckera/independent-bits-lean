/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Screen

/-!
# Integrating a perturbation of the clock speed

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*} {U : Speed E} {t : Timing} {w w' : List (E × ℝ)} {b l C u : ℝ}

/-- A bounded measurable function is integrable on an open interval. -/
private theorem integrableOn_Ioo_of_mem_Icc {f : ℝ → ℝ} {b l a c : ℝ} (hf : Measurable f)
    (h : ∀ r ∈ Set.Ioo b l, f r ∈ Set.Icc a c) : IntegrableOn f (Set.Ioo b l) :=
  Integrable.of_mem_Icc a c hf.aemeasurable (ae_restrict_of_forall_mem measurableSet_Ioo h)

/-- The exponential displacement integrates to at most its terminal value. -/
theorem displacement_integral_le (h : b ≤ l) (hC : 0 ≤ C) (hu : 0 ≤ u) :
    (∫ r in Set.Ioo b l, C * u * Real.exp r) ≤ C * u * Real.exp l := by
  have hk : 0 ≤ C * u := mul_nonneg hC hu
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const_mul, integral_exp, mul_sub]
  have h0 : 0 ≤ C * u * Real.exp b := mul_nonneg hk (Real.exp_pos b).le
  linarith

/-- Comparison of the integrated hazards for two speed paths. -/
theorem spent_shift_le (h : b ≤ l) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hm : Measurable (U w)) (hm' : Measurable (U w'))
    (hw : ∀ r, U w r ∈ Set.Icc (0 : ℝ) 1) (hw' : ∀ r, U w' r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ r, U w' r ≤ U w r + C * u * Real.exp r) :
    spent U w' b l ≤ spent U w b l + C * u * Real.exp l := by
  have hk : 0 ≤ C * u := mul_nonneg hC hu
  have hE : IntegrableOn (fun r => C * u * Real.exp r) (Set.Ioo b l) :=
    integrableOn_Ioo_of_mem_Icc (continuous_const.mul Real.continuous_exp).measurable
      fun r hr => ⟨mul_nonneg hk (Real.exp_pos r).le,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2.le) hk⟩
  have hU : IntegrableOn (U w) (Set.Ioo b l) :=
    integrableOn_Ioo_of_mem_Icc hm fun r _ => hw r
  have hU' : IntegrableOn (U w') (Set.Ioo b l) :=
    integrableOn_Ioo_of_mem_Icc hm' fun r _ => hw' r
  unfold spent
  calc ∫ r in Set.Ioo b l, U w' r
      ≤ ∫ r in Set.Ioo b l, (U w r + C * u * Real.exp r) :=
        setIntegral_mono_on hU' (hU.add hE) measurableSet_Ioo fun r _ => hs r
    _ = (∫ r in Set.Ioo b l, U w r) + ∫ r in Set.Ioo b l, C * u * Real.exp r :=
        integral_add hU hE
    _ ≤ (∫ r in Set.Ioo b l, U w r) + C * u * Real.exp l :=
        add_le_add le_rfl (displacement_integral_le h hC hu)

/-- A bounded displacement of cumulative time costs an exponential survival factor. -/
theorem survival_shift_le (hw : 0 < t.budget) {d : ℝ}
    (h : spent U w' b l ≤ spent U w b l + d) :
    survival t U w b l ≤ Real.exp (d / t.budget) * survival t U w' b l := by
  unfold survival
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : 0 ≤ (spent U w b l + d - spent U w' b l) / t.budget :=
    div_nonneg (by linarith) hw.le
  have e : d / t.budget + -spent U w' b l / t.budget - -spent U w b l / t.budget
      = (spent U w b l + d - spent U w' b l) / t.budget := by ring
  linarith

/-- At an observation the speed prefactor can only help the promoted word. -/
theorem endpointWeight_shift_le {x : Tick} {d : ℝ} (hw : 0 < t.budget)
    (h₀ : 0 ≤ U w x.age) (hs : U w x.age ≤ U w' x.age)
    (h : spent U w' x.1 x.age ≤ spent U w x.1 x.age + d) :
    endpointWeight t U x w ≤ Real.exp (d / t.budget) * endpointWeight t U x w' := by
  have hS := survival_shift_le hw h
  unfold endpointWeight
  split_ifs with hc
  · exact hS
  · have hS' : 0 ≤ Real.exp (d / t.budget) * survival t U w' x.1 x.age :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have key : U w x.age * survival t U w x.1 x.age
        ≤ Real.exp (d / t.budget) * (U w' x.age * survival t U w' x.1 x.age) :=
      calc U w x.age * survival t U w x.1 x.age
          ≤ U w x.age * (Real.exp (d / t.budget) * survival t U w' x.1 x.age) :=
            mul_le_mul_of_nonneg_left hS h₀
        _ ≤ U w' x.age * (Real.exp (d / t.budget) * survival t U w' x.1 x.age) :=
            mul_le_mul_of_nonneg_right hs hS'
        _ = Real.exp (d / t.budget) * (U w' x.age * survival t U w' x.1 x.age) := by ring
    calc U w x.age * survival t U w x.1 x.age / t.budget
        ≤ Real.exp (d / t.budget) * (U w' x.age * survival t U w' x.1 x.age) / t.budget := by
          gcongr
      _ = Real.exp (d / t.budget) * (U w' x.age * survival t U w' x.1 x.age / t.budget) := by
          ring

end Percolation.Influence.Clock
