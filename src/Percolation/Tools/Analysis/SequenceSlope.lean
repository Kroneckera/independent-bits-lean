/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Sequences that tend to one with a given slope

Mathlib-only tool. Let `ζ` be a sequence of positive numbers that tends to zero. A sequence `A` has
the slope `a` with respect to `ζ` (`Percolation.HasSlope`) if `(A - 1) / ζ` tends to `a`. Slopes are
added in products (`HasSlope.mul`), a differentiable function near a point where it is one gives a
slope (`HasSlope.of_hasDerivAt`), and the sign of the slope tells whether the sequence is less or
greater than one from some place on (`HasSlope.eventually_lt`, `HasSlope.eventually_gt`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation

/-- The sequence `A` tends to one like `1 + a * ζ`: the quotients `(A - 1) / ζ` tend to `a`. -/
def HasSlope (ζ A : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun D => (A D - 1) / ζ D) atTop (𝓝 a)

/-- Unfolding of `HasSlope`. -/
theorem hasSlope_iff {ζ A : ℕ → ℝ} {a : ℝ} :
    HasSlope ζ A a ↔ Tendsto (fun D => (A D - 1) / ζ D) atTop (𝓝 a) :=
  Iff.rfl

variable {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0)) (hζ₀ : ∀ᶠ D in atTop, 0 < ζ D) {A B : ℕ → ℝ}
  {a b : ℝ}

include hζ hζ₀ in
/-- A sequence with a slope tends to one. -/
theorem HasSlope.tendsto_one (hA : HasSlope ζ A a) : Tendsto A atTop (𝓝 1) := by
  have h : Tendsto (fun D => (A D - 1) / ζ D * ζ D + 1) atTop (𝓝 (a * 0 + 1)) :=
    (hA.mul hζ).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hζ₀] with D hD
  rw [div_mul_cancel₀ _ hD.ne', sub_add_cancel]

include hζ hζ₀ in
/-- The slopes of the factors of a product are added. -/
theorem HasSlope.mul (hA : HasSlope ζ A a) (hB : HasSlope ζ B b) :
    HasSlope ζ (fun D => A D * B D) (a + b) := by
  have h := (Tendsto.mul hA (hB.tendsto_one hζ hζ₀)).add hB
  rw [mul_one] at h
  refine h.congr fun D => ?_
  ring

include hζ hζ₀ in
/-- The inverse has the opposite slope. -/
theorem HasSlope.inv (hA : HasSlope ζ A a) : HasSlope ζ (fun D => (A D)⁻¹) (-a) := by
  have h1 := hA.tendsto_one hζ hζ₀
  have h := (Tendsto.div hA h1 one_ne_zero).neg
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [h1.eventually_ne one_ne_zero, hζ₀] with D hD hD'
  have := hD'.ne'
  simp only [Pi.div_apply]
  field_simp
  ring

/-- A sequence `1 + x` with `x / ζ → a`. -/
theorem hasSlope_one_add {x : ℕ → ℝ} (hx : Tendsto (fun D => x D / ζ D) atTop (𝓝 a)) :
    HasSlope ζ (fun D => 1 + x D) a := by
  refine hx.congr fun D => ?_
  rw [add_sub_cancel_left]

include hζ hζ₀ in
/-- The values of a differentiable function near a point where it is one. -/
theorem HasSlope.of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 1)
    {x : ℕ → ℝ} (hx : Tendsto (fun D => x D / ζ D) atTop (𝓝 a)) :
    HasSlope ζ (fun D => f (x D)) (f' * a) := by
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h := hx.mul hζ
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hζ₀] with D hD
    rw [div_mul_cancel₀ _ hD.ne']
  have hd := (continuousAt_dslope_same.2 hf.differentiableAt).tendsto.comp hx0
  rw [dslope_same, hf.deriv] at hd
  refine (hd.mul hx).congr fun D => ?_
  have h := sub_smul_dslope f 0 (x D)
  rw [sub_zero, smul_eq_mul, h0] at h
  rw [← h, Function.comp_apply]
  ring

include hζ₀ in
/-- A sequence with a negative slope is less than one from some place on. -/
theorem HasSlope.eventually_lt (hA : HasSlope ζ A a) (ha : a < 0) :
    ∀ᶠ D in atTop, A D < 1 := by
  filter_upwards [hζ₀, hA.eventually_lt_const ha] with D hD h
  rw [div_lt_iff₀ hD, zero_mul] at h
  linarith

include hζ₀ in
/-- A sequence with a positive slope is greater than one from some place on. -/
theorem HasSlope.eventually_gt (hA : HasSlope ζ A a) (ha : 0 < a) :
    ∀ᶠ D in atTop, 1 < A D := by
  filter_upwards [hζ₀, hA.eventually_const_lt ha] with D hD h
  rw [lt_div_iff₀ hD, zero_mul] at h
  linarith

end Percolation
