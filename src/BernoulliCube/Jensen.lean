/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ConditionalMean
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Jensen's inequality for Bernoulli products

See `GUIDE.md`, section 20.

* `ConvexOn.map_bernExp_le`, `ConcaveOn.le_map_bernExp`: Jensen's inequality for a convex, resp.
  concave, function on a set that contains the values. `ConvexOn.map_bernCondExp_le` is the form for
  the mean with a weight `w ≥ 0`, for example conditional on an event.
* `bernExp_rpow_le_rpow`: `E f ^ a ≤ (E f) ^ a` for `f ≥ 0` and `0 ≤ a ≤ 1`; `bernExp_sqrt_le_sqrt`
  is the case `E √f ≤ √(E f)`.
-/

@[expose] public section

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f : (ι → Bool) → ℝ}

/-- **Jensen's inequality** for a convex function `φ` on a set `s` that contains the values of `f`:
`φ (E f) ≤ E φ(f)`. -/
theorem _root_.ConvexOn.map_bernExp_le {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hp : IsBias p) (hf : ∀ x, f x ∈ s) : φ (bernExp p f) ≤ bernExp p fun x => φ (f x) :=
  hφ.map_sum_le (fun x _ => bernWeight_nonneg hp x) (sum_bernWeight p) fun x _ => hf x

/-- **Jensen's inequality** for a concave function `φ` on a set `s` that contains the values of `f`:
`E φ(f) ≤ φ (E f)`. -/
theorem _root_.ConcaveOn.le_map_bernExp {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ)
    (hp : IsBias p) (hf : ∀ x, f x ∈ s) : bernExp p (fun x => φ (f x)) ≤ φ (bernExp p f) :=
  hφ.le_map_sum (fun x _ => bernWeight_nonneg hp x) (sum_bernWeight p) fun x _ => hf x

/-- **Jensen's inequality** for a weight `w ≥ 0` with positive mean and a convex function `φ` on a
set `s` that contains the values of `f`. -/
theorem _root_.ConvexOn.map_bernCondExp_le {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hp : IsBias p) {w : (ι → Bool) → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hw₀ : 0 < bernExp p w) (hf : ∀ x, f x ∈ s) :
    φ (bernCondExp p w f) ≤ bernCondExp p w fun x => φ (f x) := by
  have h := hφ.map_centerMass_le (t := Finset.univ) (w := fun x => bernWeight p x * w x) (p := f)
    (fun x _ => mul_nonneg (bernWeight_nonneg hp x) (hw x)) hw₀ fun x _ => hf x
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at h
  change φ ((bernExp p w)⁻¹ * _) ≤ (bernExp p w)⁻¹ * _ at h
  rw [inv_mul_eq_div, inv_mul_eq_div] at h
  simpa only [bernCondExp, bernExp, mul_assoc] using h

/-- Jensen's inequality for a concave power: `E f ^ a ≤ (E f) ^ a` for `f ≥ 0` and `0 ≤ a ≤ 1`. -/
theorem bernExp_rpow_le_rpow (hp : IsBias p) (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : bernExp p (fun x => f x ^ a) ≤ bernExp p f ^ a :=
  (Real.concaveOn_rpow ha0 ha1).le_map_bernExp hp hf

/-- **Jensen's inequality** for a weight `w ≥ 0` with positive mean `M`, without a division: for a
convex function `φ` on a set that contains the values of `f`, `M φ (E (w f) / M) ≤ E (w φ(f))`. -/
theorem _root_.ConvexOn.mul_map_bernExp_div_le {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hp : IsBias p) {w : (ι → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (hw₀ : 0 < bernExp p w)
    (hf : ∀ x, f x ∈ s) :
    bernExp p w * φ (bernExp p (fun x => w x * f x) / bernExp p w) ≤
      bernExp p fun x => w x * φ (f x) :=
  (le_div_iff₀' hw₀).1 (hφ.map_bernCondExp_le hp hw hw₀ hf)

/-- Jensen's inequality for the square root: `E √f ≤ √(E f)` for `f ≥ 0`. -/
theorem bernExp_sqrt_le_sqrt (hp : IsBias p) (hf : ∀ x, 0 ≤ f x) :
    bernExp p (fun x => √(f x)) ≤ √(bernExp p f) := by
  simp only [Real.sqrt_eq_rpow]
  exact bernExp_rpow_le_rpow hp hf (by norm_num) (by norm_num)

end BernoulliCube
