/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Convolution.Translation

/-!
# Renewal equations for bounded functions

Outline: `GUIDE.md` §1.16.

Convolution of an absolutely summable kernel with a bounded function is a bounded function, and
these operations commute. So two renewal equations `F = D + E ⋆ H` and `H = P + f ⋆ H` with bounded
`F` and `H` combine to one equation `F = (D - f ⋆ D + E ⋆ P) + f ⋆ F`. The functions `F` and `H`
need not be summable; at a supporting tilt of the two-point function they are not.

* `Percolation.commute_convOp`: convolution operators commute.
* `Percolation.eq_add_conv_of_two_step_of_bounded`: the combination of the two equations.
* `Percolation.abs_addRingConvolution_mul_weight_le`: a pointwise bound with a submultiplicative
  weight is preserved by convolution.
-/

@[expose] public section

open DiscreteConvolution BoundedContinuousFunction

namespace Percolation

variable {G : Type*} [AddCommGroup G]

/-- Convolution operators commute. -/
theorem commute_convOp [TopologicalSpace G] [DiscreteTopology G] {f g : G → ℝ}
    (hf : Summable fun v => ‖f v‖) (hg : Summable fun v => ‖g v‖) :
    Commute (convOp f) (convOp g) := by
  rw [commute_iff_eq, convOp_mul hf hg, convOp_mul hg hf, addRingConvolution_comm]

/-- **Two renewal equations as one.** If `H = P + f ⋆ H` and `F = D + E ⋆ H` with absolutely
summable `f`, `E` and bounded `D`, `H`, then `F = (D - f ⋆ D + E ⋆ P) + f ⋆ F`. -/
theorem eq_add_conv_of_two_step_of_bounded {D E P f H F : G → ℝ} (hf : Summable fun v => ‖f v‖)
    (hE : Summable fun v => ‖E v‖) {C C' : ℝ} (hD : ∀ v, ‖D v‖ ≤ C) (hH : ∀ v, ‖H v‖ ≤ C')
    (hR : ∀ v, H v = P v + (f ⋆ᵣ₊ H) v) (hF : ∀ v, F v = D v + (E ⋆ᵣ₊ H) v) (v : G) :
    F v = (D v - (f ⋆ᵣ₊ D) v + (E ⋆ᵣ₊ P) v) + (f ⋆ᵣ₊ F) v := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let D' : G →ᵇ ℝ := .ofNormedAddCommGroupDiscrete D C hD
  let H' : G →ᵇ ℝ := .ofNormedAddCommGroupDiscrete H C' hH
  have hP : P = (H' - convOp f H' : G →ᵇ ℝ) := funext fun v => by
    rw [sub_apply, convOp_apply_eq hf]
    exact eq_sub_of_add_eq (hR v).symm
  have hF' : F = (D' + convOp E H' : G →ᵇ ℝ) := funext fun v => by
    rw [add_apply, convOp_apply_eq hE]
    exact hF v
  have hcomm : convOp E (convOp f H') = convOp f (convOp E H') :=
    congrArg (fun T => T H') (commute_convOp hE hf).eq
  have h1 : (f ⋆ᵣ₊ D) v = convOp f D' v := (convOp_apply_eq hf D' v).symm
  rw [h1, hP, hF', ← convOp_apply_eq hE, ← convOp_apply_eq hf, map_sub, map_add, hcomm]
  simp only [add_apply, sub_apply]
  rw [show D v = D' v from rfl]
  ring

/-- Convolution preserves pointwise bounds with a submultiplicative weight: if `∑ |f| ω ≤ A` and
`|g| ω ≤ W`, then `|f ⋆ g| ω ≤ A W`. -/
theorem abs_addRingConvolution_mul_weight_le {f g ω : G → ℝ} (hω0 : ∀ v, 0 < ω v)
    (hω : ∀ a b, ω (a + b) ≤ ω a * ω b) {A W : ℝ} (hf : Summable fun v => |f v| * ω v)
    (hA : ∑' v, |f v| * ω v ≤ A) (hW : ∀ v, |g v| * ω v ≤ W) (v : G) :
    |(f ⋆ᵣ₊ g) v| * ω v ≤ A * W := by
  have hW0 : 0 ≤ W := (mul_nonneg (abs_nonneg _) (hω0 v).le).trans (hW v)
  have hterm : ∀ z, |f z * g (v - z)| * ω v ≤ |f z| * ω z * W := fun z => by
    have h := hω z (v - z)
    rw [add_sub_cancel] at h
    calc |f z * g (v - z)| * ω v ≤ |f z| * |g (v - z)| * (ω z * ω (v - z)) := by
          rw [abs_mul]
          gcongr
      _ = |f z| * ω z * (|g (v - z)| * ω (v - z)) := by ring
      _ ≤ |f z| * ω z * W := mul_le_mul_of_nonneg_left (hW _)
          (mul_nonneg (abs_nonneg _) (hω0 z).le)
  have hsum : Summable fun z => |f z * g (v - z)| * ω v :=
    (hf.mul_right W).of_nonneg_of_le (fun z => mul_nonneg (abs_nonneg _) (hω0 v).le) hterm
  have hsum' : Summable fun z => |f z * g (v - z)| := by
    refine (hsum.mul_right (ω v)⁻¹).congr fun z => ?_
    rw [mul_assoc, mul_inv_cancel₀ (hω0 v).ne', mul_one]
  rw [addRingConvolution_eq_tsum_sub]
  calc |∑' z, f z * g (v - z)| * ω v ≤ (∑' z, |f z * g (v - z)|) * ω v := by
        gcongr
        · exact (hω0 v).le
        · exact norm_tsum_le_tsum_norm (f := fun z => f z * g (v - z)) hsum'
    _ = ∑' z, |f z * g (v - z)| * ω v := tsum_mul_right.symm
    _ ≤ ∑' z, |f z| * ω z * W := hsum.tsum_le_tsum hterm (hf.mul_right W)
    _ = (∑' z, |f z| * ω z) * W := tsum_mul_right
    _ ≤ A * W := by gcongr

end Percolation
