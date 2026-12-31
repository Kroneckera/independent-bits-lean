/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Mass
public import Percolation.Lattice.Subcritical.Renewal.TiltedDirect
public import Percolation.Tools.Convolution.BoundedRenewal

/-!
# The renewal equation of the tilted two-point function

Outline: `GUIDE.md` §12.13.

Let `t` be a supporting tilt of the decay rate. The two renewal equations of
`Lattice.tilted_reach_eq` combine to one equation `F = w + f ⋆ F` for the tilted two-point function
`F(v) = exp (t · v) τ(0, v)` on the sites of positive height.

* `Lattice.renewalSource p t`: the inhomogeneous term `w`.
* `Lattice.tilted_reach_eq_add_conv`: the equation, with `f = renewalStep p t true`.
* `Lattice.summable_renewalStep_mul_cutWeight`, `Lattice.abs_renewalSource_mul_cutWeight_le`: the
  exponential tails of `f` and `w` on the scale `cutLength d p`.
-/

@[expose] public section

open BernoulliCube DiscreteConvolution MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {x : Site d} {t : Fin d → ℝ}

/-! ### One renewal equation -/

/-- The part of the tilted two-point function on the sites of positive height is at most one. -/
theorem tilted_reach_le_one (ht : IsSupportingTilt p x t) (c : Bool) (v : Site d) :
    tilted t ((tiltHeight t).reach p c) v ≤ 1 := by
  refine le_trans ?_ (ht.exp_sum_mul_twoPoint_le_one v)
  rw [tilted]
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal (twoPoint_nonneg p 0 v)
    (((tiltHeight t).reach_le_reach_false p c v).trans ((tiltHeight t).reach_le_twoPoint p false v))

/-- The inhomogeneous term of the renewal equation of the tilted two-point function. -/
noncomputable def renewalSource (p : unitInterval) (t : Fin d → ℝ) (v : Site d) : ℝ :=
  tilted t ((tiltHeight t).direct p false) v -
    (renewalStep p t true ⋆ᵣ₊ tilted t ((tiltHeight t).direct p false)) v +
    (renewalStep p t false ⋆ᵣ₊ tilted t ((tiltHeight t).direct p true)) v

/-- The kernels of one step are at most the clusters without a cut, up to a factor. -/
theorem renewalStep_le (p : unitInterval) (t : Fin d → ℝ) (c : Bool) (v : Site d) :
    renewalStep p t c v ≤
      ((1 - p : ℝ) ^ (2 * d))⁻¹ * tilted t ((tiltHeight t).direct p false) v := by
  refine (renewalStep_le_mul_tilted_direct p t c v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      (inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _)))
  exact ENNReal.toReal_mono (Height.direct_ne_top _ p _ v)
    ((tiltHeight t).direct_le_direct_false p c v)

/-- At a site of positive height the kernel `reach` counts all finite clusters that contain it. -/
theorem Height.reach_false_of_pos (r : Height d) {v : Site d} (hv : 0 < r v) :
    r.reach p false v = clusterMass p fun A => v ∈ clusterSites 0 A := by
  simp [Height.reach, hv]

/-! ### Exponential tails of the renewal equation -/

/-- The weight `exp (‖v‖ / E)`, `E = cutLength d p`, of the renewal estimate. -/
noncomputable def cutWeight (d : ℕ) (p : unitInterval) (v : Site d) : ℝ :=
  Real.exp (supNorm v / cutLength d p)

/-- The weight is positive. -/
theorem cutWeight_pos (p : unitInterval) (v : Site d) : 0 < cutWeight d p v :=
  Real.exp_pos _

/-- The weight is at least one. -/
theorem one_le_cutWeight (p : unitInterval) (v : Site d) : 1 ≤ cutWeight d p v :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) (cutLength_pos d p).le)

/-- The weight is one at `0`. -/
theorem cutWeight_zero (d : ℕ) (p : unitInterval) : cutWeight d p 0 = 1 := by
  simp [cutWeight]

/-- The weight is submultiplicative. -/
theorem cutWeight_add_le (p : unitInterval) (a b : Site d) :
    cutWeight d p (a + b) ≤ cutWeight d p a * cutWeight d p b := by
  rw [cutWeight, cutWeight, cutWeight, ← Real.exp_add, ← add_div]
  have := (cutLength_pos d p).le
  gcongr
  exact_mod_cast supNorm_add_le a b

/-- The constant `E₁ = B ^ (2 d) E` that bounds the weighted mass of the kernels of one step. -/
noncomputable def stepLength (d : ℕ) (p : unitInterval) : ℝ :=
  subcriticalScale d p ^ (2 * d) * cutLength d p

/-- The factor `(1 - p) ^ (-2 d)` is at most `B ^ (2 d)`. -/
theorem inv_one_sub_pow_le (hl : 0 < invCorrLength d p) :
    ((1 - p : ℝ) ^ (2 * d))⁻¹ ≤ subcriticalScale d p ^ (2 * d) := by
  rw [← inv_pow]
  have h := one_div_subcriticalScale_le_one_sub hl
  have hp : (0 : ℝ) < 1 - p := (one_div_pos.2 (subcriticalScale_pos d p)).trans_le h
  gcongr
  rw [one_div] at h
  exact inv_le_of_inv_le₀ (subcriticalScale_pos d p) h

/-- The weighted mass of the kernel of one step. -/
theorem summable_renewalStep_mul_cutWeight (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) :
    (Summable fun v => renewalStep p t c v * cutWeight d p v) ∧
      ∑' v, renewalStep p t c v * cutWeight d p v ≤ stepLength d p := by
  have hsum := summable_exp_mul_tilted_direct hl hx ht false
  have hterm : ∀ v, renewalStep p t c v * cutWeight d p v ≤
      ((1 - p : ℝ) ^ (2 * d))⁻¹ * (Real.exp (supNorm v / cutLength d p) *
        tilted t ((tiltHeight t).direct p false) v) := fun v =>
    (mul_le_mul_of_nonneg_right (renewalStep_le p t c v) (cutWeight_pos p v).le).trans_eq
      (by rw [cutWeight]; ring)
  have hs : Summable fun v => renewalStep p t c v * cutWeight d p v :=
    (hsum.mul_left _).of_nonneg_of_le (fun v => mul_nonneg (renewalStep_nonneg p t c v)
      (cutWeight_pos p v).le) hterm
  refine ⟨hs, (hs.tsum_le_tsum hterm (hsum.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, stepLength]
  exact mul_le_mul (inv_one_sub_pow_le hl) (tsum_exp_mul_tilted_direct_le hl hx ht false)
    (tsum_nonneg fun v => mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ v))
    (pow_nonneg (subcriticalScale_pos d p).le _)

/-- The scale `E₁` is at least `E`, and `E` is at least one. -/
theorem one_le_cutLength_and_le_stepLength (d : ℕ) (p : unitInterval) :
    1 ≤ cutLength d p ∧ cutLength d p ≤ stepLength d p :=
  ⟨Real.one_le_exp (pow_nonneg (subcriticalScale_pos d p).le _),
    le_mul_of_one_le_left (cutLength_pos d p).le
      (one_le_pow₀ (one_le_two.trans (two_le_subcriticalScale d p)))⟩

/-- The weighted bound for the clusters without a cut. -/
theorem tilted_direct_mul_cutWeight_le (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) (v : Site d) :
    |tilted t ((tiltHeight t).direct p c) v| * cutWeight d p v ≤ stepLength d p := by
  rw [abs_of_nonneg (tilted_nonneg t _ v)]
  refine le_trans ?_ (one_le_cutLength_and_le_stepLength d p).2
  have h := tilted_direct_le hl hx ht c v
  rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h

/-- The kernel of one step is summable. -/
theorem summable_renewalStep_of_tilt (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) : Summable (renewalStep p t c) :=
  (summable_renewalStep_mul_cutWeight hl hx ht c).1.of_nonneg_of_le (renewalStep_nonneg p t c)
    fun v => le_mul_of_one_le_right (renewalStep_nonneg p t c v) (one_le_cutWeight p v)

/-- The inhomogeneous term has an exponential tail. -/
theorem abs_renewalSource_mul_cutWeight_le (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (v : Site d) :
    |renewalSource p t v| * cutWeight d p v ≤ 3 * stepLength d p ^ 2 := by
  have h1 : 1 ≤ stepLength d p := (one_le_cutLength_and_le_stepLength d p).1.trans
    (one_le_cutLength_and_le_stepLength d p).2
  have hD := tilted_direct_mul_cutWeight_le hl hx ht false v
  have hconv : ∀ c c' : Bool, |(renewalStep p t c ⋆ᵣ₊ tilted t ((tiltHeight t).direct p c')) v| *
      cutWeight d p v ≤ stepLength d p * stepLength d p := fun c c' => by
    obtain ⟨hs, hle⟩ := summable_renewalStep_mul_cutWeight hl hx ht c
    have habs : ∀ v, |renewalStep p t c v| = renewalStep p t c v := fun v =>
      abs_of_nonneg (renewalStep_nonneg p t c v)
    exact abs_addRingConvolution_mul_weight_le (cutWeight_pos p) (cutWeight_add_le p)
      (by simpa only [habs] using hs) (by simpa only [habs] using hle)
      (tilted_direct_mul_cutWeight_le hl hx ht c') v
  have hw := (cutWeight_pos p v).le
  calc |renewalSource p t v| * cutWeight d p v
      ≤ (|tilted t ((tiltHeight t).direct p false) v| +
          |(renewalStep p t true ⋆ᵣ₊ tilted t ((tiltHeight t).direct p false)) v| +
          |(renewalStep p t false ⋆ᵣ₊ tilted t ((tiltHeight t).direct p true)) v|) *
            cutWeight d p v := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ stepLength d p + stepLength d p * stepLength d p +
          stepLength d p * stepLength d p := by
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add hD (hconv true false)) (hconv false true)
    _ ≤ 3 * stepLength d p ^ 2 := by nlinarith

/-- **The renewal equation of the tilted two-point function** on the sites of positive height:
`F = w + f ⋆ F` with `f = renewalStep p t true` and `w = renewalSource p t`. -/
theorem tilted_reach_eq_add_conv (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (v : Site d) :
    tilted t ((tiltHeight t).reach p false) v = renewalSource p t v +
      (renewalStep p t true ⋆ᵣ₊ tilted t ((tiltHeight t).reach p false)) v := by
  have hp1 := lt_one_of_invCorrLength_pos hl
  have hbound : ∀ (c : Bool) (v : Site d), ‖tilted t ((tiltHeight t).reach p c) v‖ ≤ 1 :=
    fun c v => by
      rw [Real.norm_of_nonneg (tilted_nonneg t _ v)]
      exact tilted_reach_le_one ht c v
  have hD : ∀ v, ‖tilted t ((tiltHeight t).direct p false) v‖ ≤ stepLength d p := fun v => by
    refine le_trans ?_ (tilted_direct_mul_cutWeight_le hl hx ht false v)
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_cutWeight p v)
  exact eq_add_conv_of_two_step_of_bounded (summable_renewalStep_of_tilt hl hx ht true).norm
    (summable_renewalStep_of_tilt hl hx ht false).norm hD (hbound true)
    (tilted_reach_eq hp1 t true) (tilted_reach_eq hp1 t false) v

end Percolation.Lattice
