/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Axis
public import Percolation.Lattice.Subcritical.Renewal.TiltedEquation
public import Percolation.Lattice.Subcritical.Renewal.Turn
public import Percolation.Tools.Renewal.HeightSeries

/-!
# The renewal structure of a subcritical cluster

Source: *Monotone Functions of Independent Bits*, the chapter on the renewal structure.

Let `0 < p < p_c(ℤ^d)`, let `λ` be the inverse correlation length, and call the first coordinate of
a site its level. A site of a cluster is a cut if it is the only site of the cluster on its level. A
cluster that contains `0` and `v` is cut at all its cuts between `0` and `v` into two end pieces and
some middle pieces, whose weights are independent up to a constant factor. The kernels are

* `F v = e ^ (λ v₁) τ_p(0, v)`,
* `D v`, the part of `F v` from the clusters without a cut between `0` and `v`,
* `g v`, `Lattice.endPiece`: the part of `D v` from the clusters in which `v` is the only site of
  the highest level, divided by `(1 - p) ^ d`,
* `f v`, `Lattice.renewalStep` with the flag `true`: the part of `D v` from the clusters in which
  also `0` is the only site of the lowest level, divided by `(1 - p) ^ (2 d)`.

They vanish for `v₁ ≤ 0`. More generally the levels can be the heights of any supporting tilt of the
decay rate; a cut is then a site at a distance at least one, in height, from all other sites of the
cluster.

* `Lattice.hasSum_endPiece_conv`: **cutting at all cuts**, `F = D + ∑ₖ g ⋆ f^{⋆k} ⋆ g`.
* `Lattice.tsum_convPow_renewalStep_le`: `∑_{k ≥ 1} f^{⋆k} ≤ (1 - p) ^ (-2 d) F`.
* `Lattice.exp_mul_twoPoint_eq_add_tsum`: the first equation on the axis, for the two-point
  function.
* `Lattice.exists_summable_exp_mul_pieces`: `D`, `g` and `f` decay exponentially.
* `Lattice.tsum_renewalStep_axisTilt`: `∑ f = 1`. So `f` is the law of the steps of a random walk,
  and `f^{⋆k} v` is the probability that the walk is at `v` after `k` steps.
-/

@[expose] public section

open DiscreteConvolution MeasureTheory Percolation.Renewal
open scoped ENNReal

namespace Percolation.Lattice

variable {d m : ℕ} {p : unitInterval} {x : Site d} {t : Fin d → ℝ}

/-- The kernel of the end pieces: the tilted weight of the clusters of `0` that contain `v`, have no
cut between `0` and `v`, and have `v` as their only highest site, divided by `(1 - p) ^ d`. -/
noncomputable def endPiece (p : unitInterval) (t : Fin d → ℝ) (v : Site d) : ℝ :=
  ((1 - p : ℝ) ^ d)⁻¹ * tilted t ((tiltHeight t).segment p false) v

/-- The kernel of the end pieces is nonnegative. -/
theorem endPiece_nonneg (p : unitInterval) (t : Fin d → ℝ) (v : Site d) : 0 ≤ endPiece p t v :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _)) (tilted_nonneg t _ v)

/-- The kernel of the end pieces is at most that of the clusters without a cut, up to a factor. -/
theorem endPiece_le (p : unitInterval) (t : Fin d → ℝ) (v : Site d) : endPiece p t v ≤
    ((1 - p : ℝ) ^ d)⁻¹ * tilted t ((tiltHeight t).direct p false) v :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (Height.direct_ne_top _ p false v)
      (Height.segment_le_direct _ p false v))
    (Real.exp_nonneg _)) (inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _))

/-- The step kernel of the first piece is the kernel of the end pieces, up to a factor. -/
theorem renewalStep_false_eq (p : unitInterval) (t : Fin d → ℝ) :
    renewalStep p t false = ((1 - p : ℝ) ^ d)⁻¹ • endPiece p t := by
  ext v
  rw [Pi.smul_apply, smul_eq_mul, endPiece, renewalStep, two_mul, pow_add, mul_inv, mul_assoc]

/-- **The last piece is an end piece**, turned by 180 degrees: the kernel of the rooted clusters
without a cut is `(1 - p) ^ d` times that of the end pieces. -/
theorem tilted_direct_true_eq (hp : p < 1) (t : Fin d → ℝ) :
    tilted t ((tiltHeight t).direct p true) = ((1 - p : ℝ) ^ d) • endPiece p t := by
  have hq : (1 - p : ℝ) ^ d ≠ 0 := pow_ne_zero _ (sub_pos.2 (show (p : ℝ) < 1 from hp)).ne'
  ext v
  rw [Pi.smul_apply, smul_eq_mul, endPiece, mul_inv_cancel_left₀ hq, tilted, tilted,
    Height.direct_true_eq_segment_false]

/-- The kernels of the clusters without a cut vanish at heights that are not positive. -/
theorem tilted_direct_eq_zero (p : unitInterval) (t : Fin d → ℝ) (c : Bool) {v : Site d}
    (hv : tiltHeight t v ≤ 0) : tilted t ((tiltHeight t).direct p c) v = 0 := by
  have h := nonpos_iff_eq_zero.1 ((Height.direct_le_reach _ p c v).trans_eq
    (Height.reach_eq_zero _ p c hv))
  simp [tilted, h]

/-- A middle piece raises the height by at least one. -/
theorem renewalStep_true_eq_zero (p : unitInterval) (t : Fin d → ℝ) {v : Site d}
    (hv : tiltHeight t v < 1) : renewalStep p t true v = 0 := by
  have h : (tiltHeight t).segment p true v = 0 := by
    refine (tsum_congr fun A => ?_).trans tsum_zero
    obtain ⟨-, ⟨⟨hvA, hv0, hroot⟩, -⟩, -⟩ := A.property
    refine absurd (hroot rfl v hvA ?_) (not_le.2 hv)
    rintro rfl
    exact hv0.ne' (map_zero (tiltHeight t))
  simp [renewalStep, tilted, h]

section Subcritical

variable (hl : 0 < invCorrLength d p) (hx : x ≠ 0) (ht : IsSupportingTilt p x t)

include hl hx ht

/-- The kernels of the clusters without a cut are summable. -/
theorem summable_tilted_direct (c : Bool) :
    Summable (tilted t ((tiltHeight t).direct p c)) :=
  (summable_exp_mul_tilted_direct hl hx ht c).of_nonneg_of_le (tilted_nonneg t _) fun v =>
    le_mul_of_one_le_left (tilted_nonneg t _ v) (Real.one_le_exp
      (div_nonneg (Nat.cast_nonneg _) (cutLength_pos d p).le))

/-- The kernel of the end pieces is summable. -/
theorem summable_endPiece : Summable (endPiece p t) :=
  ((summable_tilted_direct hl hx ht false).mul_left _).of_nonneg_of_le (endPiece_nonneg p t)
    (endPiece_le p t)

/-- **Cutting at all cuts.** At every site the tilted weight `F` of the clusters that contain `0`
and `v` is the part `D` of the clusters without a cut between `0` and `v`, plus the sum over `k ≥ 0`
of `g ⋆ f^{⋆k} ⋆ g`: an end piece, `k` middle pieces and an end piece. -/
theorem hasSum_endPiece_conv (v : Site d) :
    HasSum (fun k => (endPiece p t ⋆ᵣ₊ (convPow (renewalStep p t true) k ⋆ᵣ₊ endPiece p t)) v)
      (tilted t ((tiltHeight t).reach p false) v -
        tilted t ((tiltHeight t).direct p false) v) := by
  have hp1 := lt_one_of_invCorrLength_pos hl
  have hq : (1 - p : ℝ) ^ d ≠ 0 := pow_ne_zero _ (sub_pos.2 (show (p : ℝ) < 1 from hp1)).ne'
  have hg := (summable_endPiece hl hx ht).norm
  have hf := (summable_renewalStep_of_tilt hl hx ht true).norm
  have hex {a b : Site d → ℝ} (ha : Summable fun v => ‖a v‖) (hb : Summable fun v => ‖b v‖) :
      AddConvolutionExists (.mul ℕ ℝ) a b := fun v => (summable_norm_addFiber ha hb v).of_norm
  have h := hasSum_conv_convPow_conv (r := (tiltHeight t).toAddMonoidHom)
    (H := tilted t ((tiltHeight t).reach p true)) hf (summable_tilted_direct hl hx ht true).norm
    (fun v hv => renewalStep_true_eq_zero p t hv) (fun v hv => tilted_direct_eq_zero p t true hv)
    (fun v hv => by simp [tilted, Height.reach_eq_zero _ p true (show tiltHeight t v ≤ 0 from hv)])
    (funext fun v => tilted_reach_eq hp1 t true v)
    (summable_renewalStep_of_tilt hl hx ht false).norm (fun v hv => by
      have h1 := renewalStep_le_mul_tilted_direct p t false v
      rw [tilted_direct_eq_zero p t false hv, mul_zero] at h1
      exact h1.antisymm (renewalStep_nonneg p t false v)) v
  rw [tilted_reach_eq hp1 t false v, add_sub_cancel_left]
  convert h using 2 with k
  have hk := summable_norm_convPow hf k
  have hkg := summable_norm_addRingConvolution hk hg
  have hE := (summable_renewalStep_of_tilt hl hx ht false).norm
  rw [tilted_direct_true_eq hp1, addRingConvolution_smul _ _ _ (hex hk hg),
    addRingConvolution_smul _ _ _ (hex hE hkg), renewalStep_false_eq,
    smul_addRingConvolution _ _ _ (hex hg hkg), smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- **The middle pieces alone**: `∑_{k ≥ 1} f^{⋆k} v ≤ (1 - p) ^ (-2 d) F v`. -/
theorem tsum_convPow_renewalStep_le (v : Site d) :
    (Summable fun k => convPow (renewalStep p t true) (k + 1) v) ∧
      ∑' k, convPow (renewalStep p t true) (k + 1) v ≤
        ((1 - p : ℝ) ^ (2 * d))⁻¹ * tilted t ((tiltHeight t).reach p false) v := by
  have hp1 := lt_one_of_invCorrLength_pos hl
  have hf := (summable_renewalStep_of_tilt hl hx ht true).norm
  have hP := (summable_tilted_direct hl hx ht true).norm
  have h := hasSum_convPow_conv (r := (tiltHeight t).toAddMonoidHom)
    (H := tilted t ((tiltHeight t).reach p true)) hf hP
    (fun v hv => renewalStep_true_eq_zero p t hv) (fun v hv => tilted_direct_eq_zero p t true hv)
    (fun v hv => by simp [tilted, Height.reach_eq_zero _ p true (show tiltHeight t v ≤ 0 from hv)])
    (funext fun v => tilted_reach_eq hp1 t true v) v
  have hle (k : ℕ) := convPow_succ_le hf hP (renewalStep_nonneg p t true)
    (renewalStep_le_mul_tilted_direct p t true) k v
  have hnn (k : ℕ) (v : Site d) : 0 ≤ convPow (renewalStep p t true) (k + 1) v := by
    induction k generalizing v with
    | zero =>
      rw [convPow_succ, convPow_zero, addRingConvolution_single]
      exact renewalStep_nonneg p t true v
    | succ k ih =>
      rw [convPow_succ, addRingConvolution_eq_tsum_sub]
      exact tsum_nonneg fun z => mul_nonneg (renewalStep_nonneg p t true z) (ih _)
  have hs := (h.summable.mul_left (((1 - p : ℝ) ^ (2 * d))⁻¹)).of_nonneg_of_le (hnn · v) hle
  refine ⟨hs, (hs.tsum_le_tsum hle (h.summable.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, h.tsum_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
    (inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _))
  exact ENNReal.toReal_mono (Height.reach_ne_top _ p false v)
    (Height.reach_le_reach_false _ p true v)

end Subcritical

/-! ### The renewal structure along the first axis -/

section Axis

/-- On the first axis a site of a finite set is clean if it is the only one on its level. -/
theorem isClean_axisTilt_iff (hl : 0 < invCorrLength (m + 1) p) {S : Finset (Site (m + 1))}
    {z : Site (m + 1)} : (tiltHeight (axisTilt m p)).IsClean S z ↔
      z ∈ S ∧ ∀ y ∈ S, y 0 = z 0 → y = z := by
  refine and_congr_right fun _ => forall₂_congr fun y _ => imp_congr_left ?_
  rw [tiltHeight_axisTilt hl, tiltHeight_axisTilt hl, ← sub_eq_zero (a := y 0),
    ← Int.abs_lt_one_iff]
  exact_mod_cast Iff.rfl

variable (hp : 0 < p) (hpc : p < criticalBias (m + 1))

include hp hpc

/-- **The renewal structure of a cluster**, part (a): for `0 < p < p_c` and every site `v` of
positive level `e ^ (λ v₁) τ_p(0, v) = D v + ∑ₖ (g ⋆ f^{⋆k} ⋆ g) v`. -/
theorem exp_mul_twoPoint_eq_add_tsum {v : Site (m + 1)} (hv : 0 < v 0) :
    Real.exp (invCorrLength (m + 1) p * v 0) * twoPoint p 0 v =
      tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p false) v +
        ∑' k, (endPiece p (axisTilt m p) ⋆ᵣ₊
          (convPow (renewalStep p (axisTilt m p) true) k ⋆ᵣ₊ endPiece p (axisTilt m p))) v := by
  have hl := invCorrLength_pos m.succ_pos hp hpc
  have hfin : law (m + 1) p {ω | (cluster ω (0 : Site (m + 1))).Infinite} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (percProb_eq_zero_of_lt hpc)
  have hpos : 0 < tiltHeight (axisTilt m p) v := by
    rw [tiltHeight_axisTilt hl]
    exact_mod_cast hv
  rw [(hasSum_endPiece_conv hl (step_ne_zero 0) (isSupportingTilt_axisTilt m p) v).tsum_eq,
    add_sub_cancel, tilted, Height.reach_false_of_pos _ hpos, clusterMass_mem_clusterSites hfin,
    ENNReal.toReal_ofReal (twoPoint_nonneg _ _ _), sum_axisTilt]

/-- **The renewal structure of a cluster**, part (b): for `0 < p < p_c` the pieces are short, the
sum of `e ^ (c ‖v‖) (D v + g v + f v)` over all sites is finite for some `c > 0`. -/
theorem exists_summable_exp_mul_pieces : ∃ c : ℝ, 0 < c ∧ Summable fun v : Site (m + 1) =>
    Real.exp (c * supNorm v) *
      (tilted (axisTilt m p) ((tiltHeight (axisTilt m p)).direct p false) v +
        endPiece p (axisTilt m p) v + renewalStep p (axisTilt m p) true v) := by
  have hl := invCorrLength_pos m.succ_pos hp hpc
  have hs := summable_exp_mul_tilted_direct hl (step_ne_zero 0) (isSupportingTilt_axisTilt m p)
    false
  refine ⟨1 / cutLength (m + 1) p, one_div_pos.2 (cutLength_pos _ p), (hs.mul_left
    (1 + ((1 - p : ℝ) ^ (m + 1))⁻¹ + ((1 - p : ℝ) ^ (2 * (m + 1)))⁻¹)).of_nonneg_of_le
      (fun v => mul_nonneg (Real.exp_nonneg _) (add_nonneg (add_nonneg (tilted_nonneg _ _ v)
        (endPiece_nonneg p _ v)) (renewalStep_nonneg p _ true v))) fun v => ?_⟩
  rw [one_div_mul_eq_div, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  linarith [endPiece_le p (axisTilt m p) v, renewalStep_le p (axisTilt m p) true v]

/-- **The renewal structure of a cluster**, part (c): for `0 < p < p_c` the middle pieces have total
mass `1`. If the mass were smaller, the two-point function would decay faster than at the rate
`λ`; if it were larger, slower. -/
theorem tsum_renewalStep_axisTilt : ∑' v, renewalStep p (axisTilt m p) true v = 1 := by
  rw [← tsum_cons_eq fun v hv =>
    renewalStep_axis_eq_zero (invCorrLength_pos m.succ_pos hp hpc) true hv.le]
  exact tsum_renewalStep_axis hp hpc

end Axis

end Percolation.Lattice
