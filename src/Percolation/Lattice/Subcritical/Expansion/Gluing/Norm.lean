/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.DecayNorm
public import Percolation.Lattice.WulffShape

/-!
# The support function of the Wulff shape

Outline: `GUIDE.md` §12.5. Every admissible tilt supports the rate at the origin, and
in every real direction there is an admissible tilt attaining the decay seminorm.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {t : Fin d → ℝ}

/-- Membership in the Wulff shape is exactly the supporting condition at the origin. -/
theorem mem_wulffShape_iff_isSupportingTilt_zero :
    t ∈ wulffShape p ↔ IsSupportingTilt p 0 t :=
  ⟨fun ht => ⟨ht, by simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    decayRate_zero]⟩, IsSupportingTilt.le_decayRate⟩

/-- A tilt in the Wulff shape is dominated by the decay seminorm on all real vectors. -/
theorem abs_dot_le_decayNorm_of_mem_wulffShape (ht : t ∈ wulffShape p) (v : Fin d → ℝ) :
    |∑ i, t i * v i| ≤ decayNorm p v :=
  (mem_wulffShape_iff_isSupportingTilt_zero.mp ht).abs_sum_le_decayNorm v

/-- In every real direction the upper bound is attained by a tilt in the Wulff shape. -/
theorem exists_mem_wulffShape_dot_eq (p : unitInterval) (v : Fin d → ℝ) :
    ∃ t ∈ wulffShape p, ∑ i, t i * v i = decayNorm p v := by
  obtain ⟨t, ht, hv⟩ := (decayNorm p).exists_dotProduct_le_and_eq v
  refine ⟨t, fun y => ?_, hv⟩
  rw [← decayNorm_intCast p y]
  exact (le_abs_self _).trans (ht _)

/-- The decay seminorm is the greatest value of the linear functional on the Wulff shape. -/
theorem isGreatest_dot_wulffShape (p : unitInterval) (v : Fin d → ℝ) :
    IsGreatest ((fun t => ∑ i, t i * v i) '' wulffShape p) (decayNorm p v) := by
  obtain ⟨t, ht, he⟩ := exists_mem_wulffShape_dot_eq p v
  refine ⟨⟨t, ht, he⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (le_abs_self _).trans (abs_dot_le_decayNorm_of_mem_wulffShape hs v)

/-- The support-function definition agrees with the continuous extension from lattice sites. -/
theorem wulffDecayNorm_eq_decayNorm (p : unitInterval) :
    wulffDecayNorm (d := d) p = ⇑(decayNorm p) :=
  funext fun v => (isGreatest_dot_wulffShape p v).csSup_eq

/-- The Wulff shape is compact, including at the degenerate biases. -/
theorem isCompact_wulffShape (d : ℕ) (p : unitInterval) :
    IsCompact (wulffShape (d := d) p) := by
  have hclosed : IsClosed (wulffShape (d := d) p) := by
    simp only [wulffShape, Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le
      (by fun_prop) continuous_const
  have hsub : wulffShape (d := d) p ⊆ Metric.closedBall 0 (invCorrLength d p) := fun t ht =>
    mem_closedBall_zero_iff.2 ((mem_wulffShape_iff_isSupportingTilt_zero.1 ht).norm_le)
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub

/-- The continuous extension of the rate is continuous also at the origin. -/
theorem continuous_decayNorm {d : ℕ} (p : unitInterval) :
    Continuous (fun v : Fin d → ℝ => decayNorm p v) := by
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  have h : Tendsto (fun v : Fin d → ℝ => d * invCorrLength d p * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Fin d → ℝ)).const_mul (d * invCorrLength d p)
  exact squeeze_zero (fun v => apply_nonneg _ v) (decayNorm_le_mul_norm p) h

/-- The integer points `⌊n w⌋`, scaled by `1 / n`, converge to `w`. -/
theorem tendsto_inv_mul_floor (w : Fin d → ℝ) :
    Tendsto (fun (n : ℕ) i => (n : ℝ)⁻¹ * (⌊n * w i⌋ : ℝ)) atTop (𝓝 w) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have hlim : Tendsto (fun n : ℕ => w i - (n : ℝ)⁻¹) atTop (𝓝 (w i)) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [← div_eq_inv_mul, le_div_iff₀ hn', sub_mul, inv_mul_cancel₀ hn'.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [← div_eq_inv_mul, div_le_iff₀ hn', mul_comm]
    exact Int.floor_le _

end Percolation.Lattice
