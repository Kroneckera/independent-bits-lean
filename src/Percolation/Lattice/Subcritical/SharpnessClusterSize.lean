/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ExponentialSum
public import Percolation.Lattice.Subcritical.CorrelationLength

/-!
# The mean cluster size

Outline: `GUIDE.md` §12.5.

`Lattice.meanClusterSize d p` is the mean size `χ(p) = E_p |C(0)| ∈ [1, ∞]` of the open cluster of
`0` in `ℤ^d`; it is the sum of the two-point function (`Lattice.meanClusterSize_eq_tsum`).

* `Lattice.meanClusterSize_lt_top_iff`: for `d ≥ 1`, `χ(p) < ∞` exactly when `p < p_c`;
  `Lattice.summable_twoPoint_iff` states this for the series of the two-point function.
* `Lattice.meanClusterSize_le`: `χ(p) ≤ (1 + 2 d / λ) ^ d` for `0 < p < p_c`, where `λ` is the
  inverse correlation length.
* `Lattice.meanClusterSize_le_div`: `χ(p) ≤ |S| / (1 - φ_p(S))` if `φ_p(S) < 1` for a finite set
  `S ∋ 0` of sites.
-/

@[expose] public section

open BernoulliCube Filter MeasureTheory Topology
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- The mean size `χ(p) = E_p |C(0)|` of the open cluster of `0`. -/
noncomputable def meanClusterSize (d : ℕ) (p : unitInterval) : ℝ≥0∞ :=
  ∫⁻ ω, (cluster ω (0 : Site d)).encard ∂law d p

/-- **The mean cluster size is the sum of the two-point function**: `χ(p) = ∑ₓ τ_p(0, x)`. -/
theorem meanClusterSize_eq_tsum (d : ℕ) (p : unitInterval) :
    meanClusterSize d p = ∑' x : Site d, ENNReal.ofReal (twoPoint p 0 x) := by
  have h : ∀ ω : Bond d → Bool, ((cluster ω (0 : Site d)).encard : ℝ≥0∞) =
      ∑' x, {ω | (network d).conn ω 0 x}.indicator 1 ω := fun ω => by
    rw [← ENNReal.tsum_set_one, tsum_subtype (cluster ω 0) fun _ => (1 : ℝ≥0∞)]
    exact tsum_congr fun x => rfl
  have hm := fun x : Site d => (network d).measurableSet_setOf_conn 0 x
  rw [meanClusterSize]
  simp only [h]
  rw [lintegral_tsum fun x => (measurable_one.indicator (hm x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_indicator_one (hm x), twoPoint_def, ofReal_measureReal (measure_ne_top _ _)]

/-- A summable two-point function has the mean cluster size as its sum. -/
theorem meanClusterSize_eq_ofReal (h : Summable (twoPoint p (0 : Site d))) :
    meanClusterSize d p = ENNReal.ofReal (∑' x : Site d, twoPoint p 0 x) := by
  rw [meanClusterSize_eq_tsum, ENNReal.ofReal_tsum_of_nonneg (twoPoint_nonneg p 0) h]

/-- The mean cluster size is finite exactly when the two-point function is summable. -/
theorem meanClusterSize_lt_top_iff_summable :
    meanClusterSize d p < ∞ ↔ Summable (twoPoint p (0 : Site d)) := by
  refine ⟨fun h => ?_, fun h => meanClusterSize_eq_ofReal h ▸ ENNReal.ofReal_lt_top⟩
  rw [meanClusterSize_eq_tsum] at h
  simpa only [ENNReal.toReal_ofReal (twoPoint_nonneg p 0 _)] using ENNReal.summable_toReal h.ne

/-- **The mean cluster size is finite exactly below the critical bias**, for the series of the
two-point function. -/
theorem summable_twoPoint_iff (hd : 0 < d) :
    Summable (twoPoint p (0 : Site d)) ↔ p < criticalBias d := by
  refine ⟨fun h => lt_of_not_ge fun hc => ?_, fun h => ?_⟩
  · -- every sphere contributes at least one
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 h 1 one_pos
    obtain ⟨L, hL⟩ := exists_subset_box s
    have hdisj : Disjoint (sphere d (L + 1)) s := Finset.disjoint_left.2 fun x hx hxs => by
      have h1 := mem_sphere.1 hx
      have h2 := mem_box.1 (hL hxs)
      omega
    have h1 := (le_abs_self _).trans_lt (hs _ hdisj)
    exact h1.not_ge ((one_le_sphereMean hd hc (L + 1)).trans (sphereMean_le_sum_twoPoint d p _))
  · obtain ⟨S, h0, h1⟩ := exists_exitMean_lt_one h
    exact Network.summable_connProb step p h0 h1

/-- **The mean cluster size is finite exactly below the critical bias**: for `d ≥ 1`, `χ(p) < ∞` if
and only if `p < p_c`. -/
theorem meanClusterSize_lt_top_iff (hd : 0 < d) : meanClusterSize d p < ∞ ↔ p < criticalBias d :=
  meanClusterSize_lt_top_iff_summable.trans (summable_twoPoint_iff hd)

/-- The mean cluster size from a finite criterion: `χ(p) ≤ |S| / (1 - φ_p(S))` if `φ_p(S) < 1` for
the finite set `S ∋ 0`. -/
theorem meanClusterSize_le_div {S : Finset (Site d)} (h0 : 0 ∈ S) (h1 : exitMean p S < 1) :
    meanClusterSize d p ≤ ENNReal.ofReal (S.card / (1 - exitMean p S)) := by
  rw [meanClusterSize_eq_ofReal (Network.summable_connProb step p h0 h1)]
  exact ENNReal.ofReal_le_ofReal (Network.tsum_connProb_le step p h0 h1)

/-! ### A bound in terms of the correlation length -/

/-- **The mean cluster size and the correlation length**: `χ(p) ≤ (1 + 2 d / λ) ^ d` for
`0 < p < p_c`, where `λ` is the inverse correlation length. -/
theorem meanClusterSize_le (hd : 0 < d) (hp : 0 < p) (h : p < criticalBias d) :
    meanClusterSize d p ≤ ENNReal.ofReal ((1 + 2 * d / invCorrLength d p) ^ d) := by
  rw [meanClusterSize_eq_tsum]
  exact (tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal
    (twoPoint_le_exp_neg_mul_supNorm p x)).trans
      (tsum_exp_neg_mul_supNorm_le d (invCorrLength_pos hd hp h))

end Percolation.Lattice
