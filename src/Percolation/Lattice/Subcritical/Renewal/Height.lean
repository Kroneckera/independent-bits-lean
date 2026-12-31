/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Percolation.Lattice.SupportingTilt
public import Percolation.Lattice.Subcritical.Renewal.ClusterWeight

/-!
# Heights, clean sites and the renewal kernels

Outline: `GUIDE.md` §12.11.

A height on `ℤ^d` is an additive function `r` to the reals that changes by at most one along a bond.
The height of a tilt `t ≠ 0` is `r(v) = t · v / ‖t‖`. A site `z` of a finite set `S` is *clean* when
no other site of `S` has a height at distance less than one from the height of `z`. An open cluster
can be cut at a clean site into two independent clusters, because no bond passes from below to above
the site without using it.

* `Lattice.Height d`: the additive functions with `|r(eᵢ)| ≤ 1`; `Height.abs_sub_le_one` (along a
  bond), `Height.abs_le_oneNorm`.
* `Lattice.tiltHeight t`: the height of a tilt; `Height.HasAxis r i σ`: the signed step `σ eᵢ` has
  the height one; `exists_hasAxis_tiltHeight`.
* `Height.IsClean r S z`, `Height.NoCut r S v` (no clean site strictly between `0` and `v`),
  `Height.Rooted r S` (all sites except `0` have height at least one), `Height.Topped r S v` (all
  sites except `v` have height at most `r v - 1`).
* The renewal kernels: `Height.reach`, `Height.direct`, `Height.segment`. With the flag `true`
  they count only rooted clusters.
* `Lattice.tilted t k`: the kernel `exp (t · v) k v` as a real function;
  `Lattice.renewalStep p t c`: the tilted segments, divided by the weight `(1 - p) ^ (2 d)` that a
  cut counts twice.
-/

@[expose] public section

open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ}

/-- A height on `ℤ^d`: an additive function to the reals that changes by at most one along a
bond. -/
structure Height (d : ℕ) extends Site d →+ ℝ where
  /-- The height changes by at most one along a bond. -/
  abs_step_le' : ∀ i, |toFun (step i)| ≤ 1

namespace Height

instance : FunLike (Height d) (Site d) ℝ where
  coe r := r.toFun
  coe_injective r r' h := by
    cases r
    cases r'
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (Height d) (Site d) ℝ where
  map_add r := r.map_add'
  map_zero r := r.map_zero'

variable (r : Height d)

/-- The height changes by at most one along a bond. -/
theorem abs_step_le (i : Fin d) : |r (step i)| ≤ 1 :=
  r.abs_step_le' i

/-- The heights of two ends of a bond differ by at most one. -/
theorem abs_sub_le_one {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : |r y - r x| ≤ 1 := by
  rw [← map_sub]
  rcases sub_eq_of_mem_members hx hy with h | h | h
  · simp [h]
  · simpa [h] using r.abs_step_le e.2
  · simpa [h] using r.abs_step_le e.2

/-- The height is at most the `ℓ¹` norm. -/
theorem abs_le_oneNorm (x : Site d) : |r x| ≤ oneNorm x := by
  have h : x = ∑ i, x i • step i := by
    ext j
    simp [step_apply]
  calc |r x| = |∑ i, (x i : ℝ) * r (step i)| := by
        conv_lhs => rw [h, map_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul])
    _ ≤ ∑ i, |(x i : ℝ) * r (step i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((x i).natAbs : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (r.abs_step_le i)
    _ = oneNorm x := by simp [oneNorm]

/-- The signed coordinate step `σ eᵢ` raises the height by exactly one. -/
def HasAxis (i : Fin d) (σ : ℤˣ) : Prop := r ((σ : ℤ) • step i) = 1

/-! ### Clean sites -/

/-- The site `z` of `S` is clean: the other sites of `S` have heights at distance at least one from
the height of `z`. -/
def IsClean (S : Finset (Site d)) (z : Site d) : Prop :=
  z ∈ S ∧ ∀ x ∈ S, |r x - r z| < 1 → x = z

/-- There is no clean site of `S` with a height strictly between `0` and the height of `v`. -/
def NoCut (S : Finset (Site d)) (v : Site d) : Prop :=
  ∀ z, r.IsClean S z → 0 < r z → ¬r z < r v

/-- All sites of `S` except `0` have height at least one. -/
def Rooted (S : Finset (Site d)) : Prop := ∀ x ∈ S, x ≠ 0 → 1 ≤ r x

/-- All sites of `S` except `v` have height at most `r v - 1`. -/
def Topped (S : Finset (Site d)) (v : Site d) : Prop := ∀ x ∈ S, x ≠ v → r x ≤ r v - 1

/-! ### The renewal kernels -/

/-- The weight of the finite clusters of `0` that contain `v`, a site of positive height; with the
flag `true` only of the rooted ones. -/
noncomputable def reach (p : unitInterval) (c : Bool) (v : Site d) : ℝ≥0∞ :=
  clusterMass p fun A => v ∈ clusterSites 0 A ∧ 0 < r v ∧ (c = true → r.Rooted (clusterSites 0 A))

/-- The weight of the clusters in `reach` that have no clean site strictly between `0` and `v`. -/
noncomputable def direct (p : unitInterval) (c : Bool) (v : Site d) : ℝ≥0∞ :=
  clusterMass p fun A => (v ∈ clusterSites 0 A ∧ 0 < r v ∧
    (c = true → r.Rooted (clusterSites 0 A))) ∧ r.NoCut (clusterSites 0 A) v

/-- The weight of the clusters in `direct` in which all sites except `v` have height at most
`r v - 1`. -/
noncomputable def segment (p : unitInterval) (c : Bool) (v : Site d) : ℝ≥0∞ :=
  clusterMass p fun A => ((v ∈ clusterSites 0 A ∧ 0 < r v ∧
    (c = true → r.Rooted (clusterSites 0 A))) ∧ r.NoCut (clusterSites 0 A) v) ∧
    r.Topped (clusterSites 0 A) v

variable (p : unitInterval) (c : Bool) (v : Site d)

/-- The clusters without a cut are among all clusters. -/
theorem direct_le_reach : r.direct p c v ≤ r.reach p c v :=
  clusterMass_mono fun _ _ h => h.1

/-- The segments are among the clusters without a cut. -/
theorem segment_le_direct : r.segment p c v ≤ r.direct p c v :=
  clusterMass_mono fun _ _ h => h.1

/-- The rooted clusters without a cut are among the clusters without a cut. -/
theorem direct_le_direct_false : r.direct p c v ≤ r.direct p false v :=
  clusterMass_mono fun _ _ h => ⟨⟨h.1.1, h.1.2.1, by simp⟩, h.2⟩

/-- The rooted clusters are among all clusters. -/
theorem reach_le_reach_false : r.reach p c v ≤ r.reach p false v :=
  clusterMass_mono fun _ _ h => ⟨h.1, h.2.1, by simp⟩

/-- The kernels are bounded by the two-point function. -/
theorem reach_le_twoPoint : r.reach p c v ≤ ENNReal.ofReal (twoPoint p 0 v) :=
  (clusterMass_mono fun _ _ h => h.1).trans (clusterMass_mem_clusterSites_le p v)

variable {v}

/-- The kernels vanish at the sites whose height is not positive. -/
theorem reach_eq_zero (hv : r v ≤ 0) : r.reach p c v = 0 := by
  have : IsEmpty {A : Finset (Bond d) | IsCluster 0 A ∧ v ∈ clusterSites 0 A ∧ 0 < r v ∧
      (c = true → r.Rooted (clusterSites 0 A))} := ⟨fun A => hv.not_gt A.property.2.2.1⟩
  exact tsum_empty

end Height

/-! ### The height of a tilt -/

/-- The height `t · v / ‖t‖` of a tilt `t`, where `‖t‖` is the sup norm. For `t = 0` it is `0`. -/
noncomputable def tiltHeight (t : Fin d → ℝ) : Height d where
  toFun v := (∑ i, t i * v i) / ‖t‖
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib, add_div]
  abs_step_le' i := by
    simpa [step_apply, abs_div] using div_le_one_of_le₀ (norm_le_pi_norm t i) (norm_nonneg t)

/-- Unfolding of `Lattice.tiltHeight`. -/
theorem tiltHeight_apply (t : Fin d → ℝ) (v : Site d) :
    tiltHeight t v = (∑ i, t i * v i) / ‖t‖ :=
  rfl

/-- The linear form of a tilt is its norm times its height. -/
theorem norm_mul_tiltHeight (t : Fin d → ℝ) (v : Site d) :
    ‖t‖ * tiltHeight t v = ∑ i, t i * v i := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [tiltHeight_apply, mul_div_cancel₀ _ (norm_ne_zero_iff.2 ht)]

/-- A signed coordinate step in the direction of a largest entry of the tilt has height one. -/
theorem exists_hasAxis_tiltHeight {t : Fin d → ℝ} (ht : t ≠ 0) :
    ∃ i σ, (tiltHeight t).HasAxis i σ := by
  have hd : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact ht (Subsingleton.elim _ _)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖t i‖) Finset.univ_nonempty
  have hnorm : ‖t‖ = |t i| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
    (norm_le_pi_norm t i)
  have hne : |t i| ≠ 0 := hnorm ▸ norm_ne_zero_iff.2 ht
  have hstep : tiltHeight t (step i) = t i / |t i| := by
    rw [tiltHeight_apply, hnorm]
    simp [step_apply]
  rcases le_or_gt 0 (t i) with h | h
  · refine ⟨i, 1, ?_⟩
    rw [abs_of_nonneg h] at hne hstep
    simp [Height.HasAxis, hstep, hne]
  · refine ⟨i, -1, ?_⟩
    rw [abs_of_neg h] at hne hstep
    simp [Height.HasAxis, hstep, neg_ne_zero.1 hne]

/-! ### Tilted kernels -/

/-- The tilted kernel `exp (t · v) k v`, as a real function. -/
noncomputable def tilted (t : Fin d → ℝ) (k : Site d → ℝ≥0∞) (v : Site d) : ℝ :=
  Real.exp (∑ i, t i * v i) * (k v).toReal

/-- The kernel of one renewal step: the tilted weight of the segments, divided by the probability
`(1 - p) ^ (2 d)` that all bonds at a site are closed. A cut site belongs to two pieces, so this
factor is counted twice when two pieces are joined. -/
noncomputable def renewalStep (p : unitInterval) (t : Fin d → ℝ) (c : Bool) (v : Site d) : ℝ :=
  ((1 - p : ℝ) ^ (2 * d))⁻¹ * tilted t ((tiltHeight t).segment p c) v

/-- Tilted kernels are nonnegative. -/
theorem tilted_nonneg (t : Fin d → ℝ) (k : Site d → ℝ≥0∞) (v : Site d) : 0 ≤ tilted t k v :=
  mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg

/-- The renewal step kernel is nonnegative. -/
theorem renewalStep_nonneg (p : unitInterval) (t : Fin d → ℝ) (c : Bool) (v : Site d) :
    0 ≤ renewalStep p t c v :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg (sub_nonneg.2 p.property.2) _)) (tilted_nonneg t _ v)

end Percolation.Lattice
