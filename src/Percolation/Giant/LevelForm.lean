/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Merger

/-!
# The mass of the largest classes as a minimum over levels

Let `r` be a partition of a finite set with nonnegative weights `w`. For a level `s` let
`Φ_s = k s + ∑_C (w(C) - s)⁺`, the sum over the classes `C` of `r` (`Setoid.levelMass`).

* `Setoid.isLeast_levelMass_topMass`: the mass `S_k` of the `k` largest classes is the minimum of
  `Φ_s` over the levels `s ≥ 0`, and it is attained at `s = L_{k+1}`
  (`Setoid.levelMass_nthMass`).
* `Setoid.isLeast_levelMass_penalizedMass`: the penalized mass `T_{k,a}` is the minimum of `Φ_s`
  over the levels `0 ≤ s ≤ a`.

Both follow from `∑_C (w(C) - s)⁺ = max_j (S_j - s j)` and from the concavity of `j ↦ S_j`.

Source: the chapter on unique giants of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open Finset

namespace Setoid

variable {V : Type*} [Fintype V] {r : Setoid V} {w : V → ℝ} {k : ℕ} {a s : ℝ}

/-- The number `Φ_s = k s + ∑_C (w(C) - s)⁺`: `k` times the level `s`, plus the mass of the classes
that stands above the level. -/
noncomputable def levelMass (r : Setoid V) (w : V → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  k * s + r.classSum w fun m => max (m - s) 0

/-- Unfolding of `Setoid.levelMass`. -/
theorem levelMass_def (r : Setoid V) (w : V → ℝ) (k : ℕ) (s : ℝ) :
    r.levelMass w k s = k * s + r.classSum w fun m => max (m - s) 0 :=
  rfl

open Classical in
/-- The mass of the classes that meet `U` is a sum over the classes of the points of `U`. -/
theorem mass_eq_sum_image (r : Setoid V) (w : V → ℝ) (U : Finset V) :
    r.mass w U = ∑ q ∈ U.image (Quotient.mk r), ∑ v with Quotient.mk r v = q, w v := by
  rw [mass_def, ← sum_fiberwise_of_maps_to (g := Quotient.mk r) (t := U.image (Quotient.mk r))
    fun v hv => by
      obtain ⟨u, hu, huv⟩ := (mem_filter.1 hv).2
      exact mem_image.2 ⟨u, hu, Quotient.sound huv⟩]
  refine sum_congr rfl fun q hq => sum_congr ?_ fun _ _ => rfl
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hq
  ext v
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hv => ⟨u, hu, r.symm' (Quotient.exact hv)⟩

/-- Every set `U` of roots gives a lower bound: `w(K_U) - s |U| ≤ ∑_C (w(C) - s)⁺` for `s ≥ 0`. -/
theorem mass_sub_le_classSum (hs : 0 ≤ s) (U : Finset V) :
    r.mass w U - s * #U ≤ r.classSum w fun m => max (m - s) 0 := by
  classical
  have hcard : ((#(U.image (Quotient.mk r)) : ℕ) : ℝ) ≤ #U := by exact_mod_cast card_image_le
  calc r.mass w U - s * #U ≤ r.mass w U - s * #(U.image (Quotient.mk r)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hcard hs) _
    _ = ∑ q ∈ U.image (Quotient.mk r), (∑ v with Quotient.mk r v = q, w v - s) := by
        rw [mass_eq_sum_image, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm s]
    _ ≤ ∑ q ∈ U.image (Quotient.mk r), max (∑ v with Quotient.mk r v = q, w v - s) 0 :=
        sum_le_sum fun q _ => le_max_left _ _
    _ ≤ ∑ q : Quotient r, max (∑ v with Quotient.mk r v = q, w v - s) 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => le_max_right _ _
    _ = r.classSum w fun m => max (m - s) 0 := by
        rw [classSum]

/-- One root in each class of mass above `s` attains the bound of `Setoid.mass_sub_le_classSum`. -/
theorem exists_mass_sub_eq_classSum (r : Setoid V) (w : V → ℝ) (s : ℝ) :
    ∃ U : Finset V, r.mass w U - s * #U = r.classSum w fun m => max (m - s) 0 := by
  classical
  set Q : Finset (Quotient r) := {q | s < ∑ v with Quotient.mk r v = q, w v} with hQ
  have himage : (Q.image Quotient.out).image (Quotient.mk r) = Q := by
    rw [image_image]
    exact (image_congr fun q _ => Quotient.out_eq q).trans image_id
  refine ⟨Q.image Quotient.out, ?_⟩
  rw [mass_eq_sum_image, himage, card_image_of_injective _ Quotient.out_injective, mul_comm s,
    ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  calc ∑ q ∈ Q, (∑ v with Quotient.mk r v = q, w v - s)
      = ∑ q ∈ Q, max (∑ v with Quotient.mk r v = q, w v - s) 0 := sum_congr rfl fun q hq =>
        (max_eq_left (sub_nonneg.2 (mem_filter.1 hq).2.le)).symm
    _ = ∑ q : Quotient r, max (∑ v with Quotient.mk r v = q, w v - s) 0 :=
        sum_subset (subset_univ _) fun q _ hq => max_eq_right (sub_nonpos.2 (not_lt.1 fun h =>
          hq (mem_filter.2 ⟨mem_univ q, h⟩)))
    _ = r.classSum w fun m => max (m - s) 0 := by
        rw [classSum]

/-- `S_k ≤ Φ_s` for every level `s ≥ 0`. -/
theorem topMass_le_levelMass (hs : 0 ≤ s) : r.topMass w k ≤ r.levelMass w k s := by
  obtain ⟨U, hU, hUS⟩ := r.exists_mass_eq_topMass w k
  have h := mass_sub_le_classSum (r := r) (w := w) hs U
  have hk : s * #U ≤ s * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hU) hs
  rw [levelMass]
  linarith

/-- `T_{k,a} ≤ Φ_s` for the levels `0 ≤ s ≤ a`. -/
theorem penalizedMass_le_levelMass (hs : 0 ≤ s) (hsa : s ≤ a) :
    r.penalizedMass w k a ≤ r.levelMass w k s :=
  penalizedMass_le_iff.2 fun U => by
    have h := mass_sub_le_classSum (r := r) (w := w) hs U
    have h1 : s * (#U - k : ℕ) ≤ a * (#U - k : ℕ) :=
      mul_le_mul_of_nonneg_right hsa (Nat.cast_nonneg _)
    have h2 : s * #U ≤ s * ((#U - k : ℕ) + k) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_of_sub_le le_rfl) hs
    rw [levelMass]
    linarith

/-- If `s ≤ L_{k+1}`, then leaving out some of the `k` largest classes loses at least `s` for each:
`S_j - s j ≤ S_k - s k` for `j ≤ k`. -/
theorem topMass_sub_le (hw : ∀ v, 0 ≤ w v) (h : s ≤ r.nthMass w (k + 1)) {j : ℕ} (hj : j ≤ k) :
    r.topMass w j - s * j ≤ r.topMass w k - s * k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have h1 := h.trans (nthMass_succ_le hw k)
    have h2 := ih h1
    rw [nthMass_succ] at h1
    push_cast
    linarith

/-- `Φ_s ≤ T_{k,a}` at the level `s = min a L_{k+1}`. -/
theorem levelMass_min_le_penalizedMass (hw : ∀ v, 0 ≤ w v) :
    r.levelMass w k (min a (r.nthMass w (k + 1))) ≤ r.penalizedMass w k a := by
  set s := min a (r.nthMass w (k + 1))
  obtain ⟨U, hU⟩ := exists_mass_sub_eq_classSum r w s
  rw [levelMass, ← hU]
  rcases le_total #U k with h | h
  · have h1 := topMass_sub_le hw (min_le_right a (r.nthMass w (k + 1))) h
    have h2 : r.mass w U ≤ r.topMass w #U := mass_le_topMass le_rfl
    have h3 : r.topMass w k ≤ r.penalizedMass w k a := topMass_le_penalizedMass
    linarith
  · have hcast : (#U : ℝ) = (#U - k : ℕ) + k := by exact_mod_cast (Nat.sub_add_cancel h).symm
    rcases min_choice a (r.nthMass w (k + 1)) with hs | hs
    · have h1 := le_penalizedMass (r := r) (w := w) (k := k) (a := a) U
      rw [show s = a from hs, hcast]
      linarith
    · have h1 := topMass_add_le (r := r) hw k (#U - k)
      have h2 : r.mass w U ≤ r.topMass w (k + (#U - k)) := mass_le_topMass (by omega)
      have h3 : r.topMass w k ≤ r.penalizedMass w k a := topMass_le_penalizedMass
      rw [show s = r.nthMass w (k + 1) from hs, hcast]
      linarith

/-- **The minimum is attained at the next mass**: `Φ_s = S_k` at the level `s = L_{k+1}`. -/
theorem levelMass_nthMass (hw : ∀ v, 0 ≤ w v) :
    r.levelMass w k (r.nthMass w (k + 1)) = r.topMass w k := by
  refine le_antisymm ?_ (topMass_le_levelMass (nthMass_nonneg hw _))
  have h := levelMass_min_le_penalizedMass (r := r) (k := k) (a := r.nthMass w (k + 1)) hw
  rwa [min_self, penalizedMass_eq_topMass hw le_rfl] at h

/-- **The mass of the `k` largest classes is a minimum over levels**: `S_k = min_{s ≥ 0} Φ_s`. -/
theorem isLeast_levelMass_topMass (hw : ∀ v, 0 ≤ w v) :
    IsLeast (r.levelMass w k '' Set.Ici 0) (r.topMass w k) :=
  ⟨⟨_, nthMass_nonneg hw _, levelMass_nthMass hw⟩, by
    rintro _ ⟨s, hs, rfl⟩
    exact topMass_le_levelMass hs⟩

/-- **The penalized mass is a minimum over the levels up to the cap**:
`T_{k,a} = min_{0 ≤ s ≤ a} Φ_s`. -/
theorem isLeast_levelMass_penalizedMass (hw : ∀ v, 0 ≤ w v) (ha : 0 ≤ a) :
    IsLeast (r.levelMass w k '' Set.Icc 0 a) (r.penalizedMass w k a) := by
  have h0 : 0 ≤ min a (r.nthMass w (k + 1)) := le_min ha (nthMass_nonneg hw _)
  refine ⟨⟨_, ⟨h0, min_le_left _ _⟩, le_antisymm (levelMass_min_le_penalizedMass hw)
    (penalizedMass_le_levelMass h0 (min_le_left _ _))⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact penalizedMass_le_levelMass hs.1 hs.2

end Setoid
