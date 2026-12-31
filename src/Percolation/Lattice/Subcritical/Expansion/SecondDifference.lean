/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.TransverseStep

/-!
# Second differences of the logarithm of a lattice kernel

Outline: `GUIDE.md` §12.14a.

Let `K` have a `KernelExpansion` with norm `ξ` and scale `E`. For a site `Y` and arbitrary
displacements `a`, `b` with `‖a‖ + ‖b‖ ≤ ‖Y‖ / 4` the mixed second difference of `log K` is
`-D²ξ(Y)[a, b] + O(‖Y‖⁻²)`, with an error that is polynomial in `‖a‖` and `‖b‖`.

* `KernelExpansion.abs_log_mixedDiff_add_hessian_le`: the additive form.
* `KernelExpansion.abs_log_crossRatio_sub_hessian_le`: the form
  `log (K (Y + v - X) / K (Y + v)) - log (K (Y - X) / K Y) = D²ξ(Y)[v, X] + …` for ratios.
* `KernelExpansion.abs_log_symmDiff_add_hessian_le`: the symmetric second difference.
* `KernelExpansion.abs_mixedDiff_div_sub_hessian_le`: the relative mixed difference
  `(K y + K (y + a - b) - K (y + a) - K (y - b)) / K y`.
* `KernelExpansion.exists_mixedDiff_step_bound`: for two unit steps the error is quadratic in the
  relative changes in the single steps.
-/

@[expose] public section

open Finset Set

namespace Percolation.Lattice.KernelExpansion

variable {d : ℕ} {K : Site d → ℝ} (E : KernelExpansion d K) {v : Fin d → ℝ}

/-! ### The norm near a point -/

/-- The second-order Taylor formula for the norm. -/
theorem abs_norm_add_sub_sub_fderiv_sub_hessian_le (hv : v ≠ 0) {h : Fin d → ℝ}
    (hh : ‖h‖ ≤ ‖v‖ / 2) :
    |E.norm (v + h) - E.norm v - fderiv ℝ E.norm v h - iteratedFDeriv ℝ 2 E.norm v ![h, h] / 2| ≤
      2 * E.scale / (3 * ‖v‖ ^ 2) * ‖h‖ ^ 3 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, v + t • h ∈ Metric.closedBall v (‖v‖ / 2) := fun t ht => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
  have h1 := norm_sub_sub_fderiv_sub_hessian_le (f := E.norm) (M := 4 * E.scale / ‖v‖ ^ 2)
    (fun t ht => E.norm_contDiffAt (ne_zero_of_mem_closedBall hv (hmem t ht)))
    fun t ht => E.norm_thirdDeriv_le_of_mem_closedBall hv (hmem t ht)
  rw [smul_eq_mul, inv_mul_eq_div] at h1
  exact h1.trans_eq (by ring)

/-- The mixed second difference of the norm: for `‖a‖ + ‖b‖ ≤ ‖v‖ / 2` it differs from
`D²ξ(v)[a, b]` by at most `4 * E * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖ / ‖v‖ ^ 2`. -/
theorem abs_norm_mixedDiff_sub_hessian_le (hv : v ≠ 0) {a b : Fin d → ℝ}
    (hab : ‖a‖ + ‖b‖ ≤ ‖v‖ / 2) :
    |E.norm (v + a + b) - E.norm (v + a) - E.norm (v + b) + E.norm v -
        iteratedFDeriv ℝ 2 E.norm v ![a, b]| ≤
      4 * E.scale * (‖a‖ + ‖b‖) * ‖a‖ * ‖b‖ / ‖v‖ ^ 2 := by
  have hmem : ∀ h : Fin d → ℝ, ‖h‖ ≤ ‖a‖ + ‖b‖ → v + h ∈ Metric.closedBall v (‖v‖ / 2) :=
    fun h hh => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact hh.trans hab
  refine ((convex_closedBall v (‖v‖ / 2)).norm_mixedDiff_sub_hessian_le (f := E.norm)
    (fun z hz => E.norm_contDiffAt (ne_zero_of_mem_closedBall hv hz))
    (fun z hz => E.norm_thirdDeriv_le_of_mem_closedBall hv hz)
    (Metric.mem_closedBall_self (by positivity))
    (hmem a (le_add_of_nonneg_right (norm_nonneg b)))
    (hmem b (le_add_of_nonneg_left (norm_nonneg a)))
    (add_assoc v a b ▸ hmem (a + b) (norm_add_le a b))).trans_eq (by ring)

/-! ### The mixed second difference -/

/-- The mixed second difference of the correction inside a chart cone. -/
theorem abs_chartCorr_mixedDiff_le {i : Fin d} {n : ℝ} (hn : 2 ≤ n) {a b : Fin d → ℝ}
    (hv : v ∈ chartCone i n) (ha : v + a ∈ chartCone i n) (hb : v + b ∈ chartCone i n)
    (hab : v + a + b ∈ chartCone i n) :
    |E.chartCorr i (v + a + b) - E.chartCorr i (v + a) - E.chartCorr i (v + b) + E.chartCorr i v| ≤
      (d + 66 * E.scale) * ‖a‖ * ‖b‖ / n ^ 2 :=
  ((convex_chartCone i n).norm_mixedDiff_le
    (fun z hz => E.contDiffAt_chartCorr_of_mem (by linarith) hz)
    (fun z hz => E.norm_iteratedFDeriv_two_chartCorr_le_of_mem hn hz) hv ha hb hab).trans_eq
    (by ring)

/-- The mixed second difference for a site with a positive dominant coordinate. -/
private theorem abs_log_mixedDiff_add_hessian_le_of_apply_eq {i : Fin d} {Y a b : Site d}
    (hi : siteVec Y i = ‖siteVec Y‖) (hY : 2 * E.scale ≤ supNorm Y)
    (hab : (supNorm a : ℝ) + supNorm b ≤ supNorm Y / 4) :
    |Real.log (K (Y + a + b)) - Real.log (K (Y + a)) - Real.log (K (Y + b)) + Real.log (K Y) +
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec a, siteVec b]| ≤
      (8 * E.scale + (d + 66 * E.scale) * supNorm a * supNorm b +
        4 * E.scale * (supNorm a + supNorm b) * supNorm a * supNorm b) / supNorm Y ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, (supNorm Y : ℝ) = n := ⟨_, rfl⟩
  rw [hn] at hY hab ⊢
  have hnorm : ‖siteVec Y‖ = n := by rw [norm_siteVec, hn]
  have hn2 : 2 ≤ n := by linarith [E.one_le_scale]
  have hv0 : siteVec Y ≠ 0 := fun h => by rw [h, norm_zero] at hnorm; linarith
  have hna : ‖siteVec a‖ = supNorm a := norm_siteVec a
  have hnb : ‖siteVec b‖ = supNorm b := norm_siteVec b
  have hna0 : 0 ≤ ‖siteVec a‖ := norm_nonneg _
  have hnb0 : 0 ≤ ‖siteVec b‖ := norm_nonneg _
  have hab' : ‖siteVec a‖ + ‖siteVec b‖ ≤ n / 4 := by rw [hna, hnb]; exact hab
  have hsum : ‖siteVec a + siteVec b‖ ≤ n / 4 := (norm_add_le _ _).trans hab'
  have hmemY : siteVec Y ∈ chartCone i n := by
    rw [mem_chartCone, hi, hnorm]; constructor <;> linarith
  have hmemYa : siteVec Y + siteVec a ∈ chartCone i n := by
    have h := add_mem_chartCone hi (h := siteVec a) (by rw [hnorm]; linarith)
    rwa [hnorm] at h
  have hmemYb : siteVec Y + siteVec b ∈ chartCone i n := by
    have h := add_mem_chartCone hi (h := siteVec b) (by rw [hnorm]; linarith)
    rwa [hnorm] at h
  have hmemYab : siteVec Y + siteVec a + siteVec b ∈ chartCone i n := by
    rw [add_assoc]
    have h := add_mem_chartCone hi (h := siteVec a + siteVec b) (by rw [hnorm]; linarith)
    rwa [hnorm] at h
  have hA1 := E.abs_log_add_norm_sub_chartCorr_le_of_mem (i := i) (x := Y + a + b) (n := n) hY
    (by rw [siteVec_add, siteVec_add]; exact hmemYab)
  have hA2 := E.abs_log_add_norm_sub_chartCorr_le_of_mem (i := i) (x := Y + a) (n := n) hY
    (by rw [siteVec_add]; exact hmemYa)
  have hA3 := E.abs_log_add_norm_sub_chartCorr_le_of_mem (i := i) (x := Y + b) (n := n) hY
    (by rw [siteVec_add]; exact hmemYb)
  have hA4 := E.abs_log_add_norm_sub_chartCorr_le_of_mem (i := i) (x := Y) (n := n) hY hmemY
  rw [siteVec_add, siteVec_add] at hA1
  rw [siteVec_add] at hA2 hA3
  have hH := E.abs_norm_mixedDiff_sub_hessian_le (a := siteVec a) (b := siteVec b) hv0
    (by rw [hnorm]; linarith)
  rw [hnorm, norm_siteVec, norm_siteVec] at hH
  have hP := E.abs_chartCorr_mixedDiff_le (i := i) (n := n) (a := siteVec a) (b := siteVec b)
    hn2 hmemY hmemYa hmemYb hmemYab
  rw [norm_siteVec, norm_siteVec] at hP
  obtain ⟨p1, p2⟩ := abs_le.1 hA1
  obtain ⟨p3, p4⟩ := abs_le.1 hA2
  obtain ⟨p5, p6⟩ := abs_le.1 hA3
  obtain ⟨p7, p8⟩ := abs_le.1 hA4
  obtain ⟨q1, q2⟩ := abs_le.1 hH
  obtain ⟨r1, r2⟩ := abs_le.1 hP
  have hsplit : (8 * E.scale + (d + 66 * E.scale) * (supNorm a : ℝ) * (supNorm b : ℝ) +
      4 * E.scale * ((supNorm a : ℝ) + supNorm b) * (supNorm a : ℝ) * (supNorm b : ℝ)) / n ^ 2 =
      2 * E.scale / n ^ 2 + 2 * E.scale / n ^ 2 + 2 * E.scale / n ^ 2 + 2 * E.scale / n ^ 2 +
        (d + 66 * E.scale) * (supNorm a : ℝ) * (supNorm b : ℝ) / n ^ 2 +
        4 * E.scale * ((supNorm a : ℝ) + supNorm b) * (supNorm a : ℝ) * (supNorm b : ℝ) /
          n ^ 2 := by
    ring
  rw [hsplit, abs_le]
  constructor <;> linarith

/-- **Mixed second difference of the logarithm of the kernel**, additive form: for
`‖a‖ + ‖b‖ ≤ ‖Y‖ / 4` it is `-D²ξ(Y)[a, b]` up to an error `O(‖Y‖⁻²)`. -/
theorem abs_log_mixedDiff_add_hessian_le {Y a b : Site d} (hY : 2 * E.scale ≤ supNorm Y)
    (hab : (supNorm a : ℝ) + supNorm b ≤ supNorm Y / 4) :
    |Real.log (K (Y + a + b)) - Real.log (K (Y + a)) - Real.log (K (Y + b)) + Real.log (K Y) +
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec a, siteVec b]| ≤
      (8 * E.scale + (d + 66 * E.scale) * supNorm a * supNorm b +
        4 * E.scale * (supNorm a + supNorm b) * supNorm a * supNorm b) / supNorm Y ^ 2 := by
  obtain ⟨i, hi | hi⟩ := exists_siteVec_apply_eq_norm (x := Y)
    (Nat.cast_pos.1 (lt_of_lt_of_le (by linarith [E.scale_pos]) hY))
  · exact E.abs_log_mixedDiff_add_hessian_le_of_apply_eq hi hY hab
  · have h1 := E.abs_log_mixedDiff_add_hessian_le_of_apply_eq hi (a := -a) (b := -b)
      (by rwa [supNorm_neg]) (by rwa [supNorm_neg, supNorm_neg, supNorm_neg])
    have h2 : iteratedFDeriv ℝ 2 E.norm (siteVec (-Y)) ![siteVec (-a), siteVec (-b)] =
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec a, siteVec b] := by
      rw [siteVec_neg, siteVec_neg, siteVec_neg, E.norm_hessian_neg]
      simp [iteratedFDeriv_two_apply]
    rwa [h2, ← neg_add, ← neg_add, ← neg_add, E.kernel_neg, E.kernel_neg, E.kernel_neg,
      E.kernel_neg, supNorm_neg, supNorm_neg, supNorm_neg] at h1

/-- The mixed second difference of the logarithm as a difference of logarithms of ratios, with
separate powers of the displacements. -/
theorem abs_log_crossRatio_sub_hessian_le_add {Y v X : Site d} (hY : 2 * E.scale ≤ supNorm Y)
    (hvX : (supNorm v : ℝ) + supNorm X ≤ supNorm Y / 4) :
    |(Real.log (K (Y + v - X) / K (Y + v)) - Real.log (K (Y - X) / K Y)) -
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec v, siteVec X]| ≤
      (8 * E.scale + (d + 66 * E.scale) * supNorm v * supNorm X +
        4 * E.scale * (supNorm v + supNorm X) * supNorm v * supNorm X) / supNorm Y ^ 2 := by
  have h1 := E.abs_log_mixedDiff_add_hessian_le hY (a := v) (b := -X) (by rwa [supNorm_neg])
  have h2 : iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec v, siteVec (-X)] =
      -iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec v, siteVec X] := by
    simp [iteratedFDeriv_two_apply]
  rw [h2, supNorm_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
  rw [Real.log_div (E.pos _).ne' (E.pos _).ne', Real.log_div (E.pos _).ne' (E.pos _).ne']
  refine (congrArg abs ?_).trans_le h1
  ring

/-- The polynomial bound behind the cross-ratio estimate, for nonnegative `x`, `y`. -/
private theorem crossRatio_poly_le {D x y E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    8 * E + (D + 66 * E) * x * y + 4 * E * (x + y) * x * y ≤
      (D + 120 * E) * (1 + x) ^ 2 * (1 + y) ^ 2 := by
  have h1 : 0 ≤ 1 + 2 * x + 2 * y + x ^ 2 + y ^ 2 + 3 * x * y + 2 * x ^ 2 * y + 2 * x * y ^ 2 +
      x ^ 2 * y ^ 2 := by positivity
  have h2 : 0 ≤ 112 + 240 * x + 240 * y + 120 * x ^ 2 + 120 * y ^ 2 + 414 * x * y +
      236 * x ^ 2 * y + 236 * x * y ^ 2 + 120 * x ^ 2 * y ^ 2 := by positivity
  have key : (D + 120 * E) * (1 + x) ^ 2 * (1 + y) ^ 2 -
      (8 * E + (D + 66 * E) * x * y + 4 * E * (x + y) * x * y) =
      D * (1 + 2 * x + 2 * y + x ^ 2 + y ^ 2 + 3 * x * y + 2 * x ^ 2 * y + 2 * x * y ^ 2 +
        x ^ 2 * y ^ 2) +
      E * (112 + 240 * x + 240 * y + 120 * x ^ 2 + 120 * y ^ 2 + 414 * x * y +
        236 * x ^ 2 * y + 236 * x * y ^ 2 + 120 * x ^ 2 * y ^ 2) := by ring
  have h3 := add_nonneg (mul_nonneg hD h1) (mul_nonneg hE h2)
  linarith

/-- **Mixed second difference of the logarithm of the kernel.** For sites `Y`, `v`, `X` with
`10 * E ≤ ‖Y‖` and `‖v‖ + ‖X‖ ≤ ‖Y‖ / 4`, the difference
`log (K (Y + v - X) / K (Y + v)) - log (K (Y - X) / K Y)` is `D²ξ(Y)[v, X]` up to
`(d + 120 * E) * (1 + ‖v‖) ^ 2 * (1 + ‖X‖) ^ 2 / ‖Y‖ ^ 2`. -/
theorem abs_log_crossRatio_sub_hessian_le {Y v X : Site d} (hY : 10 * E.scale ≤ supNorm Y)
    (hvX : (supNorm v : ℝ) + supNorm X ≤ supNorm Y / 4) :
    |(Real.log (K (Y + v - X) / K (Y + v)) - Real.log (K (Y - X) / K Y)) -
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec v, siteVec X]| ≤
      (d + 120 * E.scale) * (1 + supNorm v) ^ 2 * (1 + supNorm X) ^ 2 / supNorm Y ^ 2 := by
  have hE := E.scale_pos
  refine (E.abs_log_crossRatio_sub_hessian_le_add (by linarith) hvX).trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  exact crossRatio_poly_le (Nat.cast_nonneg d) hE.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The polynomial bound behind the symmetric second difference, for `L ≥ 0`. -/
private theorem symm_poly_le {D E L : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hL : 0 ≤ L) :
    8 * E + (D + 66 * E) * L ^ 2 + 8 * E * L ^ 3 ≤ (D + 40 * E) * (1 + L) ^ 3 := by
  have key : (D + 40 * E) * (1 + L) ^ 3 - (8 * E + (D + 66 * E) * L ^ 2 + 8 * E * L ^ 3) =
      D + 3 * D * L + 2 * D * L ^ 2 + D * L ^ 3 + 32 * E + 120 * E * L + 54 * E * L ^ 2 +
        32 * E * L ^ 3 := by ring
  have h : 0 ≤ D + 3 * D * L + 2 * D * L ^ 2 + D * L ^ 3 + 32 * E + 120 * E * L + 54 * E * L ^ 2 +
      32 * E * L ^ 3 := by positivity
  linarith

/-- The symmetric second difference: for `‖B‖ ≤ ‖Y‖ / 8`,
`log (K (Y + B)) + log (K (Y - B)) - 2 * log (K Y) = -D²ξ(Y)[B, B] + O((1 + ‖B‖) ^ 3 / ‖Y‖ ^ 2)`. -/
theorem abs_log_symmDiff_add_hessian_le {Y B : Site d} (hY : 2 * E.scale ≤ supNorm Y)
    (hB : (supNorm B : ℝ) ≤ supNorm Y / 8) :
    |Real.log (K (Y + B)) + Real.log (K (Y - B)) - 2 * Real.log (K Y) +
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec B, siteVec B]| ≤
      (d + 40 * E.scale) * (1 + supNorm B) ^ 3 / supNorm Y ^ 2 := by
  have h1 := E.abs_log_mixedDiff_add_hessian_le (a := B) (b := -B) hY
    (by rw [supNorm_neg]; linarith)
  have h2 : iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec B, siteVec (-B)] =
      -iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec B, siteVec B] := by
    simp [iteratedFDeriv_two_apply]
  rw [add_neg_cancel_right, show Y + -B = Y - B from (sub_eq_add_neg Y B).symm, h2,
    supNorm_neg] at h1
  have hpoly : 8 * E.scale + (d + 66 * E.scale) * (supNorm B : ℝ) * (supNorm B : ℝ) +
      4 * E.scale * ((supNorm B : ℝ) + supNorm B) * (supNorm B : ℝ) * (supNorm B : ℝ) ≤
      (d + 40 * E.scale) * (1 + supNorm B) ^ 3 := by
    have e : 8 * E.scale + (d + 66 * E.scale) * (supNorm B : ℝ) * (supNorm B : ℝ) +
        4 * E.scale * ((supNorm B : ℝ) + supNorm B) * (supNorm B : ℝ) * (supNorm B : ℝ) =
        8 * E.scale + (d + 66 * E.scale) * (supNorm B : ℝ) ^ 2 +
          8 * E.scale * (supNorm B : ℝ) ^ 3 := by ring
    rw [e]
    exact symm_poly_le (Nat.cast_nonneg d) E.scale_pos.le (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) (h1.trans (div_le_div_of_nonneg_right hpoly (sq_nonneg _)))
  rw [← abs_neg]
  congr 1
  ring

/-! ### Mixed differences of two unit steps -/

/-- An off-diagonal entry of the Hessian of the norm at `v` is at most `4 * E * |v k| / ‖v‖ ^ 2`. -/
theorem abs_hessian_single_le {v : Fin d → ℝ} (hv : v ≠ 0) {k l : Fin d} (hkl : k ≠ l)
    (hk : |v k| ≤ ‖v‖ / 2) :
    |iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single l 1]| ≤
      4 * E.scale * |v k| / ‖v‖ ^ 2 := by
  have h1 : ‖Function.update v k 0 - v‖ = |v k| := by
    rw [norm_sub_rev, sub_update_zero, Pi.norm_single, Real.norm_eq_abs]
  have h2 := E.abs_hessian_sub_le hv (w := Function.update v k 0) (h1.trans_le hk)
    (Pi.single k 1) (Pi.single l 1)
  rw [E.norm_hessian_single_eq_zero hkl (Function.update_self k 0 v), zero_sub, abs_neg, h1,
    Pi.norm_single, Pi.norm_single, norm_one] at h2
  exact h2.trans_eq (by ring)

/-- The relative mixed difference in terms of the relative changes `D₁`, `D₂` in the two steps and
of the logarithm `Δ` of the cross ratio. -/
private theorem abs_mixedDiff_sub_le {D₁ D₂ η Δ H x : ℝ} (hη : η ≤ 1 / 2) (h₁ : |D₁| ≤ η)
    (h₂ : |D₂| ≤ η) (hx : x ≤ 1 / 2) (hH : |H| ≤ x) (hΔ : |Δ - H| ≤ x ^ 2) :
    |(1 + D₁) * (1 + D₂) * (Real.exp Δ - 1) + D₁ * D₂ - H| ≤
      η ^ 2 + 10 * (η * x) + 5 * x ^ 2 := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h₁
  have hx0 : 0 ≤ x := (abs_nonneg _).trans hH
  have hx2 : x ^ 2 ≤ 1 / 2 * x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx hx0
  have h3 : |Real.exp Δ - 1 - H| ≤ 5 * x ^ 2 := by
    refine (Real.abs_exp_sub_one_sub_le hH hΔ (by linarith)).trans ?_
    have h4 : (x + x ^ 2) ^ 2 ≤ (3 / 2 * x) ^ 2 := by
      gcongr
      linarith
    linarith [mul_pow (3 / 2) x 2, sq_nonneg x]
  have h4 : |Real.exp Δ - 1| ≤ 4 * x := by
    calc |Real.exp Δ - 1| = |(Real.exp Δ - 1 - H) + H| := by rw [sub_add_cancel]
      _ ≤ 4 * x := (abs_add_le _ _).trans (by linarith)
  have h5 : |D₁ * D₂| ≤ η ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) hη0
  have h6 : |D₁ + D₂ + D₁ * D₂| ≤ 5 / 2 * η := by
    have h7 : η ^ 2 ≤ 1 / 2 * η := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hη hη0
    exact (abs_add_three _ _ _).trans (by linarith)
  have h7 : |(D₁ + D₂ + D₁ * D₂) * (Real.exp Δ - 1)| ≤ 5 / 2 * η * (4 * x) := by
    rw [abs_mul]
    exact mul_le_mul h6 h4 (abs_nonneg _) (by linarith)
  calc |(1 + D₁) * (1 + D₂) * (Real.exp Δ - 1) + D₁ * D₂ - H|
      = |D₁ * D₂ + (D₁ + D₂ + D₁ * D₂) * (Real.exp Δ - 1) + (Real.exp Δ - 1 - H)| := by
        congr 1
        ring
    _ ≤ η ^ 2 + 5 / 2 * η * (4 * x) + 5 * x ^ 2 :=
        (abs_add_three _ _ _).trans (by linarith)
    _ = η ^ 2 + 10 * (η * x) + 5 * x ^ 2 := by ring

/-- The relative mixed difference of four positive numbers in terms of their ratios. -/
private theorem mixedDiff_div_eq {a b c e : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0) :
    (a + c - b - e) / a = (1 + (b / a - 1)) * (1 + (e / a - 1)) * (c / b / (e / a) - 1) +
      (b / a - 1) * (e / a - 1) := by
  field_simp
  ring

/-- **The relative mixed difference of the kernel.** Let `a`, `b` be displacements of `y`, let `η`
bound the relative changes `|K (y + a) / K y - 1|` and `|K (y - b) / K y - 1|`, and let `A` bound
`(d + 120 * E) * (1 + ‖a‖) ^ 2 * (1 + ‖b‖) ^ 2`. Then
`(K y + K (y + a - b) - K (y + a) - K (y - b)) / K y` is `D²ξ(y)[a, b]` up to a quadratic form in
`η` and `A / ‖y‖`. -/
theorem abs_mixedDiff_div_sub_hessian_le {y a b : Site d} {η A : ℝ}
    (hA : (d + 120 * E.scale) * (1 + supNorm a) ^ 2 * (1 + supNorm b) ^ 2 ≤ A)
    (hy : 2 * A ≤ supNorm y) (hab : (supNorm a : ℝ) + supNorm b ≤ supNorm y / 4)
    (hη : η ≤ 1 / 2) (ha : |K (y + a) / K y - 1| ≤ η) (hb : |K (y - b) / K y - 1| ≤ η) :
    |(K y + K (y + a - b) - K (y + a) - K (y - b)) / K y -
        iteratedFDeriv ℝ 2 E.norm (siteVec y) ![siteVec a, siteVec b]| ≤
      η ^ 2 + 10 * (η * (A / supNorm y)) + 5 * (A / supNorm y) ^ 2 := by
  have hE := E.one_le_scale
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ha0 : (0 : ℝ) ≤ supNorm a := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ supNorm b := Nat.cast_nonneg _
  have hEA : 120 * E.scale * (1 + supNorm a) ^ 2 * (1 + supNorm b) ^ 2 ≤ A := by
    refine le_trans ?_ hA
    gcongr
    linarith
  have hEA1 : 120 * E.scale ≤ A := by
    refine le_trans ?_ hEA
    calc 120 * E.scale = 120 * E.scale * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> exact one_le_pow₀ (by linarith)
  have hn0 : (0 : ℝ) < supNorm y := by linarith
  have hy0 : siteVec y ≠ 0 := norm_pos_iff.1 (by rwa [norm_siteVec])
  have hH := norm_iteratedFDeriv_two_apply_le (E.norm_hessian_le hy0) (siteVec a) (siteVec b)
  rw [norm_siteVec, norm_siteVec, norm_siteVec, Real.norm_eq_abs] at hH
  have hH' : E.scale / supNorm y * supNorm a * supNorm b ≤ A / supNorm y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    gcongr
    refine le_trans ?_ hEA
    have h1 : (supNorm a : ℝ) ≤ (1 + supNorm a) ^ 2 :=
      (by linarith : (supNorm a : ℝ) ≤ 1 + supNorm a).trans
        (le_self_pow₀ (by linarith) two_ne_zero)
    have h2 : (supNorm b : ℝ) ≤ (1 + supNorm b) ^ 2 :=
      (by linarith : (supNorm b : ℝ) ≤ 1 + supNorm b).trans
        (le_self_pow₀ (by linarith) two_ne_zero)
    gcongr
    linarith
  have hA2 : (d + 120 * E.scale) * (1 + supNorm a) ^ 2 * (1 + supNorm b) ^ 2 / supNorm y ^ 2 ≤
      (A / supNorm y) ^ 2 := by
    rw [div_pow]
    gcongr
    exact hA.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hcross := (E.abs_log_crossRatio_sub_hessian_le (Y := y) (v := a) (X := b) (by linarith)
    hab).trans hA2
  have h1 := abs_mixedDiff_sub_le hη ha hb (by rw [div_le_iff₀ hn0]; linarith) (hH.trans hH')
    hcross
  rwa [Real.exp_sub, Real.exp_log (div_pos (E.pos _) (E.pos _)),
    Real.exp_log (div_pos (E.pos _) (E.pos _)),
    ← mixedDiff_div_eq (E.pos _).ne' (E.pos _).ne' (E.pos _).ne'] at h1

/-- The Hessian on two signed unit steps, up to the sign. -/
theorem abs_hessian_unit_smul_step (v : Fin d → ℝ) (k l : Fin d) (ε δ : ℤˣ) :
    |iteratedFDeriv ℝ 2 E.norm v ![siteVec (ε • step k), siteVec (δ • step l)]| =
      |iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single l 1]| := by
  have h1 : ∀ ε : ℤˣ, |((ε : ℤ) : ℝ)| = 1 := fun ε => by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  rw [siteVec_unit_smul_step, siteVec_unit_smul_step, E.norm_hessian_smul_smul, abs_mul, abs_mul,
    h1, h1, one_mul, one_mul]

/-- The second derivative `∂ₖ²ξ(v)` is between `1 / (2 * E * ‖v‖)` and `E / ‖v‖`, if the `k`-th
coordinate is not the dominant one. -/
theorem norm_mul_hessian_single_mem_Icc {v : Fin d → ℝ} (hv : v ≠ 0) {k : Fin d}
    (hk : |v k| < ‖v‖) :
    ‖v‖ * iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single k 1] ∈
      Icc (2 * E.scale)⁻¹ E.scale := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  constructor
  · have : Nonempty (Fin d) := ⟨k⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => |v j|
    have hi' : ‖v‖ ≤ |v i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi
    have hik : i ≠ k := by
      rintro rfl
      exact hi'.not_gt hk
    have h1 := E.norm_hessian_single_ge hv hik (hi k)
    rwa [mul_inv, ← div_eq_mul_inv, div_le_iff₀' hvn] at h1
  · have h1 := (le_abs_self _).trans (norm_iteratedFDeriv_two_apply_le (E.norm_hessian_le hv)
      (Pi.single k 1) (Pi.single k 1))
    rwa [Pi.norm_single, norm_one, mul_one, mul_one, le_div_iff₀' hvn] at h1

/-- **Mixed differences of two unit steps.** Let `a = ε eₖ`, `b = δ eₗ` be signed unit steps, and
let `η` be the larger one of the relative changes `|K (y + a) / K y - 1|` and
`|K (y - b) / K y - 1|`. If `y` is far from the origin and `η` is small, then the relative mixed
difference `(K y + K (y + a - b) - K (y + a) - K (y - b)) / K y` is `D²ξ(y)[a, b]` up to `O(η ^ 2)`.
For `k ≠ l` it is itself `O(η ^ 2)`. For `k = l` the second derivative `∂ₖ²ξ(y)` is of the exact
order `1 / ‖y‖`. -/
theorem exists_mixedDiff_step_bound (hd : 2 ≤ d) :
    ∃ C c₀ C₀ : ℝ, 2 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ ∀ (k l : Fin d) (ε δ : ℤˣ) (y : Site d),
      C ≤ supNorm y →
      let η : ℝ := max |K (y + ε • step k) / K y - 1| |K (y - δ • step l) / K y - 1|
      let h : ℝ :=
        (K y + K (y + ε • step k - δ • step l) - K (y + ε • step k) - K (y - δ • step l)) / K y
      let H : ℝ := iteratedFDeriv ℝ 2 E.norm (siteVec y)
        ![siteVec (ε • step k), siteVec (δ • step l)]
      η ≤ 1 / C →
        |h - H| ≤ C * η ^ 2 ∧ (k ≠ l → |h| ≤ C * η ^ 2) ∧
          (k = l → c₀ ≤ supNorm y * iteratedFDeriv ℝ 2 E.norm (siteVec y)
              ![Pi.single k 1, Pi.single k 1] ∧
            supNorm y * iteratedFDeriv ℝ 2 E.norm (siteVec y)
              ![Pi.single k 1, Pi.single k 1] ≤ C₀) := by
  have hE := E.one_le_scale
  have hE0 := E.scale_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 16 * (d + 120 * E.scale) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1280 * E.scale ^ 3 := ⟨_, rfl⟩
  have hAE : 1920 * E.scale ≤ A := by
    rw [hA]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hB1 : 1280 ≤ B := by
    rw [hB]
    linarith [one_le_pow₀ hE (n := 3)]
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hAB1 : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hAB : A * B ≤ (A * B) ^ 2 := le_self_pow₀ hAB1 two_ne_zero
  have hCA : A ≤ A * B := le_mul_of_one_le_right (by linarith) (by linarith)
  have hCB : B ≤ A * B := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨20 * (A * B) ^ 2, (2 * E.scale)⁻¹, E.scale, by linarith, by positivity,
    (inv_le_one_of_one_le₀ (by linarith)).trans hE, fun k l ε δ y hy => ?_⟩
  intro η h H hη
  have hn0 : (0 : ℝ) < supNorm y := by linarith
  have hyR : ‖siteVec y‖ = supNorm y := norm_siteVec y
  have hy0 : siteVec y ≠ 0 := norm_pos_iff.1 (by rwa [hyR])
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (le_max_left _ _)
  have hη2 : η ≤ 1 / (2 * B) := hη.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hthr : 640 * E.scale ^ 3 * (d + 20 * E.scale) + 1 ≤ (supNorm y : ℝ) := by
    have h1 : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ B * A := by
      rw [hB, hA]
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) d]
    linarith
  -- The change in the first step bounds `(1 + |y k|) / ‖y‖`.
  have hyk : (1 + |(y k : ℝ)|) / supNorm y ≤ B * η := by
    have h1 : _ ≤ η := (E.div_le_abs_div_sub_one hd k ε hthr).trans (le_max_left _ _)
    rw [← hB, div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hn0]
    linarith
  have hnη : 1 / (supNorm y : ℝ) ≤ B * η :=
    (div_le_div_of_nonneg_right (by linarith [abs_nonneg (y k : ℝ)]) hn0.le).trans hyk
  have hykη : |(y k : ℝ)| / supNorm y ≤ B * η :=
    (div_le_div_of_nonneg_right (by linarith) hn0.le).trans hyk
  have hyk2 : |siteVec y k| ≤ ‖siteVec y‖ / 2 := by
    have h1 : B * η ≤ 1 / 2 := by
      rw [le_div_iff₀ (by linarith)] at hη2
      linarith
    have h2 := hykη.trans h1
    rw [div_le_iff₀ hn0] at h2
    rw [hyR, siteVec_apply]
    linarith
  have hmain : |h - H| ≤ 16 * ((A * B) ^ 2 * η ^ 2) := by
    have h1 : A / (supNorm y : ℝ) ≤ A * B * η := by
      calc A / (supNorm y : ℝ) = A * (1 / supNorm y) := by ring
        _ ≤ A * (B * η) := by gcongr
        _ = A * B * η := by ring
    have h2 : η ≤ A * B * η := le_mul_of_one_le_left hη0 hAB1
    calc |h - H| ≤ η ^ 2 + 10 * (η * (A / supNorm y)) + 5 * (A / supNorm y) ^ 2 :=
          E.abs_mixedDiff_div_sub_hessian_le
            (by rw [supNorm_unit_smul_step, supNorm_unit_smul_step, hA]; norm_num; linarith)
            (by linarith)
            (by rw [supNorm_unit_smul_step, supNorm_unit_smul_step, Nat.cast_one]; linarith)
            (hη2.trans (one_div_le_one_div_of_le two_pos (by linarith))) (le_max_left _ _)
            (le_max_right _ _)
      _ ≤ (A * B * η) ^ 2 + 10 * (A * B * η * (A * B * η)) + 5 * (A * B * η) ^ 2 := by gcongr
      _ = 16 * ((A * B) ^ 2 * η ^ 2) := by ring
  have hAB0 : 0 ≤ (A * B) ^ 2 * η ^ 2 := by positivity
  refine ⟨hmain.trans (by linarith), fun hkl => ?_, fun _ => ?_⟩
  · have hHkl : |H| ≤ 4 * ((A * B) ^ 2 * η ^ 2) := by
      have h1 := E.abs_hessian_single_le hy0 hkl hyk2
      rw [← E.abs_hessian_unit_smul_step _ k l ε δ, hyR, siteVec_apply] at h1
      calc |H| ≤ 4 * E.scale * |(y k : ℝ)| / supNorm y ^ 2 := h1
        _ = 4 * (E.scale * (|(y k : ℝ)| / supNorm y * (1 / supNorm y))) := by ring
        _ ≤ 4 * (A ^ 2 * (B * η * (B * η))) := by
            have h2 : E.scale ≤ A ^ 2 :=
              (by linarith : E.scale ≤ A).trans (le_self_pow₀ (by linarith) two_ne_zero)
            gcongr
        _ = 4 * ((A * B) ^ 2 * η ^ 2) := by ring
    calc |h| = |(h - H) + H| := by rw [sub_add_cancel]
      _ ≤ |h - H| + |H| := abs_add_le _ _
      _ ≤ 20 * (A * B) ^ 2 * η ^ 2 := by linarith
  · rw [← hyR]
    exact E.norm_mul_hessian_single_mem_Icc hy0
      (hyk2.trans_lt (half_lt_self (norm_pos_iff.2 hy0)))

end Percolation.Lattice.KernelExpansion
