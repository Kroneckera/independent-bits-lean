/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.ChartCorrection

/-!
# First differences of the logarithm of a lattice kernel

Outline: `GUIDE.md` §12.14a.

Let `K` have a `KernelExpansion` with norm `ξ` and scale `E`. For a site `Y` and an arbitrary
displacement `X` with `‖X‖ ≤ ‖Y‖ / 4`,
`log (K (Y - X) / K Y) = Dξ(Y) X + O((1 + ‖X‖) ^ 2 / ‖Y‖)`.
The bound `(d + 20 * E) * (1 + ‖X‖) ^ 2 / ‖Y‖` for the error is
`KernelExpansion.abs_log_div_sub_fderiv_le`; a version with a weaker assumption on `Y` and separate
powers of `‖X‖` is `KernelExpansion.abs_log_div_sub_fderiv_le_add`.

For a unit step in a direction `eₖ` that is not the dominant one, the increments of `ξ` and of the
functions of the slope that are even in the `k`-th coordinate are of a smaller order
(`KernelExpansion.abs_norm_add_single_sub_sub_le`, `abs_comp_slope_add_single_sub_le`).
-/

@[expose] public section

open Set

namespace Percolation.Lattice

variable {d : ℕ} {v : Fin d → ℝ}

/-! ### Balls around a vector -/

/-- In the ball of radius `‖v‖ / 2` around `v` the norm is at least `‖v‖ / 2`. -/
theorem half_norm_le_of_mem_closedBall {w : Fin d → ℝ} (hw : w ∈ Metric.closedBall v (‖v‖ / 2)) :
    ‖v‖ / 2 ≤ ‖w‖ := by
  have h1 := norm_sub_norm_le v w
  rw [mem_closedBall_iff_norm, norm_sub_rev] at hw
  linarith

/-- No point of the ball of radius `‖v‖ / 2` around `v ≠ 0` is zero. -/
theorem ne_zero_of_mem_closedBall (hv : v ≠ 0) {w : Fin d → ℝ}
    (hw : w ∈ Metric.closedBall v (‖v‖ / 2)) : w ≠ 0 :=
  norm_pos_iff.1 ((half_pos (norm_pos_iff.2 hv)).trans_le (half_norm_le_of_mem_closedBall hw))

/-! ### Unit steps in one coordinate -/

/-- Setting a coordinate to zero does not increase the sup norm. -/
theorem norm_update_zero_le (v : Fin d → ℝ) (k : Fin d) :
    ‖Function.update v k 0‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun j => ?_
  by_cases hj : j = k
  · simp [hj]
  · simpa [hj] using norm_le_pi_norm v j

/-- The difference to the vector with the `k`-th coordinate set to zero. -/
theorem sub_update_zero (v : Fin d → ℝ) (k : Fin d) :
    v - Function.update v k 0 = Pi.single k (v k) := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp
  · simp [hj]

/-- The increment over a unit interval of a function `φ` with `φ' 0 = 0` and
`|φ'' t - φ'' 0| ≤ M * |t|`. -/
private theorem abs_increment_sub_le {φ φ' φ'' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t, HasDerivAt φ (φ' t) t) (h2 : ∀ t, HasDerivAt φ' (φ'' t) t) (h0 : φ' 0 = 0)
    (hM : ∀ t, |φ'' t - φ'' 0| ≤ M * |t|) (a : ℝ) :
    |φ (a + 1) - φ a - φ'' 0 * (a + 1 / 2)| ≤ M * (1 + |a|) ^ 2 := by
  have hM0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hM 1)
  have h3 : ∀ t, |φ' t - φ'' 0 * t| ≤ M * |t| * |t| := fun t => by
    have h4 := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => φ' s - φ'' 0 * s) (f' := fun s => φ'' s - φ'' 0) (C := M * |t|)
      (fun s _ => ((h2 s).sub
        (by simpa using (hasDerivAt_id s).const_mul (φ'' 0))).hasDerivWithinAt)
      (fun s hs => (hM s).trans (mul_le_mul_of_nonneg_left (by simpa using hs) hM0))
      (Metric.mem_closedBall_self (abs_nonneg t)) (by simp : t ∈ Metric.closedBall 0 |t|)
    simpa [h0] using h4
  have h5 := (convex_Icc a (a + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ s - φ'' 0 / 2 * s ^ 2) (f' := fun s => φ' s - φ'' 0 / 2 * (2 * s))
    (C := M * (1 + |a|) ^ 2)
    (fun s _ => ((h1 s).sub
      (by simpa using (hasDerivAt_pow 2 s).const_mul (φ'' 0 / 2))).hasDerivWithinAt)
    (fun s hs => by
      have hs1 : |s| ≤ 1 + |a| :=
        abs_le.2 ⟨by linarith [neg_abs_le a, hs.1], by linarith [le_abs_self a, hs.2]⟩
      have h6 := h3 s
      rw [Real.norm_eq_abs, show φ'' 0 / 2 * (2 * s) = φ'' 0 * s by ring]
      refine h6.trans ?_
      rw [mul_assoc, ← sq]
      gcongr)
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  rw [add_sub_cancel_left, norm_one, mul_one] at h5
  refine (congrArg abs ?_).trans_le h5
  ring

/-- The partial derivative in the direction `eₖ` of a function that is even in the `k`-th
coordinate is at most `C * |x k|` at a point `x` of norm at most `2`. -/
private theorem abs_fderiv_single_le_of_even {g : (Fin d → ℝ) → ℝ} {C : ℝ} {k : Fin d}
    (hg : ContDiffOn ℝ 2 g {u : Fin d → ℝ | ‖u‖ < 5 / 2})
    (hC : ∀ u : Fin d → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g u‖ ≤ C)
    (heven : ∀ u, g (Function.update u k (-u k)) = g u) {x : Fin d → ℝ} (hx : ‖x‖ ≤ 2) :
    |fderiv ℝ g x (Pi.single k 1)| ≤ C * |x k| := by
  have h1 := (convex_closedBall (0 : Fin d → ℝ) 2).norm_fderiv_sub_le (f := g)
    (fun z hz => hg.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds
      ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))))
    (fun z hz => hC z (mem_closedBall_zero_iff.1 hz) 2 le_rfl)
    (mem_closedBall_zero_iff.2 ((norm_update_zero_le x k).trans hx)) (mem_closedBall_zero_iff.2 hx)
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ h1 (Pi.single k 1)
  rwa [sub_apply, fderiv_single_eq_zero_of_even heven (Function.update_self k 0 x), sub_zero,
    sub_update_zero, Pi.norm_single, Pi.norm_single, norm_one, mul_one] at h2

/-- A function of the slope that is even in the `k`-th coordinate changes by at most
`C * (1 + |v k|) / (v i) ^ 2` in a unit step in the direction `eₖ`. -/
theorem abs_comp_slope_add_single_sub_le {g : (Fin d → ℝ) → ℝ} {C : ℝ} {v : Fin d → ℝ} {i k : Fin d}
    (hik : i ≠ k) (hg : ContDiffOn ℝ 2 g {u : Fin d → ℝ | ‖u‖ < 5 / 2})
    (hC : ∀ u : Fin d → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g u‖ ≤ C)
    (heven : ∀ u, g (Function.update u k (-u k)) = g u) (hi : 1 ≤ v i) (hv : ‖v‖ ≤ v i) :
    |(g fun j => (v + Pi.single k 1 : Fin d → ℝ) j / (v + Pi.single k 1 : Fin d → ℝ) i) -
        g fun j => v j / v i| ≤
      C * (1 + |v k|) / v i ^ 2 := by
  have hm0 : 0 < v i := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp) 2 le_rfl)
  have hcd : ∀ y : Fin d → ℝ, ‖y‖ < 5 / 2 → ContDiffAt ℝ 2 g y := fun y hy =>
    hg.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hy)
  have hvi : (v + Pi.single k 1 : Fin d → ℝ) i = v i := by
    simp [Ne.symm hik]
  have hslope : (fun j => (v + Pi.single k 1 : Fin d → ℝ) j / (v + Pi.single k 1 : Fin d → ℝ) i) =
      (fun j => v j / v i) + (1 / v i) • (Pi.single k 1 : Fin d → ℝ) := by
    funext j
    rw [hvi]
    by_cases hj : j = k
    · subst hj
      simp
      ring
    · simp [hj]
  rw [hslope]
  set q : Fin d → ℝ := fun j => v j / v i with hq_def
  have hq : ‖q‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have h1 := norm_le_pi_norm v j
    rw [Real.norm_eq_abs] at h1
    rw [hq_def, Real.norm_eq_abs, abs_div, abs_of_pos hm0, div_le_one hm0]
    linarith
  have hpt : ∀ x ∈ Icc (0 : ℝ) (1 / v i), ‖q + x • (Pi.single k 1 : Fin d → ℝ)‖ ≤ 2 := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans ((div_le_one hm0).2 hi)
    calc ‖q + x • (Pi.single k 1 : Fin d → ℝ)‖ ≤ ‖q‖ + ‖x • (Pi.single k 1 : Fin d → ℝ)‖ :=
          norm_add_le _ _
      _ = ‖q‖ + |x| := by rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      _ ≤ 2 := by rw [abs_of_nonneg hx.1]; linarith
  have hpart : ∀ x ∈ Icc (0 : ℝ) (1 / v i),
      |fderiv ℝ g (q + x • (Pi.single k 1 : Fin d → ℝ)) (Pi.single k 1)| ≤
        C * (1 + |v k|) / v i := by
    intro x hx
    have h1 := abs_fderiv_single_le_of_even hg hC heven (hpt x hx)
    have hk : (q + x • (Pi.single k 1 : Fin d → ℝ)) k = v k / v i + x := by
      simp [hq_def]
    have h2 : |(q + x • (Pi.single k 1 : Fin d → ℝ)) k| ≤ (1 + |v k|) / v i := by
      rw [hk]
      have ha : |v k / v i| = |v k| / v i := by rw [abs_div, abs_of_pos hm0]
      have hb : |x| ≤ 1 / v i := by rw [abs_of_nonneg hx.1]; exact hx.2
      calc |v k / v i + x| ≤ |v k / v i| + |x| := abs_add_le _ _
        _ ≤ |v k| / v i + 1 / v i := by rw [ha]; linarith
        _ = (1 + |v k|) / v i := by ring
    calc _ ≤ C * |(q + x • (Pi.single k 1 : Fin d → ℝ)) k| := h1
      _ ≤ C * ((1 + |v k|) / v i) := mul_le_mul_of_nonneg_left h2 hC0
      _ = C * (1 + |v k|) / v i := by ring
  have hdiff : ∀ x ∈ Icc (0 : ℝ) (1 / v i),
      HasDerivWithinAt (fun x : ℝ => g (q + x • (Pi.single k 1 : Fin d → ℝ)))
        (fderiv ℝ g (q + x • (Pi.single k 1 : Fin d → ℝ)) (Pi.single k 1)) (Icc 0 (1 / v i)) x :=
    fun x hx => (((hcd _ (lt_of_le_of_lt (hpt x hx) (by norm_num))).differentiableAt
      (by norm_num)).hasDerivAt_add_smul).hasDerivWithinAt
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun x : ℝ => fderiv ℝ g (q + x • (Pi.single k 1 : Fin d → ℝ)) (Pi.single k 1))
    (C := C * (1 + |v k|) / v i) hdiff
    (fun x hx => by rw [Real.norm_eq_abs]; exact hpart x (Ico_subset_Icc_self hx))
    (1 / v i) ⟨by positivity, le_rfl⟩
  simp only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt.trans_eq (by ring)

namespace KernelExpansion

variable {K : Site d → ℝ} (E : KernelExpansion d K)

/-! ### The norm near a point -/

/-- The Hessian of the norm in the ball of radius `‖v‖ / 2` around `v`. -/
theorem norm_hessian_le_of_mem_closedBall (hv : v ≠ 0) {w : Fin d → ℝ}
    (hw : w ∈ Metric.closedBall v (‖v‖ / 2)) :
    ‖iteratedFDeriv ℝ 2 E.norm w‖ ≤ 2 * E.scale / ‖v‖ := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := half_norm_le_of_mem_closedBall hw
  refine (E.norm_hessian_le (ne_zero_of_mem_closedBall hv hw)).trans ?_
  rw [div_le_div_iff₀ (by linarith) hvn]
  nlinarith [E.scale_pos]

/-- The third derivative of the norm in the ball of radius `‖v‖ / 2` around `v`. -/
theorem norm_thirdDeriv_le_of_mem_closedBall (hv : v ≠ 0) {w : Fin d → ℝ}
    (hw : w ∈ Metric.closedBall v (‖v‖ / 2)) :
    ‖iteratedFDeriv ℝ 3 E.norm w‖ ≤ 4 * E.scale / ‖v‖ ^ 2 := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := half_norm_le_of_mem_closedBall hw
  have h2 : ‖v‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith
  refine (E.norm_thirdDeriv_le (ne_zero_of_mem_closedBall hv hw)).trans ?_
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 E.scale_pos.le]

/-- The gradient of the norm is Lipschitz near `v`, with constant `2 * E / ‖v‖`. -/
theorem norm_fderiv_norm_sub_le (hv : v ≠ 0) {w : Fin d → ℝ} (hw : ‖w - v‖ ≤ ‖v‖ / 2) :
    ‖fderiv ℝ E.norm w - fderiv ℝ E.norm v‖ ≤ 2 * E.scale / ‖v‖ * ‖w - v‖ :=
  (convex_closedBall v (‖v‖ / 2)).norm_fderiv_sub_le
    (fun z hz => (E.norm_contDiffAt (ne_zero_of_mem_closedBall hv hz)).of_le (by norm_num))
    (fun z hz => E.norm_hessian_le_of_mem_closedBall hv hz)
    (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_iff_norm.2 hw)

/-- The Hessian of the norm is Lipschitz near `v`, with constant `4 * E / ‖v‖ ^ 2`. -/
theorem norm_hessian_sub_le (hv : v ≠ 0) {w : Fin d → ℝ} (hw : ‖w - v‖ ≤ ‖v‖ / 2) :
    ‖iteratedFDeriv ℝ 2 E.norm w - iteratedFDeriv ℝ 2 E.norm v‖ ≤
      4 * E.scale / ‖v‖ ^ 2 * ‖w - v‖ :=
  (convex_closedBall v (‖v‖ / 2)).norm_iteratedFDeriv_sub_le (k := 2)
    (fun z hz => E.norm_contDiffAt (ne_zero_of_mem_closedBall hv hz))
    (fun z hz => E.norm_thirdDeriv_le_of_mem_closedBall hv hz)
    (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_iff_norm.2 hw)

/-- The values of the Hessian of the norm near `v`. -/
theorem abs_hessian_sub_le (hv : v ≠ 0) {w : Fin d → ℝ} (hw : ‖w - v‖ ≤ ‖v‖ / 2)
    (a b : Fin d → ℝ) :
    |iteratedFDeriv ℝ 2 E.norm w ![a, b] - iteratedFDeriv ℝ 2 E.norm v ![a, b]| ≤
      4 * E.scale / ‖v‖ ^ 2 * ‖w - v‖ * ‖a‖ * ‖b‖ := by
  simpa [Fin.prod_univ_two, mul_assoc] using
    (iteratedFDeriv ℝ 2 E.norm w - iteratedFDeriv ℝ 2 E.norm v).le_of_opNorm_le
      (E.norm_hessian_sub_le hv hw) ![a, b]

/-- The first-order Taylor formula for the norm:
`|ξ(v + h) - ξ(v) - Dξ(v) h| ≤ E * ‖h‖ ^ 2 / ‖v‖` for `‖h‖ ≤ ‖v‖ / 2`. -/
theorem abs_norm_add_sub_sub_fderiv_le (hv : v ≠ 0) {h : Fin d → ℝ} (hh : ‖h‖ ≤ ‖v‖ / 2) :
    |E.norm (v + h) - E.norm v - fderiv ℝ E.norm v h| ≤ E.scale * ‖h‖ ^ 2 / ‖v‖ := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, v + t • h ∈ Metric.closedBall v (‖v‖ / 2) := fun t ht => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh
  refine (norm_sub_sub_fderiv_le (f := E.norm) (M := 2 * E.scale / ‖v‖)
    (fun t ht => (E.norm_contDiffAt (ne_zero_of_mem_closedBall hv (hmem t ht))).of_le (by norm_num))
    fun t ht => E.norm_hessian_le_of_mem_closedBall hv (hmem t ht)).trans_eq (by ring)

/-! ### Transverse unit steps of the norm -/

/-- The norm along a transverse unit step: if `v i = ‖v‖` is the largest coordinate and `i ≠ k`,
then `ξ(v + eₖ) - ξ(v)` is `∂ₖ²ξ(v') * (v k + 1 / 2)` up to `E * (1 + |v k|) ^ 2 / ‖v‖ ^ 2`, where
`v'` is `v` with the `k`-th coordinate set to zero. -/
theorem abs_norm_add_single_sub_sub_le {v : Fin d → ℝ} {i k : Fin d} (hik : i ≠ k)
    (hi : v i = ‖v‖) (hv : v ≠ 0) :
    |E.norm (v + Pi.single k 1) - E.norm v -
        iteratedFDeriv ℝ 2 E.norm (Function.update v k 0) ![Pi.single k 1, Pi.single k 1] *
          (v k + 1 / 2)| ≤
      E.scale * (1 + |v k|) ^ 2 / ‖v‖ ^ 2 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set e : Fin d → ℝ := Pi.single k 1 with he
  set u : Fin d → ℝ := Function.update v k 0 with hu
  have he1 : ‖e‖ = 1 := by rw [he, Pi.norm_single, norm_one]
  have hvu : v = u + v k • e := by
    rw [← sub_eq_iff_eq_add', hu, sub_update_zero, he, ← Pi.single_smul, smul_eq_mul, mul_one]
  -- The hyperplane `w i = ‖v‖` contains the line; there the third derivative is bounded.
  have hS : Convex ℝ {w : Fin d → ℝ | w i = ‖v‖} :=
    (convex_singleton ‖v‖).is_linear_preimage (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).isLinear
  have hSn : ∀ w ∈ {w : Fin d → ℝ | w i = ‖v‖}, ‖v‖ ≤ ‖w‖ := fun w (hw : w i = ‖v‖) =>
    hw ▸ (le_abs_self _).trans (norm_le_pi_norm w i)
  have hS0 : ∀ w ∈ {w : Fin d → ℝ | w i = ‖v‖}, w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (hn.trans_le (hSn w hw))
  have hmem : ∀ t : ℝ, u + t • e ∈ {w : Fin d → ℝ | w i = ‖v‖} := fun t => by
    simp [hu, he, hik, hi]
  have h1 := abs_increment_sub_le (M := E.scale / ‖v‖ ^ 2)
    (fun t => (E.norm_differentiableAt (hS0 _ (hmem t))).hasDerivAt_add_smul)
    (fun t => ((E.norm_contDiffAt (hS0 _ (hmem t))).of_le
      (by norm_num)).hasDerivAt_fderiv_add_smul e)
    (by
      rw [zero_smul, add_zero]
      exact E.fderiv_norm_single_eq_zero (Function.update_self k 0 v))
    (fun t => by
      have h2 := hS.norm_iteratedFDeriv_sub_le (k := 2) (fun w hw => E.norm_contDiffAt (hS0 w hw))
        (fun w hw => (E.norm_thirdDeriv_le (hS0 w hw)).trans
          (div_le_div_of_nonneg_left E.scale_pos.le (pow_pos hn 2)
            (pow_le_pow_left₀ hn.le (hSn w hw) 2))) (hmem 0) (hmem t)
      rw [zero_smul, add_zero, add_sub_cancel_left, norm_smul, he1, mul_one] at h2
      have h3 := ContinuousMultilinearMap.le_of_opNorm_le h2 ![e, e]
      rw [zero_smul, add_zero]
      simpa [Fin.prod_univ_two, he1] using h3) (v k)
  rw [zero_smul, add_zero, ← hvu, add_smul, one_smul, ← add_assoc, ← hvu] at h1
  exact h1.trans_eq (by ring)

/-! ### The first difference -/

/-- The increment of the correction inside a chart cone. -/
theorem abs_chartCorr_add_sub_le {i : Fin d} {n : ℝ} (hn : 2 ≤ n) {h : Fin d → ℝ}
    (hv : v ∈ chartCone i n) (hvh : v + h ∈ chartCone i n) :
    |E.chartCorr i (v + h) - E.chartCorr i v| ≤ (d + 10 * E.scale) * ‖h‖ / n := by
  have h1 := (convex_chartCone i n).norm_sub_le_of_norm_iteratedFDeriv_one_le
    (fun z hz => (E.contDiffAt_chartCorr_of_mem (by linarith) hz).of_le (by norm_num))
    (fun z hz => E.norm_iteratedFDeriv_one_chartCorr_le_of_mem hn hz) hv hvh
  rw [add_sub_cancel_left] at h1
  exact h1.trans_eq (by ring)

/-- The first difference for a site with a positive dominant coordinate. -/
private theorem abs_log_sub_log_add_fderiv_le_of_apply_eq {i : Fin d} {Y X : Site d}
    (hi : siteVec Y i = ‖siteVec Y‖) (hY : 2 * E.scale ≤ supNorm Y)
    (hX : (supNorm X : ℝ) ≤ supNorm Y / 4) :
    |Real.log (K (Y + X)) - Real.log (K Y) + fderiv ℝ E.norm (siteVec Y) (siteVec X)| ≤
      (4 * E.scale + (d + 10 * E.scale) * supNorm X + E.scale * supNorm X ^ 2) / supNorm Y := by
  have hE := E.one_le_scale
  have hn2 : (2 : ℝ) ≤ supNorm Y := by linarith
  have hYn : ‖siteVec Y‖ = supNorm Y := norm_siteVec Y
  have hXn : ‖siteVec X‖ = supNorm X := norm_siteVec X
  have hY0 : siteVec Y ≠ 0 := norm_pos_iff.1 (by rw [hYn]; linarith)
  have hmem := add_mem_chartCone hi (h := 0) (by rw [norm_zero]; positivity)
  have hmem' := add_mem_chartCone hi (h := siteVec X) (by rwa [hXn, hYn])
  rw [add_zero, hYn] at hmem
  rw [hYn] at hmem'
  have h1 := E.abs_log_add_norm_sub_chartCorr_le_of_mem hY hmem
  have h2 := E.abs_log_add_norm_sub_chartCorr_le_of_mem hY (siteVec_add Y X ▸ hmem')
  have h3 := E.abs_norm_add_sub_sub_fderiv_le hY0 (h := siteVec X) (by rw [hXn, hYn]; linarith)
  have h4 := E.abs_chartCorr_add_sub_le hn2 hmem hmem'
  rw [siteVec_add] at h2
  rw [hYn, hXn] at h3
  rw [hXn] at h4
  have h5 : 2 * E.scale / (supNorm Y : ℝ) ^ 2 ≤ 2 * E.scale / supNorm Y :=
    div_le_div_of_nonneg_left (by linarith) (by linarith)
      (le_self_pow₀ (by linarith) two_ne_zero)
  have h6 : (4 * E.scale + (d + 10 * E.scale) * supNorm X + E.scale * supNorm X ^ 2) /
      supNorm Y = 2 * (2 * E.scale / supNorm Y) + (d + 10 * E.scale) * supNorm X / supNorm Y +
        E.scale * supNorm X ^ 2 / supNorm Y := by ring
  rw [h6]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5]
  · linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5]

/-- **First difference of the logarithm of the kernel**, additive form: for `‖X‖ ≤ ‖Y‖ / 4`,
`log (K (Y + X)) - log (K Y) = -Dξ(Y) X + O((1 + ‖X‖) ^ 2 / ‖Y‖)`. -/
theorem abs_log_sub_log_add_fderiv_le {Y X : Site d} (hY : 2 * E.scale ≤ supNorm Y)
    (hX : (supNorm X : ℝ) ≤ supNorm Y / 4) :
    |Real.log (K (Y + X)) - Real.log (K Y) + fderiv ℝ E.norm (siteVec Y) (siteVec X)| ≤
      (4 * E.scale + (d + 10 * E.scale) * supNorm X + E.scale * supNorm X ^ 2) / supNorm Y := by
  obtain ⟨i, hi | hi⟩ := exists_siteVec_apply_eq_norm (x := Y)
    (Nat.cast_pos.1 (lt_of_lt_of_le (by linarith [E.scale_pos]) hY))
  · exact E.abs_log_sub_log_add_fderiv_le_of_apply_eq hi hY hX
  · have h1 := E.abs_log_sub_log_add_fderiv_le_of_apply_eq hi (X := -X) (by rwa [supNorm_neg])
      (by rwa [supNorm_neg, supNorm_neg])
    rwa [← neg_add, E.kernel_neg, E.kernel_neg, siteVec_neg, siteVec_neg, E.fderiv_norm_neg,
      neg_apply, map_neg, neg_neg, supNorm_neg, supNorm_neg] at h1

/-- The first difference with separate powers of the displacement. -/
theorem abs_log_div_sub_fderiv_le_add {Y X : Site d} (hY : 2 * E.scale ≤ supNorm Y)
    (hX : (supNorm X : ℝ) ≤ supNorm Y / 4) :
    |Real.log (K (Y - X) / K Y) - fderiv ℝ E.norm (siteVec Y) (siteVec X)| ≤
      (4 * E.scale + (d + 10 * E.scale) * supNorm X + E.scale * supNorm X ^ 2) / supNorm Y := by
  have h1 := E.abs_log_sub_log_add_fderiv_le hY (X := -X) (by rwa [supNorm_neg])
  rwa [← sub_eq_add_neg, siteVec_neg, map_neg, ← sub_eq_add_neg, supNorm_neg,
    ← Real.log_div (E.pos _).ne' (E.pos _).ne'] at h1

/-- **First difference of the logarithm of the kernel.** For sites `Y` and `X` with
`10 * E ≤ ‖Y‖` and `‖X‖ ≤ ‖Y‖ / 4`,
`|log (K (Y - X) / K Y) - Dξ(Y) X| ≤ (d + 20 * E) * (1 + ‖X‖) ^ 2 / ‖Y‖`. -/
theorem abs_log_div_sub_fderiv_le {Y X : Site d} (hY : 10 * E.scale ≤ supNorm Y)
    (hX : (supNorm X : ℝ) ≤ supNorm Y / 4) :
    |Real.log (K (Y - X) / K Y) - fderiv ℝ E.norm (siteVec Y) (siteVec X)| ≤
      (d + 20 * E.scale) * (1 + supNorm X) ^ 2 / supNorm Y := by
  have hE := E.scale_pos
  refine (E.abs_log_div_sub_fderiv_le_add (by linarith) hX).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hx : (0 : ℝ) ≤ supNorm X := Nat.cast_nonneg _
  have hdx : 0 ≤ (d : ℝ) * supNorm X := by positivity
  have hdx2 : 0 ≤ (d : ℝ) * supNorm X ^ 2 := by positivity
  have hEx : 0 ≤ E.scale * supNorm X := by positivity
  have hEx2 : 0 ≤ E.scale * supNorm X ^ 2 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  calc 4 * E.scale + (d + 10 * E.scale) * supNorm X + E.scale * supNorm X ^ 2
      ≤ 4 * E.scale + (d + 10 * E.scale) * supNorm X + E.scale * supNorm X ^ 2 +
          (d + 16 * E.scale + d * supNorm X + 30 * (E.scale * supNorm X) + d * supNorm X ^ 2 +
            19 * (E.scale * supNorm X ^ 2)) := le_add_of_nonneg_right (by positivity)
    _ = (d + 20 * E.scale) * (1 + supNorm X) ^ 2 := by ring

end KernelExpansion

end Percolation.Lattice
