/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Percolation.Lattice.Subcritical.Expansion.Norm.Gradient

/-!
# The logarithmic correction in a coordinate chart

Outline: `GUIDE.md` §12.14a.

On the cone of the axis `i` the logarithm of a kernel with a `KernelExpansion` is `-ξ + Φᵢ` up to
`O(n⁻²)`, where
`Φᵢ(v) = -((d - 1) / 2) log (v i) + b₀ i (v / v i) + b₁ i (v / v i) / v i`
is `KernelExpansion.chartCorr`.

* `norm_iteratedFDeriv_comp_slope_le`, `norm_iteratedFDeriv_comp_slope_div_le`: the derivatives of
  `v ↦ g (v / v i)` and `v ↦ g (v / v i) / v i` for a function `g` with bounded derivatives.
* `KernelExpansion.norm_iteratedFDeriv_one_chartCorr_le`,
  `KernelExpansion.norm_iteratedFDeriv_two_chartCorr_le`: the derivatives of `Φᵢ` of order `k` are
  `O(n⁻ᵏ)` at distance `n`.
* `KernelExpansion.abs_log_add_norm_sub_chartCorr_le`: the expansion at a site.
* `chartCone i n`: the convex neighbourhood of the sites at distance `n` with dominant coordinate
  `i`, on which all later comparisons take place.
-/

@[expose] public section

open Finset Set
open scoped Topology

namespace Percolation.Lattice

variable {d : ℕ} {i : Fin d} {v : Fin d → ℝ}

/-! ### Derivatives in the slope coordinates -/

/-- Composition with a coordinate does not increase the norm of an iterated derivative. -/
private theorem norm_iteratedFDeriv_comp_proj_le {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Ioi 0)) (hv : 0 < v i) :
    ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => f (w i)) v‖ ≤ ‖iteratedDeriv k f (v i)‖ := by
  set p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i with hp_def
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun w => by rw [one_mul]; exact norm_le_pi_norm w i)
  have hopen : IsOpen (p ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage p.continuous
  have hmem : v ∈ p ⁻¹' Ioi (0 : ℝ) := hv
  have hpv : p v ∈ Ioi (0 : ℝ) := hv
  have h1 := p.iteratedFDerivWithin_comp_right (i := k) (x := v) hf
    isOpen_Ioi.uniqueDiffOn hopen.uniqueDiffOn hpv le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hopen hmem,
    iteratedFDerivWithin_of_isOpen k isOpen_Ioi hpv] at h1
  have hcomp : (fun w : Fin d → ℝ => f (w i)) = f ∘ p := rfl
  rw [hcomp, h1]
  calc ‖(iteratedFDeriv ℝ k f (p v)).compContinuousLinearMap fun _ => p‖
      ≤ ‖iteratedFDeriv ℝ k f (p v)‖ * ∏ _ : Fin k, ‖p‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k f (p v)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hp)
    _ = ‖iteratedDeriv k f (v i)‖ := by
        rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        rfl

/-- On an open set, the within-derivative is the full derivative. -/
private theorem norm_iteratedFDerivWithin_eq_of_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hs : IsOpen s) {x : E} (hx : x ∈ s) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n f s x‖ = ‖iteratedFDeriv ℝ n f x‖ := by
  rw [iteratedFDerivWithin_of_isOpen n hs hx]

/-- The derivatives of the inverse of a coordinate. -/
theorem norm_iteratedFDeriv_inv_apply_le (hv : 0 < v i) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => (w i)⁻¹) v‖ ≤ k.factorial / v i ^ (k + 1) := by
  have hinv : ContDiffOn ℝ k (fun x : ℝ => x⁻¹) (Ioi 0) :=
    (contDiffOn_inv (𝕜 := ℝ)).mono fun x (hx : x ∈ Ioi (0:ℝ)) => (show (0:ℝ) < x from hx).ne'
  have hd : ‖iteratedDeriv k (fun x : ℝ => x⁻¹) (v i)‖ = k.factorial / v i ^ (k + 1) := by
    have hz : v i ^ (-1 - (k : ℤ)) = (v i ^ (k + 1))⁻¹ := by
      rw [show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    have hfun : (fun x : ℝ => x⁻¹) = Inv.inv := rfl
    rw [hfun, iteratedDeriv_eq_iterate, iter_deriv_inv, hz, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_inv, norm_pow, Real.norm_of_nonneg hv.le,
      Real.norm_natCast, div_eq_mul_inv]
  exact (norm_iteratedFDeriv_comp_proj_le hinv hv).trans hd.le

/-- The derivatives of the slope map `v ↦ v / v i` on the cone `‖v‖ ≤ 5 / 3 * v i`. -/
theorem norm_iteratedFDeriv_slope_le (hi : 0 < v i) (hv : ‖v‖ ≤ 5 / 3 * v i) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun (w : Fin d → ℝ) j => w j / w i) v‖ ≤ (8 / (3 * v i)) ^ k := by
  have hs : IsOpen {w : Fin d → ℝ | 0 < w i} := isOpen_lt continuous_const (continuous_apply i)
  have hvs : v ∈ {w : Fin d → ℝ | 0 < w i} := hi
  have hinv : ContDiffOn ℝ k (fun w : Fin d → ℝ => (w i)⁻¹) {w | 0 < w i} := fun w hw =>
    ((by fun_prop : ContDiffAt ℝ k (fun w : Fin d → ℝ => w i) w).inv
      (ne_of_gt hw)).contDiffWithinAt
  have h := norm_iteratedFDerivWithin_smul_le hinv contDiff_id.contDiffOn hs.uniqueDiffOn hvs
    (n := k) le_rfl
  simp only [norm_iteratedFDerivWithin_eq_of_isOpen hs hvs] at h
  have hfun : (fun (w : Fin d → ℝ) j => w j / w i) = fun w => (w i)⁻¹ • id w := by
    ext w j
    simp [div_eq_inv_mul]
  have hid : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (id : (Fin d → ℝ) → Fin d → ℝ) v‖ ≤
      if j = 0 then 5 / 3 * v i else if j = 1 then 1 else 0 := fun j hj => by
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      exact hv
    · rw [norm_iteratedFDeriv_one, fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    · have h2 : fderiv ℝ (id : (Fin d → ℝ) → Fin d → ℝ) =
          fun _ => ContinuousLinearMap.id ℝ (Fin d → ℝ) := funext fun _ => fderiv_id
      rw [← norm_iteratedFDeriv_fderiv, h2, iteratedFDeriv_succ_const]
      simp
  rw [hfun]
  refine (h.trans (sum_le_sum fun j hj => mul_le_mul (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_inv_apply_le hi j) (Nat.cast_nonneg _))
    (hid _ ((Nat.sub_le k j).trans hk2)) (norm_nonneg _) (by positivity))).trans ?_
  interval_cases k
  · refine le_of_eq ?_
    norm_num [sum_range_succ, Nat.factorial]
    field_simp
    norm_num
  · calc _ = 48 / 9 / v i ^ 2 := by
          norm_num [sum_range_succ, Nat.factorial]
          field_simp
          norm_num
      _ ≤ 64 / 9 / v i ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = (8 / (3 * v i)) ^ 2 := by
          field_simp
          norm_num

variable {g : (Fin d → ℝ) → ℝ} {C : ℝ}

/-- The norm of the slope map is at most the norm divided by the `i`-th coordinate. -/
private theorem norm_slope_le (hi : 0 < v i) :
    ‖(fun j => v j / v i : Fin d → ℝ)‖ ≤ ‖v‖ / v i := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hi.le)).2 fun j => ?_
  change ‖v j / v i‖ ≤ ‖v‖ / v i
  rw [norm_div, Real.norm_of_nonneg hi.le]
  gcongr
  exact norm_le_pi_norm v j

/-- The slope map is smooth at points with positive `i`-th coordinate. -/
private theorem contDiffAt_slope (hi : 0 < v i) :
    ContDiffAt ℝ 2 (fun w : Fin d → ℝ => fun j => w j / w i) v :=
  contDiffAt_pi.2 fun j =>
    ((contDiff_apply ℝ (fun _ : Fin d => ℝ) j).contDiffAt).div
      ((contDiff_apply ℝ (fun _ : Fin d => ℝ) i).contDiffAt) hi.ne'

/-- The cone `{w | 0 < w i ∧ ‖w‖ < 5 / 2 * w i}` is open. -/
private theorem isOpen_slopeCone (i : Fin d) :
    IsOpen {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} :=
  (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt continuous_norm (continuous_const.mul (continuous_apply i)))

/-- A function of the slope is smooth on the open cone where the slope has norm below `5 / 2`. -/
private theorem contDiffAt_comp_slope_of_lt (hg : ContDiffOn ℝ 2 g {u : Fin d → ℝ | ‖u‖ < 5 / 2})
    (hi : 0 < v i) (hv : ‖v‖ < 5 / 2 * v i) :
    ContDiffAt ℝ 2 (fun w : Fin d → ℝ => g fun j => w j / w i) v := by
  have hlt : ‖(fun j => v j / v i : Fin d → ℝ)‖ < 5 / 2 := by
    refine lt_of_le_of_lt (norm_slope_le hi) ?_
    rw [div_lt_iff₀ hi]
    exact hv
  have hmem : {u : Fin d → ℝ | ‖u‖ < 5 / 2} ∈ 𝓝 (fun j => v j / v i) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
  exact ContDiffAt.comp v (hg.contDiffAt hmem) (contDiffAt_slope hi)

/-- A function of the slope is twice continuously differentiable on the cone. -/
theorem contDiffAt_comp_slope (hg : ContDiffOn ℝ 2 g {u : Fin d → ℝ | ‖u‖ < 5 / 2}) (hi : 0 < v i)
    (hv : ‖v‖ ≤ 5 / 3 * v i) : ContDiffAt ℝ 2 (fun w : Fin d → ℝ => g fun j => w j / w i) v :=
  contDiffAt_comp_slope_of_lt hg hi (by linarith)

/-- The derivatives of a function of the slope on the cone `‖v‖ ≤ 5 / 3 * v i`. -/
theorem norm_iteratedFDeriv_comp_slope_le (hg : ContDiffOn ℝ 2 g {u : Fin d → ℝ | ‖u‖ < 5 / 2})
    (hC : ∀ u : Fin d → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g u‖ ≤ C) (hi : 0 < v i)
    (hv : ‖v‖ ≤ 5 / 3 * v i) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => g fun j => w j / w i) v‖ ≤
      k.factorial * C * (8 / (3 * v i)) ^ k := by
  have hs := isOpen_slopeCone i
  have hvs : v ∈ {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} := ⟨hi, by linarith⟩
  have ht : IsOpen {u : Fin d → ℝ | ‖u‖ < 5 / 2} := isOpen_lt continuous_norm continuous_const
  have hslope_v : ‖(fun j => v j / v i : Fin d → ℝ)‖ ≤ 5 / 3 := by
    refine (norm_slope_le hi).trans ?_
    rw [div_le_iff₀ hi]
    linarith
  have hf : ContDiffOn ℝ 2 (fun w : Fin d → ℝ => fun j => w j / w i)
      {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} :=
    fun w hw => (contDiffAt_slope hw.1).contDiffWithinAt
  have hst : MapsTo (fun w : Fin d → ℝ => fun j => w j / w i)
      {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} {u : Fin d → ℝ | ‖u‖ < 5 / 2} := by
    intro w hw
    change ‖(fun j => w j / w i : Fin d → ℝ)‖ < 5 / 2
    refine lt_of_le_of_lt (norm_slope_le hw.1) ?_
    rw [div_lt_iff₀ hw.1]
    exact hw.2
  have hn : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := 2) hg hf hn ht.uniqueDiffOn
    hs.uniqueDiffOn hst hvs (C := C) (D := 8 / (3 * v i)) (fun j hj => by
      rw [norm_iteratedFDerivWithin_eq_of_isOpen ht (show (fun j => v j / v i : Fin d → ℝ) ∈
        {u : Fin d → ℝ | ‖u‖ < 5 / 2} from lt_of_le_of_lt (hslope_v) (by norm_num)) j]
      exact hC _ (hslope_v.trans (by norm_num)) j (hj.trans hk))
    (fun j hj1 hj2 => by
      rw [norm_iteratedFDerivWithin_eq_of_isOpen hs hvs j]
      exact norm_iteratedFDeriv_slope_le hi hv hj1 (hj2.trans hk))
  rw [norm_iteratedFDerivWithin_eq_of_isOpen hs hvs k] at hbound
  exact hbound

/-- The derivatives of a function of the slope divided by the `i`-th coordinate, on the cone
`‖v‖ ≤ 5 / 3 * v i`. -/
theorem norm_iteratedFDeriv_comp_slope_div_le
    (hg : ContDiffOn ℝ 2 g {u : Fin d → ℝ | ‖u‖ < 5 / 2})
    (hC : ∀ u : Fin d → ℝ, ‖u‖ ≤ 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g u‖ ≤ C) (hi : 0 < v i)
    (hv : ‖v‖ ≤ 5 / 3 * v i) :
    ‖iteratedFDeriv ℝ 1 (fun w : Fin d → ℝ => (g fun j => w j / w i) / w i) v‖ ≤
        4 * C / v i ^ 2 ∧
      ‖iteratedFDeriv ℝ 2 (fun w : Fin d → ℝ => (g fun j => w j / w i) / w i) v‖ ≤
        22 * C / v i ^ 3 := by
  have hs := isOpen_slopeCone i
  have hvs : v ∈ {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} := ⟨hi, by linarith⟩
  have hf : ContDiffOn ℝ 2 (fun w : Fin d → ℝ => g fun j => w j / w i)
      {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} := fun w hw =>
    (contDiffAt_comp_slope_of_lt hg hw.1 hw.2).contDiffWithinAt
  have hinv : ContDiffOn ℝ 2 (fun w : Fin d → ℝ => (w i)⁻¹)
      {w : Fin d → ℝ | 0 < w i ∧ ‖w‖ < 5 / 2 * w i} := fun w hw =>
    ((by fun_prop : ContDiffAt ℝ 2 (fun w : Fin d → ℝ => w i) w).inv hw.1.ne').contDiffWithinAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp) 0 zero_le_two)
  have key : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => (g fun j => w j / w i) / w i) v‖ ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (j.factorial * C * (8 / (3 * v i)) ^ j) *
        ((k - j).factorial / v i ^ (k - j + 1)) := fun k hk => by
    have h := norm_iteratedFDerivWithin_mul_le hf hinv hs.uniqueDiffOn hvs (n := k)
      (by exact_mod_cast hk)
    simp only [norm_iteratedFDerivWithin_eq_of_isOpen hs hvs, ← div_eq_mul_inv] at h
    refine h.trans (sum_le_sum fun j hj => ?_)
    have hj2 : j ≤ 2 := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans hk
    gcongr
    · exact norm_iteratedFDeriv_comp_slope_le hg hC hi hv hj2
    · exact norm_iteratedFDeriv_inv_apply_le hi _
  constructor
  · refine (key 1 one_le_two).trans ?_
    calc _ = 11 / 3 * C / v i ^ 2 := by
          norm_num [sum_range_succ, Nat.factorial]
          field_simp
          norm_num
      _ ≤ 4 * C / v i ^ 2 := by
          gcongr
          norm_num
  · refine (key 2 le_rfl).trans ?_
    calc _ = 194 / 9 * C / v i ^ 3 := by
          norm_num [sum_range_succ, Nat.factorial, Nat.choose]
          field_simp
          ring
      _ ≤ 22 * C / v i ^ 3 := by
          gcongr
          norm_num

/-- The derivatives of the logarithm of a coordinate. -/
theorem norm_iteratedFDeriv_log_apply_le (hi : 0 < v i) :
    ‖iteratedFDeriv ℝ 1 (fun w : Fin d → ℝ => Real.log (w i)) v‖ ≤ 1 / v i ∧
      ‖iteratedFDeriv ℝ 2 (fun w : Fin d → ℝ => Real.log (w i)) v‖ ≤ 1 / v i ^ 2 := by
  constructor
  · refine (norm_iteratedFDeriv_comp_proj_le (k := 1) (f := Real.log)
      (Real.contDiffOn_log.mono fun x (hx : x ∈ Ioi (0:ℝ)) => (show (0:ℝ) < x from hx).ne')
      hi).trans (le_of_eq ?_)
    rw [iteratedDeriv_one, Real.deriv_log, norm_inv, Real.norm_of_nonneg hi.le, one_div]
  · refine (norm_iteratedFDeriv_comp_proj_le (k := 2) (f := Real.log)
      (Real.contDiffOn_log.mono fun x (hx : x ∈ Ioi (0:ℝ)) => (show (0:ℝ) < x from hx).ne')
      hi).trans (le_of_eq ?_)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
    have hd : deriv (fun x : ℝ => x⁻¹) (v i) = -(v i ^ 2)⁻¹ := deriv_inv
    rw [hd, norm_neg, norm_inv, norm_pow, Real.norm_of_nonneg hi.le, one_div]

/-! ### Cones -/

/-- The convex set of the vectors `v` with `3 * n / 4 ≤ v i` and `‖v‖ ≤ 5 * n / 4`. It contains the
ball of radius `n / 4` around every vector with `v i = ‖v‖ = n`. -/
def chartCone (i : Fin d) (n : ℝ) : Set (Fin d → ℝ) :=
  {v | 3 * n / 4 ≤ v i ∧ ‖v‖ ≤ 5 * n / 4}

/-- Membership in a chart cone. -/
theorem mem_chartCone {n : ℝ} : v ∈ chartCone i n ↔ 3 * n / 4 ≤ v i ∧ ‖v‖ ≤ 5 * n / 4 :=
  Iff.rfl

/-- A chart cone is convex. -/
theorem convex_chartCone (i : Fin d) (n : ℝ) : Convex ℝ (chartCone i n) := by
  have h1 : chartCone i n =
      (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Ici (3 * n / 4) ∩
        Metric.closedBall 0 (5 * n / 4) := by
    ext v
    simp [mem_chartCone]
  rw [h1]
  exact ((convex_Ici _).linear_preimage _).inter (convex_closedBall 0 _)

/-- A vector whose `i`-th coordinate equals its norm `n` stays in the chart cone after a
displacement of size at most `n / 4`. -/
theorem add_mem_chartCone (hi : v i = ‖v‖) {h : Fin d → ℝ} (hh : ‖h‖ ≤ ‖v‖ / 4) :
    v + h ∈ chartCone i ‖v‖ := by
  have h1 := abs_le.1 ((norm_le_pi_norm h i).trans hh)
  refine ⟨?_, (norm_add_le v h).trans (by linarith)⟩
  rw [Pi.add_apply, hi]
  linarith [h1.1]

/-- A site `x ≠ 0` or its reflection `-x` has a coordinate equal to the sup norm. -/
theorem exists_siteVec_apply_eq_norm {x : Site d} (hx : 0 < supNorm x) :
    ∃ i, siteVec x i = ‖siteVec x‖ ∨ siteVec (-x) i = ‖siteVec (-x)‖ := by
  have hx0 : x ≠ 0 := fun h => hx.ne' (supNorm_eq_zero.2 h)
  obtain ⟨j, -⟩ := Function.ne_iff.1 hx0
  obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm j.pos x
  refine ⟨i, ?_⟩
  rw [norm_siteVec, norm_siteVec, supNorm_neg, ← hi, siteVec_apply, siteVec_apply, Pi.neg_apply,
    Nat.cast_natAbs]
  rcases abs_choice (x i) with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

namespace KernelExpansion

variable {K : Site d → ℝ} (E : KernelExpansion d K)

/-! ### The correction term -/

/-- The logarithmic correction `Φᵢ(v) = -((d - 1) / 2) log (v i) + b₀ i (v / v i) +
b₁ i (v / v i) / v i` on the cone of the axis `i`. -/
noncomputable def chartCorr (i : Fin d) (v : Fin d → ℝ) : ℝ :=
  -((d - 1 : ℝ) / 2) * Real.log (v i) + E.b₀ i (fun j => v j / v i) +
    E.b₁ i (fun j => v j / v i) / v i

/-- The definition of the correction. -/
theorem chartCorr_def (i : Fin d) (v : Fin d → ℝ) :
    E.chartCorr i v = -((d - 1 : ℝ) / 2) * Real.log (v i) + E.b₀ i (fun j => v j / v i) +
      E.b₁ i (fun j => v j / v i) / v i :=
  rfl

/-- The correction on the cone of the axis `i` is even in every other coordinate. -/
theorem chartCorr_update_neg (i : Fin d) {j : Fin d} (hji : j ≠ i) (v : Fin d → ℝ) :
    E.chartCorr i (Function.update v j (-v j)) = E.chartCorr i v := by
  have hdiv : (fun k => Function.update v j (-v j) k / v i) =
      Function.update (fun k => v k / v i) j (-(v j / v i)) := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [neg_div]
    · simp [hk]
  simp only [chartCorr, Function.update_of_ne hji.symm, hdiv, E.b₀_even, E.b₁_even]

/-- The correction is twice continuously differentiable on the cone. -/
theorem contDiffAt_chartCorr (hi : 0 < v i) (hv : ‖v‖ ≤ 5 / 3 * v i) :
    ContDiffAt ℝ 2 (E.chartCorr i) v := by
  have hc : ContDiffAt ℝ 2 (fun w : Fin d → ℝ => w i) v := by fun_prop
  exact ((contDiffAt_const.mul (hc.log hi.ne')).add
    (contDiffAt_comp_slope (E.b₀_contDiffOn i) hi hv)).add
    ((contDiffAt_comp_slope (E.b₁_contDiffOn i) hi hv).div hc hi.ne')

/-- The derivatives of the correction are bounded by those of its three summands. -/
private theorem norm_iteratedFDeriv_chartCorr_le_add {k : ℕ} (hk : k ≤ 2) (hi : 0 < v i)
    (hv : ‖v‖ ≤ 5 / 3 * v i) :
    ‖iteratedFDeriv ℝ k (E.chartCorr i) v‖ ≤
      d / 2 * ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => Real.log (w i)) v‖ +
        ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => E.b₀ i fun j => w j / w i) v‖ +
        ‖iteratedFDeriv ℝ k (fun w : Fin d → ℝ => (E.b₁ i fun j => w j / w i) / w i) v‖ := by
  have hc : ContDiffAt ℝ 2 (fun w : Fin d → ℝ => w i) v := by fun_prop
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hA : ContDiffAt ℝ k (fun w : Fin d → ℝ => Real.log (w i)) v := (hc.log hi.ne').of_le hk'
  have hB : ContDiffAt ℝ k (fun w : Fin d → ℝ => E.b₀ i fun j => w j / w i) v :=
    (contDiffAt_comp_slope (E.b₀_contDiffOn i) hi hv).of_le hk'
  have hC : ContDiffAt ℝ k (fun w : Fin d → ℝ => (E.b₁ i fun j => w j / w i) / w i) v :=
    ((contDiffAt_comp_slope (E.b₁_contDiffOn i) hi hv).div hc hi.ne').of_le hk'
  have hcA : ContDiffAt ℝ k ((-((d - 1 : ℝ) / 2)) • fun w : Fin d → ℝ => Real.log (w i)) v :=
    contDiffAt_const.smul hA
  have hAB : ContDiffAt ℝ k (((-((d - 1 : ℝ) / 2)) • fun w : Fin d → ℝ => Real.log (w i)) +
      fun w : Fin d → ℝ => E.b₀ i fun j => w j / w i) v := hcA.add hB
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 i.pos
  rw [show E.chartCorr i = ((-((d - 1 : ℝ) / 2)) • fun w : Fin d → ℝ => Real.log (w i)) +
      (fun w : Fin d → ℝ => E.b₀ i fun j => w j / w i) +
      fun w : Fin d → ℝ => (E.b₁ i fun j => w j / w i) / w i from rfl,
    iteratedFDeriv_add_apply hAB hC, iteratedFDeriv_add_apply hcA hB,
    iteratedFDeriv_const_smul_apply hA]
  refine norm_add₃_le.trans ?_
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by linarith)]
  gcongr
  linarith

/-- The derivative of the correction on the cone is at most `(d / 2 + 7 * E) / v i`. -/
theorem norm_iteratedFDeriv_one_chartCorr_le (hi : 1 ≤ v i) (hv : ‖v‖ ≤ 5 / 3 * v i) :
    ‖iteratedFDeriv ℝ 1 (E.chartCorr i) v‖ ≤ (d / 2 + 7 * E.scale) / v i := by
  have hi0 : 0 < v i := by linarith
  have h1 := (norm_iteratedFDeriv_log_apply_le hi0).1
  have h2 := norm_iteratedFDeriv_comp_slope_le (E.b₀_contDiffOn i) (E.b₀_iteratedFDeriv_le i) hi0
    hv one_le_two
  have h3 := (norm_iteratedFDeriv_comp_slope_div_le (E.b₁_contDiffOn i) (E.b₁_iteratedFDeriv_le i)
    hi0 hv).1
  have h4 : 4 * E.scale / v i ^ 2 ≤ 4 * E.scale / v i :=
    div_le_div_of_nonneg_left (by linarith [E.scale_pos]) hi0 (le_self_pow₀ hi two_ne_zero)
  rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h2
  calc _ ≤ d / 2 * (1 / v i) + E.scale * (8 / (3 * v i)) + 4 * E.scale / v i :=
        (E.norm_iteratedFDeriv_chartCorr_le_add one_le_two hi0 hv).trans (by gcongr; linarith)
    _ = (d / 2 + 20 / 3 * E.scale) / v i := by ring
    _ ≤ (d / 2 + 7 * E.scale) / v i := by
        have := E.scale_pos
        gcongr
        norm_num

/-- The second derivative of the correction on the cone is at most `(d / 2 + 37 * E) / v i ^ 2`. -/
theorem norm_iteratedFDeriv_two_chartCorr_le (hi : 1 ≤ v i) (hv : ‖v‖ ≤ 5 / 3 * v i) :
    ‖iteratedFDeriv ℝ 2 (E.chartCorr i) v‖ ≤ (d / 2 + 37 * E.scale) / v i ^ 2 := by
  have hi0 : 0 < v i := by linarith
  have h1 := (norm_iteratedFDeriv_log_apply_le hi0).2
  have h2 := norm_iteratedFDeriv_comp_slope_le (E.b₀_contDiffOn i) (E.b₀_iteratedFDeriv_le i) hi0
    hv le_rfl
  have h3 := (norm_iteratedFDeriv_comp_slope_div_le (E.b₁_contDiffOn i) (E.b₁_iteratedFDeriv_le i)
    hi0 hv).2
  have h4 : 22 * E.scale / v i ^ 3 ≤ 22 * E.scale / v i ^ 2 :=
    div_le_div_of_nonneg_left (by linarith [E.scale_pos]) (by positivity)
      (pow_le_pow_right₀ hi (by norm_num))
  rw [Nat.factorial_two, Nat.cast_ofNat] at h2
  calc _ ≤ d / 2 * (1 / v i ^ 2) + 2 * E.scale * (8 / (3 * v i)) ^ 2 + 22 * E.scale / v i ^ 2 :=
        (E.norm_iteratedFDeriv_chartCorr_le_add le_rfl hi0 hv).trans (by gcongr; linarith)
    _ = (d / 2 + 326 / 9 * E.scale) / v i ^ 2 := by ring
    _ ≤ (d / 2 + 37 * E.scale) / v i ^ 2 := by
        have := E.scale_pos
        gcongr
        norm_num

/-- The correction is twice continuously differentiable on a chart cone. -/
theorem contDiffAt_chartCorr_of_mem {n : ℝ} (hn : 0 < n) (hv : v ∈ chartCone i n) :
    ContDiffAt ℝ 2 (E.chartCorr i) v :=
  E.contDiffAt_chartCorr (by linarith [hv.1]) (by linarith [hv.1, hv.2])

/-- The derivative of the correction on a chart cone is at most `(d + 10 * E) / n`. -/
theorem norm_iteratedFDeriv_one_chartCorr_le_of_mem {n : ℝ} (hn : 2 ≤ n) (hv : v ∈ chartCone i n) :
    ‖iteratedFDeriv ℝ 1 (E.chartCorr i) v‖ ≤ (d + 10 * E.scale) / n := by
  have h1 : 3 * n / 4 ≤ v i := hv.1
  refine (E.norm_iteratedFDeriv_one_chartCorr_le (by linarith) (by linarith [hv.2])).trans ?_
  have hE := E.scale_pos
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (d : ℝ) + 10 * E.scale),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (by linarith : 0 ≤ n), mul_pos hE (by linarith : 0 < n)]

/-- The second derivative of the correction on a chart cone is at most `(d + 66 * E) / n ^ 2`. -/
theorem norm_iteratedFDeriv_two_chartCorr_le_of_mem {n : ℝ} (hn : 2 ≤ n) (hv : v ∈ chartCone i n) :
    ‖iteratedFDeriv ℝ 2 (E.chartCorr i) v‖ ≤ (d + 66 * E.scale) / n ^ 2 := by
  have h1 : 3 * n / 4 ≤ v i := hv.1
  refine (E.norm_iteratedFDeriv_two_chartCorr_le (by linarith) (by linarith [hv.2])).trans ?_
  have hE := E.scale_pos
  have h2 : 9 / 16 * n ^ 2 ≤ v i ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (d : ℝ) + 66 * E.scale),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg n), mul_nonneg hE.le (sq_nonneg n)]

/-! ### The expansion at a site -/

/-- The expansion of the kernel at a site in the cone of the axis `i`:
`log (K x) = -ξ(x) + Φᵢ(x) + O(E / (x i) ^ 2)`. -/
theorem abs_log_add_norm_sub_chartCorr_le {x : Site d} (hx : E.scale ≤ x i)
    (hxi : (supNorm x : ℝ) ≤ 2 * x i) :
    |Real.log (K x) + E.norm (siteVec x) - E.chartCorr i (siteVec x)| ≤
      E.scale / (x i : ℝ) ^ 2 := by
  have hE := E.one_le_scale
  have hxR : (0 : ℝ) < x i := by linarith
  have hxZ : (0 : ℤ) ≤ x i := by exact_mod_cast hxR.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = x i := ⟨(x i).toNat, Int.toNat_of_nonneg hxZ⟩
  have hnR : (n : ℝ) = x i := by exact_mod_cast hn
  have hsv : siteVec x i = n := by rw [siteVec_apply, hnR]
  have hnE : E.scale ≤ (n : ℝ) := by rw [hnR]; exact hx
  have hsupn : supNorm x ≤ 2 * n := by
    have h : (supNorm x : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; rw [hnR]; exact hxi
    exact_mod_cast h
  have hyi : (x - n • step i) i = 0 := by simp [step_self, ← hn]
  have hyj : ∀ j, j ≠ i → (x - n • step i) j = x j := fun j hj => by simp [step_of_ne hj]
  have hsup : supNorm (x - n • step i) ≤ 2 * n := by
    refine supNorm_le_iff.2 fun j => ?_
    by_cases hj : j = i
    · rw [hj, hyi]; simp
    · rw [hyj j hj]; exact (natAbs_le_supNorm x j).trans hsupn
  have hxy : n • step i + (x - n • step i) = x := by abel
  have hlog := E.log_expansion i n hnE (x - n • step i) hyi hsup
  rw [hxy] at hlog
  have hS : (fun j : Fin d => (((x - n • step i) j : ℤ) : ℝ) / (n : ℝ)) =
      Function.update (fun j => siteVec x j / siteVec x i) i 0 := by
    funext j
    by_cases hj : j = i
    · rw [hj, hyi]; simp
    · rw [Function.update_of_ne hj, hyj j hj, siteVec_apply, siteVec_apply, ← hnR]
  have hB0 : E.b₀ i (fun j : Fin d => (((x - n • step i) j : ℤ) : ℝ) / (n : ℝ)) =
      E.b₀ i (fun j => siteVec x j / siteVec x i) := by
    rw [hS, E.b₀_update]
  have hB1 : E.b₁ i (fun j : Fin d => (((x - n • step i) j : ℤ) : ℝ) / (n : ℝ)) =
      E.b₁ i (fun j => siteVec x j / siteVec x i) := by
    rw [hS, E.b₁_update]
  rw [hB0, hB1] at hlog
  have hsvR : (fun j => ((x j : ℤ) : ℝ)) = siteVec x := rfl
  rw [hsvR] at hlog
  have hlogx : Real.log (siteVec x i) = Real.log n := by rw [hsv]
  have hdiv : E.b₁ i (fun j => siteVec x j / siteVec x i) / siteVec x i =
      E.b₁ i (fun j => siteVec x j / siteVec x i) / n := by rw [hsv]
  have key : E.chartCorr i (siteVec x) = -((d - 1 : ℝ) / 2) * Real.log n +
      E.b₀ i (fun j => siteVec x j / siteVec x i) +
      E.b₁ i (fun j => siteVec x j / siteVec x i) / n := by
    rw [chartCorr_def, hlogx, hdiv]
  rw [← hnR, key]
  exact (congrArg abs (by ring)).trans_le hlog

/-- The expansion of the kernel at a site of a chart cone. -/
theorem abs_log_add_norm_sub_chartCorr_le_of_mem {x : Site d} {n : ℝ} (hn : 2 * E.scale ≤ n)
    (hx : siteVec x ∈ chartCone i n) :
    |Real.log (K x) + E.norm (siteVec x) - E.chartCorr i (siteVec x)| ≤ 2 * E.scale / n ^ 2 := by
  have hE := E.one_le_scale
  obtain ⟨h1, h2⟩ := hx
  rw [siteVec_apply] at h1
  rw [norm_siteVec] at h2
  refine (E.abs_log_add_norm_sub_chartCorr_le (i := i) (by linarith) (by linarith)).trans ?_
  have h3 : 9 / 16 * n ^ 2 ≤ (x i : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 2 * E.scale)]

/-- The kernel expansion at a site whose coordinate `i` equals its sup norm. -/
private theorem abs_log_add_norm_add_log_le_of_apply_eq {x : Site d} {i : Fin d}
    (hi : siteVec x i = ‖siteVec x‖) (hx : E.scale ≤ supNorm x) :
    |Real.log (K x) + E.norm (siteVec x) + (d - 1 : ℝ) / 2 * Real.log (supNorm x)| ≤
      3 * E.scale := by
  have hE := E.one_le_scale
  have hsvi : siteVec x i = supNorm x := hi.trans (norm_siteVec x)
  have hn1 : (1 : ℝ) ≤ siteVec x i := by rw [hsvi]; linarith
  have hxi1 : E.scale ≤ (x i : ℝ) := by rw [← siteVec_apply, hsvi]; exact hx
  have hxi : (supNorm x : ℝ) ≤ 2 * siteVec x i := by
    rw [hsvi]; linarith [Nat.cast_nonneg (α := ℝ) (supNorm x)]
  have hA := E.abs_log_add_norm_sub_chartCorr_le (i := i) (x := x) hxi1 hxi
  have hpos : 0 < siteVec x i := by linarith
  have hSn : ‖(fun j : Fin d => siteVec x j / siteVec x i)‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun j => ?_
    change ‖siteVec x j / siteVec x i‖ ≤ 2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h := norm_le_pi_norm (siteVec x) j
    rw [Real.norm_eq_abs, norm_siteVec] at h
    linarith [Nat.cast_nonneg (α := ℝ) (supNorm x)]
  have hB0 : |E.b₀ i (fun j => siteVec x j / siteVec x i)| ≤ E.scale := by
    have h := E.b₀_iteratedFDeriv_le i _ hSn 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  have hB1 : |E.b₁ i (fun j => siteVec x j / siteVec x i) / siteVec x i| ≤ E.scale := by
    have h := E.b₁_iteratedFDeriv_le i _ hSn 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_self (abs_nonneg _) hn1).trans h
  have hn1' : (1 : ℝ) ≤ (x i : ℝ) := by rw [← siteVec_apply]; exact hn1
  have hEx : E.scale / (x i : ℝ) ^ 2 ≤ E.scale :=
    div_le_self E.scale_pos.le (one_le_pow₀ hn1')
  have hlogx : Real.log (siteVec x i) = Real.log (supNorm x) := by rw [hsvi]
  have hc : E.chartCorr i (siteVec x) = -((d - 1 : ℝ) / 2) * Real.log (supNorm x) +
      E.b₀ i (fun j => siteVec x j / siteVec x i) +
      E.b₁ i (fun j => siteVec x j / siteVec x i) / siteVec x i := by
    rw [chartCorr_def, hlogx]
  rw [hc] at hA
  rw [abs_le] at hA hB0 hB1 ⊢
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB0
  obtain ⟨c1, c2⟩ := hB1
  constructor <;> linarith

/-- The kernel is `exp (-ξ(x))` up to a power of the distance:
`|log (K x) + ξ(x) + (d - 1) / 2 * log ‖x‖| ≤ 3 * E`. -/
theorem abs_log_add_norm_add_log_le {x : Site d} (hx : E.scale ≤ supNorm x) :
    |Real.log (K x) + E.norm (siteVec x) + (d - 1 : ℝ) / 2 * Real.log (supNorm x)| ≤
      3 * E.scale := by
  obtain ⟨i, hi | hi⟩ :=
    exists_siteVec_apply_eq_norm (Nat.cast_pos.1 (E.scale_pos.trans_le hx))
  · exact E.abs_log_add_norm_add_log_le_of_apply_eq hi hx
  · have h1 := E.abs_log_add_norm_add_log_le_of_apply_eq (x := -x) hi
      (by rw [supNorm_neg]; exact hx)
    rw [E.kernel_neg, siteVec_neg, map_neg_eq_map, supNorm_neg] at h1
    exact h1

end KernelExpansion

end Percolation.Lattice
