/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Percolation.Tools.Analysis.Calculus.SymmetricMultilinear

/-!
# Cauchy estimates in complex normed spaces

Outline: `GUIDE.md` §12.14a.

Let `f` be holomorphic on the closed ball of radius `R` about `x₀` in a complex normed space, with
`‖f‖ ≤ M` there. Restriction to complex lines reduces the estimates of the derivatives at `x₀` to
the Cauchy estimates in one variable, and the symmetry of the derivatives extends them from the
diagonal to all arguments.

* `Percolation.Expansion.norm_taylor_sub_le_of_differentiableOn`: the remainder of the Taylor
  polynomial of degree `N - 1` in one variable is at most `2 M (‖z - c‖ / R) ^ N`.
* `Percolation.Expansion.norm_fderiv_le_of_differentiableOn`: `‖Df(x₀)‖ ≤ M / R`.
* `Percolation.Expansion.norm_iteratedFDeriv_le_of_contDiffOn`: `‖D ^ n f(x₀)‖ ≤ n ^ n M / R ^ n`.
* `Percolation.Expansion.inv_factorial_mul_iteratedDeriv_eq_integral`: a Taylor coefficient as the
  mean of `f z / (z - c) ^ n` over a circle.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Nat Topology

namespace Percolation.Expansion

/-! ### One variable -/

section OneVariable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} {R M : ℝ}

/-- **Cauchy estimate for the Taylor remainder**: on `‖z - c‖ ≤ R / 2`, the remainder after the
terms of degree less than `N` is at most `2 * M * (‖z - c‖ / R) ^ N`. -/
theorem norm_taylor_sub_le_of_differentiableOn [CompleteSpace E] (hR : 0 < R) (hM0 : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (N : ℕ)
    {z : ℂ} (hz : ‖z - c‖ ≤ R / 2) :
    ‖f z - ∑ k ∈ range N, ((k.factorial : ℂ)⁻¹ * (z - c) ^ k) • iteratedDeriv k f c‖ ≤
      2 * M * (‖z - c‖ / R) ^ N := by
  set q : ℝ := ‖z - c‖ / R
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 2 := (div_le_iff₀ hR).2 (by linarith)
  let a : ℕ → E := fun k => ((k.factorial : ℂ)⁻¹ * (z - c) ^ k) • iteratedDeriv k f c
  have hsum : HasSum a (f z) := by
    have hz' : z ∈ ball c R := mem_ball_iff_norm.2 (hz.trans_lt (half_lt_self hR))
    simpa only [a, smul_smul] using
      Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hz'
  have ha : ∀ k, ‖a k‖ ≤ M * q ^ k := fun k => by
    have hk := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
      (hf.diffContOnCl_ball subset_rfl) hM
    calc ‖a k‖ = (k.factorial : ℝ)⁻¹ * ‖z - c‖ ^ k * ‖iteratedDeriv k f c‖ := by
          rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      _ ≤ (k.factorial : ℝ)⁻¹ * ‖z - c‖ ^ k * (k.factorial * M / R ^ k) := by gcongr
      _ = M * q ^ k := by rw [div_pow]; field_simp
  have htail : HasSum (fun j => a (j + N)) (f z - ∑ k ∈ range N, a k) :=
    (hasSum_nat_add_iff' N).2 hsum
  have hgeom : HasSum (fun j : ℕ => M * q ^ N * (1 / 2 : ℝ) ^ j) (M * q ^ N * 2) :=
    hasSum_geometric_two.mul_left _
  refine (htail.norm_le_of_bounded hgeom fun j => (ha _).trans ?_).trans_eq (by ring)
  rw [add_comm, pow_add, ← mul_assoc]
  gcongr

/-- **Cauchy formula for a Taylor coefficient**, as a mean over the angle. -/
theorem inv_factorial_mul_iteratedDeriv_eq_integral {f : ℂ → ℂ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (n : ℕ) :
    (n ! : ℂ)⁻¹ * iteratedDeriv n f c =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        (circleMap 0 R t)⁻¹ ^ n * f (circleMap c R t) := by
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hR n
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hcirc : ∮ z in C(c, R), (1 / (z - c) ^ (n + 1)) • f z =
      Complex.I * ∫ t in (0 : ℝ)..2 * Real.pi,
        (circleMap 0 R t)⁻¹ ^ n * f (circleMap c R t) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h0 : circleMap 0 R t ≠ 0 := circleMap_ne_center hR.ne'
    simp only [deriv_circleMap, circleMap_sub_center, smul_eq_mul, inv_pow]
    field_simp
    ring
  rw [hcirc, smul_eq_mul] at h
  refine mul_left_cancel₀ hpi ?_
  rw [← mul_assoc, ← div_eq_mul_inv, ← h]
  field_simp

end OneVariable

/-! ### Several variables -/

section SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x₀ : E} {R M : ℝ}

/-- The line `t ↦ x₀ + t • a` maps the disc of radius `R / ‖a‖` into the ball of radius `R`. -/
private theorem mapsTo_line_closedBall {a : E} (ha : a ≠ 0) :
    MapsTo (fun t : ℂ => x₀ + t • a) (closedBall 0 (R / ‖a‖)) (closedBall x₀ R) := fun t ht => by
  rw [mem_closedBall_zero_iff, le_div_iff₀ (norm_pos_iff.2 ha)] at ht
  rwa [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]

/-- **Cauchy estimate for the first derivative**: `‖fderiv ℂ f x₀‖ ≤ M / R`. -/
theorem norm_fderiv_le_of_differentiableOn (hR : 0 < R) (hM0 : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall x₀ R)) (hM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) :
    ‖fderiv ℂ f x₀‖ ≤ M / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hline : HasDerivAt (fun t : ℂ => x₀ + t • a) a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const a).const_add x₀
  have hderiv : HasDerivAt (fun t : ℂ => f (x₀ + t • a)) (fderiv ℂ f x₀ a) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) ?_ hline
    simpa only [zero_smul, add_zero] using
      (hf.differentiableAt (closedBall_mem_nhds x₀ hR)).hasFDerivAt
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => f (x₀ + t • a)) (closedBall 0 (R / ‖a‖)) :=
    hf.comp (by fun_prop) (mapsTo_line_closedBall ha)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (div_pos hR (norm_pos_iff.2 ha)) (hdiff.diffContOnCl_ball subset_rfl)
    fun t ht => hM _ (mapsTo_line_closedBall ha (sphere_subset_closedBall ht))
  rw [hderiv.deriv] at h
  exact h.trans_eq (by field_simp)

/-- The derivatives along a line are the diagonal values of the iterated derivative. -/
theorem iteratedDeriv_comp_line {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt 𝕜 n f x) (a : E) :
    iteratedDeriv n (fun t : 𝕜 => f (x + t • a)) 0 = iteratedFDeriv 𝕜 n f x fun _ => a := by
  let g : 𝕜 →L[𝕜] E := (ContinuousLinearMap.id 𝕜 𝕜).smulRight a
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVu, hV, hxV⟩ := _root_.mem_nhds_iff.1 (by simpa using hu)
  let W : Set E := (fun y => x + y) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const_add x)
  have h0 : g 0 ∈ W := by simpa [W] using hxV
  have hcd : ContDiffOn 𝕜 n (fun y => f (x + y)) W :=
    (hfu.mono hVu).comp (by fun_prop) fun _ hy => hy
  have hgW : IsOpen (g ⁻¹' W) := hW.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right hcd hW.uniqueDiffOn hgW.uniqueDiffOn h0 le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hgW (show (0 : 𝕜) ∈ g ⁻¹' W from h0),
    iteratedFDerivWithin_of_isOpen n hW h0, map_zero, iteratedFDeriv_comp_add_left, add_zero] at h
  calc iteratedDeriv n (fun t : 𝕜 => f (x + t • a)) 0
      = iteratedFDeriv 𝕜 n ((fun y => f (x + y)) ∘ g) 0 fun _ => 1 := rfl
    _ = iteratedFDeriv 𝕜 n f x fun _ => a := by rw [h]; simp [g]

/-- **Cauchy estimate on the diagonal**: `‖D ^ n f(x₀) (a, …, a)‖ ≤ n! M / R ^ n ‖a‖ ^ n`. -/
theorem norm_iteratedFDeriv_diag_le [CompleteSpace F] {n : ℕ} (hR : 0 < R)
    (hf : ContDiffOn ℂ n f (closedBall x₀ R)) (hM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) (a : E) :
    ‖iteratedFDeriv ℂ n f x₀ fun _ => a‖ ≤ n ! * M / R ^ n * ‖a‖ ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hM x₀ (mem_closedBall_self hR.le)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(iteratedFDeriv ℂ n f x₀).map_coord_zero ⟨0, hn⟩ rfl]
    simp [hn.ne']
  have hR' : 0 < R / ‖a‖ := div_pos hR (norm_pos_iff.2 ha)
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => f (x₀ + t • a)) (closedBall 0 (R / ‖a‖)) :=
    (hf.differentiableOn (by exact_mod_cast hn.ne')).comp (by fun_prop) (mapsTo_line_closedBall ha)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR'
    (hdiff.diffContOnCl_ball subset_rfl)
    fun t ht => hM _ (mapsTo_line_closedBall ha (sphere_subset_closedBall ht))
  rw [iteratedDeriv_comp_line (hf.contDiffAt (closedBall_mem_nhds x₀ hR))] at h
  exact h.trans_eq (by rw [div_pow]; field_simp)

/-- **Cauchy estimate for the `n`-th derivative**: `‖D ^ n f(x₀)‖ ≤ n ^ n M / R ^ n`. -/
theorem norm_iteratedFDeriv_le_of_contDiffOn [CompleteSpace F] {n : ℕ} (hR : 0 < R)
    (hM0 : 0 ≤ M) (hf : ContDiffOn ℂ n f (closedBall x₀ R))
    (hM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) :
    ‖iteratedFDeriv ℂ n f x₀‖ ≤ (n : ℝ) ^ n * M / R ^ n := by
  refine (norm_iteratedFDeriv_le_of_diag (hf.contDiffAt (closedBall_mem_nhds x₀ hR))
    (by positivity) (norm_iteratedFDeriv_diag_le hR hf hM)).trans_eq ?_
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Cauchy estimate for the second derivative**: `‖D ^ 2 f(x₀)‖ ≤ 4 M / R ^ 2`. -/
theorem norm_iteratedFDeriv_two_le_of_contDiffOn [CompleteSpace F] (hR : 0 < R) (hM0 : 0 ≤ M)
    (hf : ContDiffOn ℂ 2 f (closedBall x₀ R)) (hM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) :
    ‖iteratedFDeriv ℂ 2 f x₀‖ ≤ 4 * M / R ^ 2 :=
  (norm_iteratedFDeriv_le_of_contDiffOn (n := 2) hR hM0 hf hM).trans_eq (by norm_num)

/-- **Cauchy estimate for the third derivative**: `‖D ^ 3 f(x₀)‖ ≤ 27 M / R ^ 3`. -/
theorem norm_iteratedFDeriv_three_le_of_contDiffOn [CompleteSpace F] (hR : 0 < R) (hM0 : 0 ≤ M)
    (hf : ContDiffOn ℂ 3 f (closedBall x₀ R)) (hM : ∀ x ∈ closedBall x₀ R, ‖f x‖ ≤ M) :
    ‖iteratedFDeriv ℂ 3 f x₀‖ ≤ 27 * M / R ^ 3 :=
  (norm_iteratedFDeriv_le_of_contDiffOn (n := 3) hR hM0 hf hM).trans_eq (by norm_num)

end SeveralVariables

end Percolation.Expansion
