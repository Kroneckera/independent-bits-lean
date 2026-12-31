/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Percolation.Tools.Analysis.Complex.CauchyEstimates

/-!
# Integrals of holomorphic families

Outline: `GUIDE.md` §12.14a.

Let `g s a` be holomorphic in a parameter `s` of a finite-dimensional complex space, for every point
`a` of a measure space, and locally uniformly in `s` bounded by an integrable function of `a`. Then
`s ↦ ∫ g s a dμ(a)` is smooth. No assumption on the derivatives in `s` is needed: the Cauchy
estimates bound them by the bound of `g`, and they are measurable as limits of difference quotients.

* `Percolation.Expansion.aestronglyMeasurable_fderiv`: measurability of the derivative in a
  parameter.
* `Percolation.Expansion.contDiffOn_integral_of_holomorphic`: smoothness of the integral.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Percolation.Expansion

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

section Measurability

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {g : E → α → F}

/-- A continuous linear map on a finite-dimensional space is the sum of its values on a basis,
multiplied by the coordinate functionals. -/
private theorem sum_coord_smulRight_eq (L : E →L[𝕜] F) :
    ∑ i, (LinearMap.toContinuousLinearMap ((Module.finBasis 𝕜 E).coord i)).smulRight
      (L (Module.finBasis 𝕜 E i)) = L := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  conv_rhs => rw [← (Module.finBasis 𝕜 E).sum_repr v]
  simp only [map_sum, map_smul]

omit [FiniteDimensional 𝕜 E] in
/-- A directional derivative of a family that is measurable near `s` is measurable: it is the limit
of difference quotients along a shifted sequence. -/
private theorem aestronglyMeasurable_fderiv_apply {s : E} (v : E)
    (hmeas : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (g s') μ)
    (hdiff : ∀ a, DifferentiableAt 𝕜 (fun s' => g s' a) s) :
    AEStronglyMeasurable (fun a => fderiv 𝕜 (fun s' => g s' a) s v) μ := by
  let c : ℕ → 𝕜 := fun k => ((k + 1 : ℕ) : 𝕜)
  have hcnorm : Tendsto (fun k => ‖c k‖) atTop atTop := by
    simp only [c, RCLike.norm_natCast]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hpt : Tendsto (fun k => s + (c k)⁻¹ • v) atTop (𝓝 s) := by
    have hinv : Tendsto (fun k => (c k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hcnorm)
    have h := (tendsto_const_nhds (x := s)).add (hinv.smul_const v)
    simpa only [zero_smul, add_zero] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpt.eventually hmeas)
  have hgs : AEStronglyMeasurable (g s) μ := hmeas.self_of_nhds
  have hseq : ∀ n : ℕ, AEStronglyMeasurable
      (fun a => c (n + N) • (g (s + (c (n + N))⁻¹ • v) a - g s a)) μ := fun n =>
    ((hN (n + N) (Nat.le_add_left N n)).sub hgs).const_smul _
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq (Filter.Eventually.of_forall fun a => ?_)
  have hfd : HasFDerivAt (fun s' => g s' a) (fderiv 𝕜 (fun s' => g s' a) s) s :=
    (hdiff a).hasFDerivAt
  exact (hfd.lim v hcnorm).comp (tendsto_add_atTop_nat N)

/-- The derivative in a finite-dimensional parameter of a family of measurable functions is
measurable. -/
theorem aestronglyMeasurable_fderiv {s : E} (hmeas : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (g s') μ)
    (hdiff : ∀ a, DifferentiableAt 𝕜 (fun s' => g s' a) s) :
    AEStronglyMeasurable (fun a => fderiv 𝕜 (fun s' => g s' a) s) μ := by
  have hsum : AEStronglyMeasurable (fun a => ∑ i, (LinearMap.toContinuousLinearMap
      ((Module.finBasis 𝕜 E).coord i)).smulRight (fderiv 𝕜 (fun s' => g s' a) s
        (Module.finBasis 𝕜 E i))) μ := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 E F (LinearMap.toContinuousLinearMap
      ((Module.finBasis 𝕜 E).coord i))).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_apply _ hmeas hdiff)
  exact hsum.congr (Filter.Eventually.of_forall fun a => sum_coord_smulRight_eq _)

/-- The iterated derivatives in a finite-dimensional parameter of a family of measurable functions
are measurable. -/
theorem aestronglyMeasurable_iteratedFDeriv {U : Set E} (hU : IsOpen U)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (g s) μ)
    (hcd : ∀ a, ContDiffOn 𝕜 ∞ (fun s => g s a) U) (k : ℕ) {s : E} (hs : s ∈ U) :
    AEStronglyMeasurable (fun a => iteratedFDeriv 𝕜 k (fun s' => g s' a) s) μ := by
  induction k generalizing s with
  | zero =>
    have h : ∀ a, iteratedFDeriv 𝕜 0 (fun s' => g s' a) s =
        (continuousMultilinearCurryFin0 𝕜 E F).symm (g s a) := fun a => rfl
    simp only [h]
    exact (continuousMultilinearCurryFin0 𝕜 E F).symm.continuous.comp_aestronglyMeasurable
      (hmeas s hs)
  | succ k ih =>
    have h : ∀ a, iteratedFDeriv 𝕜 (k + 1) (fun s' => g s' a) s =
        (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) => E) F).symm
          (fderiv 𝕜 (fun s'' => iteratedFDeriv 𝕜 k (fun s' => g s' a) s'') s) :=
      fun a => by rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    simp only [h]
    have hmeas' : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable
        (fun a => iteratedFDeriv 𝕜 k (fun s'' => g s'' a) s') μ := by
      filter_upwards [hU.mem_nhds hs] with x hx using ih hx
    have hdiff : ∀ a, DifferentiableAt 𝕜
        (fun s' => iteratedFDeriv 𝕜 k (fun s'' => g s'' a) s') s := fun a =>
      ((hcd a).contDiffAt (hU.mem_nhds hs)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    exact (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (k + 1) => E) F).symm.continuous
      |>.comp_aestronglyMeasurable
        (aestronglyMeasurable_fderiv
          (g := fun s' a => iteratedFDeriv 𝕜 k (fun s'' => g s'' a) s') hmeas' hdiff)

end Measurability

/-- **Integral of a holomorphic family.** Let `g s a` be holomorphic in `s ∈ U`, measurable in `a`,
and bounded near every point of `U` by an integrable function of `a`. Then `s ↦ ∫ a, g s a ∂μ` is
smooth on `U`. -/
theorem contDiffOn_integral_of_holomorphic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {g : E → α → F}
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (g s) μ)
    (hcd : ∀ a, ContDiffOn ℂ ∞ (fun s => g s a) U)
    (hloc : ∀ s₁ ∈ U, ∃ r > 0, closedBall s₁ r ⊆ U ∧ ∃ B : α → ℝ, Integrable B μ ∧
      ∀ s ∈ closedBall s₁ r, ∀ a, ‖g s a‖ ≤ B a) :
    ContDiffOn ℂ ∞ (fun s => ∫ a, g s a ∂μ) U := by
  intro s₁ hs₁
  obtain ⟨r, hr, hsub, B, hB_int, hbound⟩ := hloc s₁ hs₁
  have hVU : ball s₁ (r / 2) ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hsub
  have hcb : ∀ x ∈ ball s₁ (r / 2), closedBall x (r / 2) ⊆ closedBall s₁ r :=
    fun x hx y hy => by
      rw [mem_closedBall] at hy ⊢
      have := dist_triangle y x s₁
      have hx' : dist x s₁ < r / 2 := mem_ball.mp hx
      linarith
  have hB0 : ∀ a, 0 ≤ B a := fun a =>
    (norm_nonneg _).trans (hbound s₁ (mem_closedBall_self hr.le) a)
  have hmeasV : ∀ x ∈ ball s₁ (r / 2), ∀ i : ℕ,
      AEStronglyMeasurable
        (fun a => ftaylorSeriesWithin ℂ (fun s => g s a) (ball s₁ (r / 2)) x i) μ :=
    fun x hx i => (aestronglyMeasurable_iteratedFDeriv hU hmeas hcd i (hVU hx)).congr
      (Filter.Eventually.of_forall fun a =>
        (iteratedFDerivWithin_of_isOpen (f := fun s => g s a) i isOpen_ball hx).symm)
  have hbdV : ∀ᵐ a ∂μ, ∀ x ∈ ball s₁ (r / 2), ∀ i : ℕ,
      (i : WithTop ℕ∞) ≤ ∞ →
      ‖ftaylorSeriesWithin ℂ (fun s => g s a) (ball s₁ (r / 2)) x i‖ ≤
        (i : ℝ) ^ i / (r / 2) ^ i * B a := by
    refine Filter.Eventually.of_forall fun a x hx i _ => ?_
    change ‖iteratedFDerivWithin ℂ i (fun s => g s a) (ball s₁ (r / 2)) x‖ ≤ _
    rw [iteratedFDerivWithin_of_isOpen (f := fun s => g s a) i isOpen_ball hx]
    have hf : ContDiffOn ℂ i (fun s => g s a) (closedBall x (r / 2)) :=
      ((hcd a).mono ((hcb x hx).trans hsub)).of_le (by exact_mod_cast le_top)
    have hM : ∀ y ∈ closedBall x (r / 2), ‖g y a‖ ≤ B a :=
      fun y hy => hbound y (hcb x hx hy) a
    exact (norm_iteratedFDeriv_le_of_contDiffOn (half_pos hr) (hB0 a) hf hM).trans_eq (by ring)
  have hT := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ∞) (F := g)
    (p := fun x a => ftaylorSeriesWithin ℂ (fun s => g s a) (ball s₁ (r / 2)) x)
    (bound := fun i a => (i : ℝ) ^ i / (r / 2) ^ i * B a) isOpen_ball
    (fun x hx i _ => hmeasV x hx i) hbdV (fun i _ => hB_int.const_mul _)
    (Filter.Eventually.of_forall fun a =>
      ((hcd a).mono hVU).ftaylorSeriesWithin isOpen_ball.uniqueDiffOn)
  exact (hT.contDiffOn.contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))).contDiffWithinAt

end Percolation.Expansion
