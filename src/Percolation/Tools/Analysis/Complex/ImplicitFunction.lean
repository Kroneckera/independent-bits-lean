/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Percolation.Tools.Analysis.Complex.Contraction

/-!
# The implicit function theorem on a ball of explicit radius

Outline: `GUIDE.md` §12.14a.

Let `H (z, w)` be holomorphic near the product of the closed balls of radii `r_z` and `r_w` in
complex Banach spaces, and let `L` be an approximate inverse of `D_z H` with error at most `1 / 2`
on this product. The map `z ↦ z - L (H (z, w))` is a contraction, and its fixed point `φ w` solves
`H (φ w, w) = 0`. Mathlib's implicit function theorem gives the smoothness of `φ`; the point here is
that the radii, the Lipschitz constant and the invariant closed sets are explicit.

* `Percolation.Expansion.exists_implicit_quant`: existence, uniqueness, Lipschitz constant,
  smoothness and derivative of the implicit function, and its values in invariant closed sets.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Percolation.Expansion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The derivative in the first variable. -/
private theorem hasFDerivAt_partial_left {H : E × F → E} {z : E} {w : F}
    (hH : DifferentiableAt ℂ H (z, w)) :
    HasFDerivAt (fun z' => H (z', w))
      ((fderiv ℂ H (z, w)).comp (ContinuousLinearMap.inl ℂ E F)) z :=
  hH.hasFDerivAt.comp z (hasFDerivAt_prodMk_left z w)

/-- The derivative in the second variable. -/
private theorem hasFDerivAt_partial_right {H : E × F → E} {z : E} {w : F}
    (hH : DifferentiableAt ℂ H (z, w)) :
    HasFDerivAt (fun w' => H (z, w'))
      ((fderiv ℂ H (z, w)).comp (ContinuousLinearMap.inr ℂ E F)) w :=
  hH.hasFDerivAt.comp w (hasFDerivAt_prodMk_right z w)

/-- The Newton map `z ↦ z - L (H (z, w))` contracts distances by the factor `1 / 2`. -/
private theorem norm_newton_sub_le {H : E × F → E} {r_z : ℝ} {L : E →L[ℂ] E} {w : F}
    (hH : ∀ z ∈ closedBall (0 : E) r_z, DifferentiableAt ℂ H (z, w))
    (hDz : ∀ z ∈ closedBall (0 : E) r_z,
      ‖L.comp (fderiv ℂ (fun z' => H (z', w)) z) - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2)
    (z₁ : E) (hz₁ : z₁ ∈ closedBall (0 : E) r_z) (z₂ : E) (hz₂ : z₂ ∈ closedBall (0 : E) r_z) :
    ‖z₁ - L (H (z₁, w)) - (z₂ - L (H (z₂, w)))‖ ≤ 1 / 2 * ‖z₁ - z₂‖ := by
  have hd : ∀ z ∈ closedBall (0 : E) r_z, HasFDerivAt (fun z => z - L (H (z, w)))
      (ContinuousLinearMap.id ℂ E - L.comp (fderiv ℂ (fun z' => H (z', w)) z)) z := fun z hz =>
    (hasFDerivAt_id z).sub (L.hasFDerivAt.comp z
      (hasFDerivAt_partial_left (hH z hz)).differentiableAt.hasFDerivAt)
  refine (convex_closedBall (0 : E) r_z).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hd z hz).hasFDerivWithinAt) (fun z hz => ?_) hz₂ hz₁
  rw [norm_sub_rev]
  exact hDz z hz

/-- A continuous solution `φ` of `H (φ w, w) = 0` is smooth where `D_z H` is invertible. -/
private theorem contDiffAt_of_implicit [CompleteSpace E] [CompleteSpace F] {H : E × F → E}
    {φ : F → E} {w : F} (hH : ContDiffAt ℂ ⊤ H (φ w, w))
    (hinv : (fderiv ℂ (fun z' => H (z', w)) (φ w)).IsInvertible) (hφ : ContinuousAt φ w)
    (hzero : ∀ᶠ w' in 𝓝 w, H (φ w', w') = 0) : ContDiffAt ℂ ⊤ φ w := by
  let f : F × E → E := fun p => H (p.2, p.1)
  have hf : ContDiffAt ℂ ⊤ f (w, φ w) :=
    ContDiffAt.comp (w, φ w) hH (contDiffAt_snd.prodMk contDiffAt_fst)
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hpartial : HasFDerivAt (fun z' => H (z', w))
      (fderiv ℂ f (w, φ w) ∘L .inr ℂ F E) (φ w) :=
    (hf.differentiableAt htop).hasFDerivAt.comp (φ w) (hasFDerivAt_prodMk_right w (φ w))
  rw [hpartial.fderiv] at hinv
  refine (hf.contDiffAt_implicitFunction htop hinv).congr_of_eventuallyEq ?_
  have hpair : Tendsto (fun w' => (w', φ w')) (𝓝 w) (𝓝 (w, φ w)) :=
    (continuousAt_id.prodMk hφ).tendsto
  filter_upwards [hpair.eventually (hf.eventually_apply_eq_iff_implicitFunction htop hinv),
    hzero] with w' h h0
  exact (h.1 (h0.trans hzero.self_of_nhds.symm)).symm

/-- Implicit differentiation of `H (φ w, w) = 0`. -/
private theorem fderiv_comp_fderiv_eq_neg {H : E × F → E} {φ : F → E} {w : F}
    (hH : DifferentiableAt ℂ H (φ w, w)) (hφ : DifferentiableAt ℂ φ w)
    (hzero : ∀ᶠ w' in 𝓝 w, H (φ w', w') = 0) :
    (fderiv ℂ (fun z' => H (z', w)) (φ w)).comp (fderiv ℂ φ w) =
      -fderiv ℂ (fun w' => H (φ w, w')) w := by
  have hcomp : HasFDerivAt (fun w' => H (φ w', w'))
      ((fderiv ℂ H (φ w, w)).comp ((fderiv ℂ φ w).prod (ContinuousLinearMap.id ℂ F))) w :=
    HasFDerivAt.comp (f := fun w' => (φ w', w')) w hH.hasFDerivAt
      (hφ.hasFDerivAt.prodMk (hasFDerivAt_id w))
  have h0 := hcomp.fderiv.symm.trans
    ((EventuallyEq.fderiv_eq hzero).trans (fderiv_const_apply (0 : E)))
  rw [(hasFDerivAt_partial_left hH).fderiv, (hasFDerivAt_partial_right hH).fderiv,
    eq_neg_iff_add_eq_zero, ← h0]
  ext v
  simp [← map_add]

/-- **Implicit function theorem with explicit radii.** Let `H : E × F → E` be holomorphic on a
neighbourhood of `closedBall 0 r_z ×ˢ closedBall 0 r_w` with `H (0, 0) = 0`, and let `L` be
invertible with `‖L‖ ≤ M_L`. Suppose that `‖L ∘ D_z H (z, w) - id‖ ≤ 1 / 2` and
`‖D_w H (z, w)‖ ≤ M_w` on this product, and that `‖H (0, w)‖ ≤ r_z / (2 M_L)`. Then there is a
function `φ` such that
1. `φ 0 = 0`, and `φ w ∈ closedBall 0 r_z` with `H (φ w, w) = 0` for `w ∈ closedBall 0 r_w`;
2. `φ w` is the only zero of `H (·, w)` in `closedBall 0 r_z`;
3. `φ` is Lipschitz with the constant `2 M_L M_w`, and holomorphic on `ball 0 r_w`;
4. `D_z H (φ w, w) ∘ Dφ (w) = -D_w H (φ w, w)` for `w ∈ ball 0 r_w`;
5. `φ w` lies in every closed set that contains `0` and is preserved by `z ↦ z - L (H (z, w))`. -/
theorem exists_implicit_quant [CompleteSpace E] [CompleteSpace F] {H : E × F → E}
    {r_z r_w M_L M_w : ℝ} (hrz : 0 < r_z) (hrw : 0 < r_w) (hML : 0 < M_L) (hMw : 0 ≤ M_w)
    (hH_open : ∃ U : Set (E × F), IsOpen U ∧
      closedBall (0 : E) r_z ×ˢ closedBall (0 : F) r_w ⊆ U ∧ ContDiffOn ℂ ⊤ H U)
    (hH0 : H (0, 0) = 0)
    (L : E →L[ℂ] E) (hLunit : IsUnit L) (hL : ‖L‖ ≤ M_L)
    (hDz : ∀ z ∈ closedBall (0 : E) r_z, ∀ w ∈ closedBall (0 : F) r_w,
      ‖L.comp (fderiv ℂ (fun z' => H (z', w)) z) - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2)
    (hH0w : ∀ w ∈ closedBall (0 : F) r_w, ‖H (0, w)‖ ≤ r_z / (2 * M_L))
    (hDw : ∀ z ∈ closedBall (0 : E) r_z, ∀ w ∈ closedBall (0 : F) r_w,
      ‖fderiv ℂ (fun w' => H (z, w')) w‖ ≤ M_w) :
    ∃ φ : F → E,
      φ 0 = 0 ∧
      (∀ w ∈ closedBall (0 : F) r_w, φ w ∈ closedBall (0 : E) r_z ∧ H (φ w, w) = 0) ∧
      (∀ w ∈ closedBall (0 : F) r_w, ∀ z ∈ closedBall (0 : E) r_z, H (z, w) = 0 → z = φ w) ∧
      (∀ w₁ ∈ closedBall (0 : F) r_w, ∀ w₂ ∈ closedBall (0 : F) r_w,
        ‖φ w₁ - φ w₂‖ ≤ 2 * M_L * M_w * ‖w₁ - w₂‖) ∧
      ContDiffOn ℂ ⊤ φ (ball 0 r_w) ∧
      (∀ w ∈ ball (0 : F) r_w,
        (fderiv ℂ (fun z' => H (z', w)) (φ w)).comp (fderiv ℂ φ w) =
          -fderiv ℂ (fun w' => H (φ w, w')) w) ∧
      (∀ (S_E : Set E), IsClosed S_E → (0 : E) ∈ S_E → ∀ w ∈ closedBall (0 : F) r_w,
        (∀ z ∈ S_E ∩ closedBall (0 : E) r_z, z - L (H (z, w)) ∈ S_E) → φ w ∈ S_E) := by
  obtain ⟨U, hU, hU_sub, hH⟩ := hH_open
  have hcd : ∀ z ∈ closedBall (0 : E) r_z, ∀ w ∈ closedBall (0 : F) r_w,
      ContDiffAt ℂ ⊤ H (z, w) := fun z hz w hw => hH.contDiffAt (hU.mem_nhds (hU_sub ⟨hz, hw⟩))
  have hdiff : ∀ z ∈ closedBall (0 : E) r_z, ∀ w ∈ closedBall (0 : F) r_w,
      DifferentiableAt ℂ H (z, w) := fun z hz w hw => (hcd z hz w hw).differentiableAt (by simp)
  have hfix_iff : ∀ z w, z - L (H (z, w)) = z ↔ H (z, w) = 0 := fun z w => by
    obtain ⟨u, rfl⟩ := hLunit
    rw [sub_eq_self]
    exact (ContinuousLinearEquiv.unitsEquiv ℂ E u).map_eq_zero_iff
  have hlip := fun w hw =>
    norm_newton_sub_le (fun z hz => hdiff z hz w hw) fun z hz => hDz z hz w hw
  have hexists : ∀ w ∈ closedBall (0 : F) r_w, _ := fun w hw =>
    exists_fixedPoint_closedBall hrz.le (hlip w hw) (by
      rw [zero_sub, norm_neg]
      calc ‖L (H (0, w))‖ ≤ M_L * (r_z / (2 * M_L)) := L.le_of_opNorm_le_of_le hL (hH0w w hw)
        _ = r_z / 2 := by field_simp)
  choose! φ hφ_mem hφ_fix hφ_uniq hφ_closed using hexists
  have hφ_zero : ∀ w ∈ closedBall (0 : F) r_w, H (φ w, w) = 0 := fun w hw =>
    (hfix_iff _ _).1 (hφ_fix w hw)
  have hφ_uniq' : ∀ w ∈ closedBall (0 : F) r_w, ∀ z ∈ closedBall (0 : E) r_z,
      H (z, w) = 0 → z = φ w := fun w hw z hz h => hφ_uniq w hw z hz ((hfix_iff _ _).2 h)
  have hφ_lip : ∀ w₁ ∈ closedBall (0 : F) r_w, ∀ w₂ ∈ closedBall (0 : F) r_w,
      ‖φ w₁ - φ w₂‖ ≤ 2 * M_L * M_w * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ => by
    have hH_lip : ‖H (φ w₂, w₁) - H (φ w₂, w₂)‖ ≤ M_w * ‖w₁ - w₂‖ :=
      (convex_closedBall (0 : F) r_w).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hasFDerivAt_partial_right
          (hdiff _ (hφ_mem w₂ hw₂) w hw)).differentiableAt)
        (fun w hw => hDw _ (hφ_mem w₂ hw₂) w hw) hw₂ hw₁
    have h1 := hlip w₁ hw₁ _ (hφ_mem w₁ hw₁) _ (hφ_mem w₂ hw₂)
    have h2 : ‖L (H (φ w₂, w₁))‖ ≤ M_L * (M_w * ‖w₁ - w₂‖) := by
      rw [hφ_zero w₂ hw₂, sub_zero] at hH_lip
      exact L.le_of_opNorm_le_of_le hL hH_lip
    rw [hφ_fix w₁ hw₁, ← sub_add] at h1
    linarith [norm_sub_le (φ w₁ - φ w₂ + L (H (φ w₂, w₁))) (L (H (φ w₂, w₁))),
      congrArg norm (add_sub_cancel_right (φ w₁ - φ w₂) (L (H (φ w₂, w₁))))]
  have hsol : ∀ w ∈ ball (0 : F) r_w, ∀ᶠ w' in 𝓝 w, H (φ w', w') = 0 := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using
      hφ_zero w' (ball_subset_closedBall hw')
  have hφ_cd : ∀ w ∈ ball (0 : F) r_w, ContDiffAt ℂ ⊤ φ w := fun w hw => by
    have hw' := ball_subset_closedBall hw
    obtain ⟨e, he, -⟩ :=
      exists_clEquiv_of_norm_comp_sub_id_le hL (hDz _ (hφ_mem w hw') w hw') hLunit
    have hcont : ContinuousOn φ (closedBall 0 r_w) :=
      LipschitzOnWith.continuousOn (K := (2 * M_L * M_w).toNNReal) <|
        LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ => by
          rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
          exact hφ_lip w₁ hw₁ w₂ hw₂
    exact contDiffAt_of_implicit (hcd _ (hφ_mem w hw') w hw') ⟨e, he⟩
      (hcont.continuousAt (closedBall_mem_nhds_of_mem hw)) (hsol w hw)
  refine ⟨φ, ?_, fun w hw => ⟨hφ_mem w hw, hφ_zero w hw⟩, hφ_uniq', hφ_lip,
    fun w hw => (hφ_cd w hw).contDiffWithinAt, fun w hw => ?_,
    fun S hS h0 w hw hinv => hφ_closed w hw S hS h0 hinv⟩
  · exact (hφ_uniq' 0 (mem_closedBall_self hrw.le) 0 (mem_closedBall_self hrz.le) hH0).symm
  · have hw' := ball_subset_closedBall hw
    exact fderiv_comp_fderiv_eq_neg (hdiff _ (hφ_mem w hw') w hw')
      ((hφ_cd w hw).differentiableAt (by simp)) (hsol w hw)

end Percolation.Expansion
