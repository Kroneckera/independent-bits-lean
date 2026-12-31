/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.BaseCharge
public import Percolation.Influence.Clock.Step.TickScore

/-!
# Exact charge integrals for one hidden history

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}
variable {p : DelayParameters} {h θ τ : ℝ} {all : Bool}
  {miss : Bool → L → ℝ → List (E × ℝ) → ℝ}
  {z : Bool} {γ : ArmState L V E}

omit [DecidableEq V]

/-- Measurability of the conditional log-surprise, with zero mass outside the support. -/
theorem Selection.measurable_residualCharge (H : Selection t M nd.state U) (z : Bool)
    (γ : ArmState L V E) : Measurable (nd.residualCharge t U z γ) := by
  have hS := H.measurable_historyMass z γ
  have hI := H.measurable_interiorMass z γ
  have heq : nd.residualCharge t U z γ = fun x =>
      nd.historyMass (observe t M nd.state U x) z γ * -Real.log
        (nd.historyMass (observe t M nd.state U x) z γ /
          nd.interiorMass (observe t M nd.state U x) z γ) := by
    funext x
    dsimp only [ClockNode.residualCharge]
    rcases eq_or_ne (nd.interiorMass (observe t M nd.state U x) z γ) 0 with hz | hz
    · have hh : nd.historyMass (observe t M nd.state U x) z γ = 0 := by
        rw [ClockNode.historyMass, hz, zero_mul]
      simp only [hh, zero_mul]
    · have hq : nd.residualSuccess (observe t M nd.state U x) z γ =
          nd.historyMass (observe t M nd.state U x) z γ /
            nd.interiorMass (observe t M nd.state U x) z γ := by
        rw [ClockNode.historyMass, mul_div_cancel_left₀ _ hz]
      rw [hq]
  rw [heq]
  exact hS.mul (hS.div hI).log.neg

/-- Integral of the weighted log-surprise over the joint reference experiment. -/
theorem Selected.baseCharge_residual (sel : Selected nd H) (z : Bool) (γ : ArmState L V E) :
    (∫⁻ x, baseCharge t nd.state.rate (nd.residualCharge t U z γ) x ∂t.base) =
      ENNReal.ofReal (∫ y, nd.residualCharge t U z γ y ∂t.law nd.state.rate) := by
  have hH : Integrable (fun x => nd.historyMass (observe t M nd.state U x) z γ)
      (t.law nd.state.rate) :=
    ⟨(H.measurable_historyMass z γ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (sel.admissible.mono fun _ hx =>
        hx.historyMass_nonneg z γ)).mpr
        ((sel.lintegral_historyMass z γ).trans_lt ENNReal.ofReal_lt_top)⟩
  have hI : Integrable (fun x => nd.interiorMass (observe t M nd.state U x) z γ)
      (t.law nd.state.rate) :=
    ⟨(H.measurable_interiorMass z γ).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (sel.admissible.mono fun _ hx =>
        hx.interiorMass_nonneg z γ)).mpr
        ((H.lintegral_interiorMass_le z γ).trans_lt ENNReal.ofReal_lt_top)⟩
  have hint : Integrable (nd.residualCharge t U z γ) (t.law nd.state.rate) :=
    ClockNode.integrable_history_surprise sel.admissible hH hI
  have hnn : 0 ≤ᵐ[t.law nd.state.rate] nd.residualCharge t U z γ :=
    sel.admissible.mono fun x hx =>
      mul_nonneg (hx.historyMass_nonneg z γ)
        (neg_nonneg.mpr (Real.log_nonpos (hx.residualSuccess_mem_Icc z γ).1
          (hx.residualSuccess_mem_Icc z γ).2))
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact lintegral_baseCharge H.alpha nd.rate_nonneg (H.measurable_residualCharge z γ)

/-- The mass part integrates to the original weight of the hidden history. -/
theorem Selected.baseCharge_mass (sel : Selected nd H) (z : Bool) (γ : ArmState L V E) :
    (∫⁻ x, baseCharge t nd.state.rate (fun y => nd.historyMass (observe t M nd.state U y) z γ) x
      ∂t.base) = ENNReal.ofReal (nd.armWeight z γ) :=
  Eq.trans (lintegral_baseCharge H.alpha nd.rate_nonneg (H.measurable_historyMass z γ))
    (sel.lintegral_historyMass z γ)

/-- An arm's integrable duration dominates the contribution of each hidden history. -/
theorem Selected.integrable_history_duration (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (z : Bool) (γ : ArmState L V E) :
    Integrable (fun x => nd.historyMass (observe t M nd.state U x) z γ * x.1.2.1)
      (t.law nd.state.rate) := by
  refine Integrable.mono' (sel.integrable_mass_mul_duration hon)
    ((H.measurable_historyMass z γ).mul measurable_fst.snd.fst).aestronglyMeasurable ?_
  filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
  have hd : 0 ≤ x.1.2.1 := hy.1.duration_nonneg H.cut
  have hle : nd.historyMass (observe t M nd.state U x) z γ ≤
      nd.mass (observe t M nd.state U x) := by
    rw [← hx.historyMass_sum z]
    exact Finset.single_le_sum (fun γ' _ => hx.historyMass_nonneg z γ') (Finset.mem_univ γ)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hx.historyMass_nonneg z γ) hd)]
  exact mul_le_mul_of_nonneg_right hle hd

end Percolation.Influence.Clock
