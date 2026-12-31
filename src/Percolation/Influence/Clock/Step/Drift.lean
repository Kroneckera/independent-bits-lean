/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Bayes

/-!
# Joint drift under the ordinary step law

Integrate the likelihood-weighted comparison before separating the two potentials.
Only the label masses, weighted costs, ordinary bills and surprise mass need to be integrable.
In particular the child logarithms occur only in the pointwise hypothesis. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory Real

namespace Percolation.Influence.Clock.ClockNode

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The common form of both lower bounds: net label potential, cost and tangent correction. -/
private noncomputable def corrected (R B T U : ℝ) : ℝ :=
  R - T + ((B - 1) + (B - U)) / 2

private theorem integral_corrected {R B T U : X → ℝ}
    (iR : Integrable R μ) (iB : Integrable B μ) (iT : Integrable T μ) (iU : Integrable U μ)
    (hB : ∫ x, B x ∂μ = 1) :
    Integrable (fun x => corrected (R x) (B x) (T x) (U x)) μ ∧
      (∫ x, corrected (R x) (B x) (T x) (U x) ∂μ) =
        (∫ x, R x ∂μ) - (∫ x, T x ∂μ) + (1 - (∫ x, U x ∂μ)) / 2 := by
  have i₁ := iB.sub' (integrable_const 1)
  have i₂ : Integrable (fun x => (B x - 1) + (B x - U x)) μ := i₁.add (iB.sub iU)
  refine ⟨(iR.sub iT).add (i₂.div_const 2), ?_⟩
  unfold corrected
  rw [integral_add (iR.sub' iT) (i₂.div_const 2), integral_sub iR iT, integral_div,
    integral_add i₁ (iB.sub' iU), integral_sub iB (integrable_const 1), integral_sub iB iU,
    hB, integral_const, probReal_univ, one_smul, sub_self, zero_add]

private theorem integrate_corrected_pair {R B H U W S : X → ℝ}
    {F Z ρ c δ offset v K D₀ D₁ : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c)
    (iR : Integrable R μ) (iB : Integrable B μ) (iH : Integrable H μ) (iU : Integrable U μ)
    (iW : Integrable W μ) (iS : Integrable S μ) (hB : ∫ x, B x ∂μ = 1)
    (hR : F - K ≤ ∫ x, R x ∂μ) (hH : (∫ x, H x ∂μ) ≤ offset + v)
    (hU : (∫ x, U x ∂μ) ≤ 1 + δ) (hW : (∫ x, W x ∂μ) ≤ c)
    (h : ∀ᵐ x ∂μ, ρ * corrected (R x) (B x) (H x) (U x) +
      corrected (R x) (B x) (B x * (log Z / 2)) (B x * log c + W x / c) ≤
        D₀ * B x + D₁ * S x) :
    ρ * (F - offset - v - K - δ / 2) + (F - log Z / 2 - K - log c / 2) ≤
      D₀ + D₁ * (∫ x, S x ∂μ) := by
  obtain ⟨i₁, e₁⟩ := integral_corrected iR iB iH iU hB
  have iVol : Integrable (fun x => B x * log c + W x / c) μ :=
    (iB.mul_const _).add (iW.div_const _)
  obtain ⟨i₂, e₂⟩ := integral_corrected iR iB (iB.mul_const (log Z / 2)) iVol hB
  rw [integral_mul_const, integral_add (iB.mul_const _) (iW.div_const _), integral_mul_const,
    integral_div, hB, one_mul, one_mul] at e₂
  have hle := integral_mono_ae ((i₁.const_mul ρ).add i₂) ((iB.const_mul D₀).add (iS.const_mul D₁)) h
  rw [integral_add' (i₁.const_mul _) i₂, integral_const_mul, e₁, e₂,
    integral_add' (iB.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul,
    hB, mul_one] at hle
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hρ) ?_) hle
  · linarith only [hR, hH, hU]
  · linarith only [hR, (div_le_one hc).mpr hW]

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V}

private theorem Admissible.corrected_pair_le {n : ClockNode M G a b} {o : Observation L E}
    (h : n.Admissible o) {Z Z' ρ age ζ c D₀ D₁ : ℝ} {k : L → ℝ}
    (hZ : 0 < Z) (hZ' : 0 ≤ Z') (hpos : 0 < n.mass o → 0 < Z') (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hD₁ : 0 ≤ D₁) (hS : 0 ≤ n.surpriseMass o)
    (hcost : ∀ j, 0 < n.labelMass o j → log (o.factor j / o.exposure.keep (M.edge j)) ≤
      age + k j)
    (hchild : ∀ hB : 0 < n.mass o,
      let F' := M.potF G (h.node hB).state (h.node hB).post
      n.mass o * (ρ * (F' - ζ) + (F' - log Z' / 2)) ≤ D₀ * n.mass o + D₁ * n.surpriseMass o) :
    let R := ∑ j, n.labelMass o j * (log (n.state.rate (M.edge j) / n.density j) - k j)
    ρ * corrected R (n.mass o) (n.mass o * age) (exp (2 * ζ)) +
      corrected R (n.mass o) (n.mass o * (log Z / 2))
        (n.mass o * log c + exp (2 * age) * Z' / Z / c) ≤
          D₀ * n.mass o + D₁ * n.surpriseMass o := by
  intro R
  let D := D₀ * n.mass o + D₁ * n.surpriseMass o
  have hD : n.mass o * (D / n.mass o) ≤ D := by
    rcases h.mass_nonneg.eq_or_lt with hz | hp
    · unfold D
      rw [← hz, zero_mul, mul_zero, zero_add]
      exact mul_nonneg hD₁ hS
    · exact (mul_div_cancel₀ _ hp.ne').le
  have hp := h.joint_drift_pointwise hZ hZ' hpos hρ hc hcost (ζ := ζ) (D := D / n.mass o)
    fun hB => (le_div_iff₀' hB).mpr (hchild hB)
  have collapse (t : ℝ) : (∑ j, n.labelMass o j *
      (log (n.state.rate (M.edge j) / n.density j) - t - k j)) = R - n.mass o * t := by
    unfold R
    rw [n.mass_eq_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [sub_right_comm, mul_sub _ _ t]
  rw [collapse age, collapse (log Z / 2)] at hp
  refine le_trans (le_of_eq ?_) (hp.trans hD)
  unfold corrected
  ring

variable (n : ClockNode M G a b) {o : X → Observation L E} {k : X → L → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integral_net_potential {K : ℝ}
    (iA : ∀ j, Integrable (fun x => n.labelMass (o x) j) μ)
    (iAk : ∀ j, Integrable (fun x => n.labelMass (o x) j * k x j) μ)
    (hA : ∀ j, (∫ x, n.labelMass (o x) j ∂μ) = n.post j)
    (hK : (∫ x, ∑ j, n.labelMass (o x) j * k x j ∂μ) ≤ K) :
    Integrable (fun x => ∑ j, n.labelMass (o x) j *
      (log (n.state.rate (M.edge j) / n.density j) - k x j)) μ ∧
    M.potF G n.state n.post - K ≤ ∫ x, ∑ j, n.labelMass (o x) j *
      (log (n.state.rate (M.edge j) / n.density j) - k x j) ∂μ := by
  have iP (j : L) (_ : j ∈ univ) := (iA j).mul_const (log (n.state.rate (M.edge j) / n.density j))
  have iC := integrable_finsetSum univ fun j _ => iAk j
  simp only [mul_sub, sum_sub_distrib]
  refine ⟨(integrable_finsetSum univ iP).sub iC, ?_⟩
  rw [integral_sub (integrable_finsetSum univ iP) iC, integral_finsetSum univ iP,
    n.potF_eq_sum_density]
  simp only [integral_mul_const, hA]
  exact sub_le_sub_left hK _

/-- Integrate a joint child bound over the ordinary step law. The comparison uses marginal
label identities and bounds on the mean age, weighted log cost and two ordinary bills.
No integrability of the child potential or of a separate logarithm is required. -/
theorem joint_drift_integral {age Z' ζ : X → ℝ} {Z ρ c δ offset v K D₀ D₁ : ℝ}
    (hZ : 0 < Z) (hρ : 0 ≤ ρ) (hc : 0 < c) (hD₁ : 0 ≤ D₁)
    (hadm : ∀ᵐ x ∂μ, n.Admissible (o x)) (hZ' : ∀ᵐ x ∂μ, 0 ≤ Z' x)
    (hpos : ∀ᵐ x ∂μ, 0 < n.mass (o x) → 0 < Z' x)
    (hS : ∀ᵐ x ∂μ, 0 ≤ n.surpriseMass (o x))
    (hcost : ∀ᵐ x ∂μ, ∀ j, 0 < n.labelMass (o x) j →
      log ((o x).factor j / (o x).exposure.keep (M.edge j)) ≤ age x + k x j)
    (hchild : ∀ᵐ x ∂μ, ∀ (h : n.Admissible (o x)) (hB : 0 < n.mass (o x)),
      let F' := M.potF G (h.node hB).state (h.node hB).post
      n.mass (o x) * (ρ * (F' - ζ x) + (F' - log (Z' x) / 2)) ≤
        D₀ * n.mass (o x) + D₁ * n.surpriseMass (o x))
    (iA : ∀ j, Integrable (fun x => n.labelMass (o x) j) μ)
    (iAk : ∀ j, Integrable (fun x => n.labelMass (o x) j * k x j) μ)
    (iAge : Integrable (fun x => n.mass (o x) * age x) μ)
    (iVol : Integrable (fun x => exp (2 * age x) * Z' x / Z) μ)
    (iLoss : Integrable (fun x => exp (2 * ζ x)) μ)
    (iS : Integrable (fun x => n.surpriseMass (o x)) μ)
    (hA : ∀ j, (∫ x, n.labelMass (o x) j ∂μ) = n.post j)
    (hLoss : (∫ x, exp (2 * ζ x) ∂μ) ≤ 1 + δ)
    (hVol : (∫ x, exp (2 * age x) * Z' x / Z ∂μ) ≤ c)
    (hAge : (∫ x, n.mass (o x) * age x ∂μ) ≤ offset + v)
    (hK : (∫ x, ∑ j, n.labelMass (o x) j * k x j ∂μ) ≤ K) :
    let F := M.potF G n.state n.post
    ρ * (F - offset - v - K - δ / 2) + (F - log Z / 2 - K - log c / 2) ≤
      D₀ + D₁ * (∫ x, n.surpriseMass (o x) ∂μ) := by
  have iB : Integrable (fun x => n.mass (o x)) μ := by
    simp only [mass_eq_sum]
    exact integrable_finsetSum univ fun j _ => iA j
  have hB : (∫ x, n.mass (o x) ∂μ) = 1 := by
    simp only [mass_eq_sum, integral_finsetSum univ (fun j _ => iA j), hA, n.post_sum]
  obtain ⟨iR, hR⟩ := n.integral_net_potential iA iAk hA hK
  refine integrate_corrected_pair hρ hc iR iB iAge iLoss iVol iS hB hR hAge hLoss hVol ?_
  filter_upwards [hadm, hZ', hpos, hS, hcost, hchild] with x h hz hp hs hk hd
  exact h.corrected_pair_le hZ hz hp hρ hc hD₁ hs hk (hd h)

end Percolation.Influence.Clock.ClockNode
