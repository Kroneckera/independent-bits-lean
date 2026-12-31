/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Node

/-!
# Updating the public and hidden posterior densities

An exposure contracts the observed edges and discharges the positive requirements they
satisfy. For a fixed transcript the same likelihood multiplier acts on the public label
and every history with that label. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset BernoulliCube

namespace Percolation.Influence.Clock.ClockNode

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V}
  (n : ClockNode M G a b) (d : Exposure E) (c : L → ℝ)

/-- Likelihood of a transcript with label multipliers `c`, relative to the ordinary step. -/
noncomputable def likelihood : ℝ :=
  ∑ j, n.density j * c j * M.labelProb G (d.child G n.state) j

/-- Expansion of the transcript likelihood. -/
theorem likelihood_def : n.likelihood d c =
    ∑ j, n.density j * c j * M.labelProb G (d.child G n.state) j := rfl

open Classical in
/-- Unnormalized hidden density, pushed forward along the exposure. -/
noncomputable def advanceDensity (arm : Bool) (η : ArmState L V E) : ℝ :=
  ∑ γ : ArmState L V E with γ.advance d.opened = η ∧ ∀ e ∈ γ.closed, d.opened e = false,
    n.armDensity arm γ * c γ.label

/-- Sum a test of the updated history without first forming the pushforward. -/
theorem sum_advanceDensity (arm : Bool) (f : ArmState L V E → ℝ) :
    open scoped Classical in
    ∑ η, n.advanceDensity d c arm η * f η =
      ∑ γ : ArmState L V E with ∀ e ∈ γ.closed, d.opened e = false,
        n.armDensity arm γ * c γ.label * f (γ.advance d.opened) := by
  classical
  simp only [advanceDensity, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun γ _ => ?_
  simp only [ite_and, ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

variable {n d c}

/-- Every contributing history is compatible after the update. -/
theorem advanceDensity_compatible {arm : Bool} {η : ArmState L V E}
    (h : 0 < n.advanceDensity d c arm η) :
    η.Compatible M G (d.child G n.state).eqv arm (if arm then b else a) := by
  classical
  unfold advanceDensity at h
  obtain ⟨γ, hγ, hp⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨rfl, hd⟩ := (mem_filter.mp hγ).2
  have hg := (n.armDensity_nonneg arm γ).lt_of_ne (left_ne_zero_of_mul hp).symm
  exact (n.compatible arm γ hg).advance hd

/-- Public and hidden masses on a completion agree after a valid exposure. -/
theorem advanceDensity_coupling (n : ClockNode M G a b) (hd : d.Valid n.state) (c : L → ℝ)
    (arm : Bool) (j : L) (ω : E → Bool)
    (hω : ∀ e, (d.child G n.state).rate e = 0 → ω e = false) :
    open scoped Classical in
    (if M.labelEvent G (d.child G n.state) j ω then n.density j * c j else 0) =
      ∑ η : ArmState L V E with η.label = j,
        if η.Interior ω ∧ η.Success G (d.child G n.state).eqv (if arm then b else a) ω then
          n.advanceDensity d c arm η else 0 := by
  classical
  let t := if arm then b else a
  let f (η : ArmState L V E) : ℝ :=
    if η.label = j ∧ η.Interior ω ∧ η.Success G (d.child G n.state).eqv t ω then 1 else 0
  have eq : (∑ η : ArmState L V E with η.label = j,
        if η.Interior ω ∧ η.Success G (d.child G n.state).eqv t ω then
          n.advanceDensity d c arm η else 0) = ∑ η, n.advanceDensity d c arm η * f η := by
    rw [sum_filter]
    exact sum_congr rfl fun η _ => by simp only [f, ite_and, mul_ite, mul_one, mul_zero]
  rw [eq, sum_advanceDensity, M.labelEvent_child, ← zero_mul (c j), ← ite_mul,
    n.armWeight_coupling arm j _ (hd.support hω), sum_mul, sum_filter, sum_filter]
  refine sum_congr rfl fun γ _ => ?_
  rw [γ.interior_sup]
  by_cases hx : ∀ e ∈ γ.closed, d.opened e = false
  · rcases (n.armDensity_nonneg arm γ).eq_or_lt with hz | hp
    · simp [← hz]
    · have hcut := (n.compatible arm γ hp).cut d.opened ω hx
      by_cases hj : γ.label = j
      · simp only [f, t, hj, hcut, ArmState.advance_label, Exposure.child_eqv, true_and]
        simp only [and_iff_right hx, ite_eq_left hx, ite_true, ite_mul, mul_ite, mul_one,
          mul_zero, zero_mul]
        rfl
      · simp [f, hj]
  · simp [hx]

/-- Update a node on any transcript of positive likelihood which keeps the designated
edge at positive rate. No assertion about off-support configurations is needed. -/
noncomputable def child (n : ClockNode M G a b) (d : Exposure E) (c : L → ℝ)
    (hd : d.Valid n.state) (hc : ∀ j, 0 ≤ c j) (hB : 0 < n.likelihood d c)
    (hkeep : ∀ j, 0 < n.density j * c j * M.labelProb G (d.child G n.state) j →
      0 < (d.child G n.state).rate (M.edge j)) : ClockNode M G a b where
  state := d.child G n.state
  rate_nonneg := hd.nonneg n.rate_nonneg
  density j := n.density j * c j / n.likelihood d c
  density_nonneg j := div_nonneg (mul_nonneg (n.density_nonneg j) (hc j)) hB.le
  normalized := by
    simp only [div_mul_eq_mul_div, ← sum_div]
    exact div_self hB.ne'
  support j h := by
    rw [div_mul_eq_mul_div] at h
    exact hkeep j ((div_pos_iff_of_pos_right hB).mp h)
  armDensity arm γ := n.advanceDensity d c arm γ / n.likelihood d c
  armDensity_nonneg arm γ := div_nonneg (sum_nonneg fun η _ =>
    mul_nonneg (n.armDensity_nonneg arm η) (hc η.label)) hB.le
  compatible _ _ h := advanceDensity_compatible ((div_pos_iff_of_pos_right hB).mp h)
  armWeight_coupling arm j ω hω := by
    classical
    simpa only [ite_div, zero_div, sum_div] using congrArg (· / n.likelihood d c)
      (n.advanceDensity_coupling hd c arm j ω hω)

end Percolation.Influence.Clock.ClockNode
