/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Kernel

/-!
# Bayes' formula and the joint drift on one transcript

The likelihood times the child potential is a sum over the unnormalized label masses.
Two tangent bounds on its entropy term pay for a loss and a change of volume. The resulting
comparison needs no child at a transcript of zero likelihood. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset Real

namespace Percolation.Influence.Clock.ClockNode

variable {L V E T : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {M : ClockModel L V E T} {G : Network V E} {a b : V} {n : ClockNode M G a b}
  {o : Observation L E}

/-- Bayes' formula for the public potential, with the normalization term outside the sum. -/
theorem Admissible.mass_mul_potF_eq (h : n.Admissible o) (hB : 0 < n.mass o) :
    n.mass o * M.potF G (h.node hB).state (h.node hB).post =
      (∑ j, n.labelMass o j * (log (n.state.rate (M.edge j) / n.density j) -
        log (o.factor j / o.exposure.keep (M.edge j)))) + n.mass o * log (n.mass o) := by
  have hsum : n.mass o * log (n.mass o) = ∑ j, n.labelMass o j * log (n.mass o) := by
    rw [← sum_mul, ← n.mass_eq_sum]
  rw [(h.node hB).potF_eq_sum_density, mul_sum, hsum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h.mass_mul_post hB, ← mul_add]
  rcases (h.labelMass_nonneg j).eq_or_lt with hz | hj
  · rw [← hz, zero_mul, zero_mul]
  have hdc : n.density j * o.factor j ≠ 0 := left_ne_zero_of_mul hj.ne'
  have hkr : o.exposure.keep (M.edge j) * n.state.rate (M.edge j) ≠ 0 := (h.keep j hj).ne'
  apply congrArg (n.labelMass o j * ·)
  change log (o.exposure.keep (M.edge j) * n.state.rate (M.edge j) /
    (n.density j * o.factor j / n.mass o)) = _
  have hd := left_ne_zero_of_mul hdc
  have hf := right_ne_zero_of_mul hdc
  have hk := left_ne_zero_of_mul hkr
  have hr := right_ne_zero_of_mul hkr
  rw [log_div hkr (div_ne_zero hdc hB.ne'), log_mul hk hr, log_div hdc hB.ne',
    log_mul hd hf, log_div hr hd, log_div hf hk]
  ring

private theorem entropy_tangent {B u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    B - u ≤ B * log B - B * log u := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hB)) hB.le
  rw [log_div hu.ne' hB.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hB.ne', mul_one] at h
  simpa only [neg_sub] using neg_le_neg h

private theorem joint_drift_pos {B F S age ζ Z Z' c ρ : ℝ} (hB : 0 < B) (hZ : 0 < Z)
    (hZ' : 0 < Z') (hc : 0 < c) (hρ : 0 ≤ ρ) (hS : S + B * log B ≤ B * F) :
    ρ * S + (S + B * (age - log Z / 2)) + ρ / 2 * ((B - 1) + (B - exp (2 * ζ))) +
      ((B - 1) + (B - B * log c - exp (2 * age) * Z' / Z / c)) / 2 ≤
        B * (ρ * (F - ζ) + (F - log Z' / 2)) := by
  have h₁ := self_sub_one_le_mul_log hB.le
  have hζ := entropy_tangent hB (exp_pos (2 * ζ))
  rw [log_exp] at hζ
  have hvol := entropy_tangent hB (div_pos (div_pos (mul_pos (exp_pos (2 * age)) hZ') hZ) hc)
  rw [log_div (by positivity) hc.ne', log_div (by positivity) hZ.ne',
    log_mul (exp_pos _).ne' hZ'.ne', log_exp] at hvol
  have hF : S + ((B - 1) + (B - exp (2 * ζ))) / 2 ≤ B * (F - ζ) := by
    linarith only [h₁, hζ, hS]
  have hV : S + B * (age - log Z / 2) +
      ((B - 1) + (B - B * log c - exp (2 * age) * Z' / Z / c)) / 2 ≤
      B * (F - log Z' / 2) := by
    linarith only [h₁, hvol, hS]
  linarith only [mul_le_mul_of_nonneg_left hF hρ, hV]

/-- A bound on a joint child potential gives a comparison using only parent log ratios,
weighted costs and ordinary exponential moments. Zero likelihood needs no child bound. -/
theorem Admissible.joint_drift_pointwise (h : n.Admissible o)
    {Z Z' ρ age ζ c D : ℝ} {k : L → ℝ} (hZ : 0 < Z) (hZ' : 0 ≤ Z')
    (hpos : 0 < n.mass o → 0 < Z') (hρ : 0 ≤ ρ) (hc : 0 < c)
    (hcost : ∀ j, 0 < n.labelMass o j → log (o.factor j / o.exposure.keep (M.edge j)) ≤
      age + k j)
    (hchild : ∀ hB : 0 < n.mass o,
      let F' := M.potF G (h.node hB).state (h.node hB).post
      ρ * (F' - ζ) + (F' - log Z' / 2) ≤ D) :
    ρ * (∑ j, n.labelMass o j * (log (n.state.rate (M.edge j) / n.density j) - age - k j)) +
      (∑ j, n.labelMass o j * (log (n.state.rate (M.edge j) / n.density j) - log Z / 2 - k j)) +
      ρ / 2 * ((n.mass o - 1) + (n.mass o - exp (2 * ζ))) +
      ((n.mass o - 1) + (n.mass o - n.mass o * log c - exp (2 * age) * Z' / Z / c)) / 2 ≤
        n.mass o * D := by
  rcases h.mass_nonneg.eq_or_lt with hz | hB
  · have hzero (j : L) : n.labelMass o j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ => h.labelMass_nonneg i).mp
        ((n.mass_eq_sum o).symm.trans hz.symm) j (mem_univ j)
    simp only [hzero, ← hz, zero_mul, sum_const_zero, mul_zero, zero_add, sub_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (add_nonpos (by simp) (sub_nonpos.mpr (exp_pos _).le)))
      (div_nonpos_of_nonpos_of_nonneg (add_nonpos (by simp) (sub_nonpos.mpr (by positivity)))
        zero_le_two)
  have shift : (∑ j, n.labelMass o j *
      (log (n.state.rate (M.edge j) / n.density j) - log Z / 2 - k j)) =
      (∑ j, n.labelMass o j * (log (n.state.rate (M.edge j) / n.density j) - age - k j)) +
        n.mass o * (age - log Z / 2) := by
    rw [n.mass_eq_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [shift]
  refine le_trans (joint_drift_pos hB hZ (hpos hB) hc hρ ?_)
    (mul_le_mul_of_nonneg_left (hchild hB) hB.le)
  rw [h.mass_mul_potF_eq hB]
  refine add_le_add_left (sum_le_sum fun j _ => ?_) _
  rcases (h.labelMass_nonneg j).eq_or_lt with hz | hj
  · rw [← hz, zero_mul, zero_mul]
  rw [sub_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hcost j hj) _) hj.le

end Percolation.Influence.Clock.ClockNode
