/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.DoubleDiamond.Bands

/-!
# The opposite-band inequality for laws of increasing maps

Let `Λ` be the band pair of a law `ν` of an increasing map of independent bits into the double
diamond. Take a decreasing function `ψ` with values in `[0, 1]` on the band `i`, and on the other
band the step at `θ = lowerEnd ν (!i) + Λ i ψ`. Harris' inequality for the two and the tent with the
top at `θ` bound the integral of `t ψ(t)` over the band `i` from below by a linear function of the
integral of `ψ` (`IsBandPair.defect_le_of_antitone`).

Let `P` be the slope of this function. If `ψ` is close to the step at `P`, the integral of `t ψ(t)`
is by the tent with the top at `P` not much larger than this bound. So both defects together are at
most the slack minus the squared difference of the covariances, up to the error of `ψ`
(`IsBandPair.defect_add_defect_le`). For the step at `P` there is no error, and the slack is at
least the squared difference of the covariances, as long as `P` lies in `[0, 1]`
(`IsBandPair.sq_le_slack`). Otherwise one covariance is much larger than the other, and the slack is
nonnegative for trivial reasons (`IsBandPair.slack_nonneg`).

See `GUIDE.md` §4.7.
-/

@[expose] public section

namespace PosetLaws.DoubleDiamond.IsBandPair

variable {ν : DoubleDiamond → ℝ} {Λ : Bool → (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : IsBandPair ν Λ)
include h

omit h in
/-- The integral of a step times the variable. -/
theorem map_mul_step (i : Bool) (θ : ℝ) :
    Λ i (fun t => t * step θ t) = θ * Λ i (step θ) - Λ i fun t => max (θ - t) 0 := by
  have e : (fun t => t * step θ t) = θ • step θ - fun t => max (θ - t) 0 :=
    funext (mul_step_eq θ)
  rw [e, map_sub, map_smul, smul_eq_mul]

/-- The integral of the positive part of `θ - t`, by the integral of the tent. -/
private theorem map_max_sub (i : Bool) (θ : ℝ) :
    Λ i (fun t => max (θ - t) 0) = θ * ν (.upper i) - Λ i (tent θ) := by
  have e : (fun t => max (θ - t) 0) = θ • (fun t => 1 - t) - tent θ := by
    ext t
    simp [tent_eq]
  rw [e, map_sub, map_smul, smul_eq_mul, h.map_one_sub]

/-- The integral of the positive part of `θ - t`, by the defect. -/
theorem mul_map_max_sub (i : Bool) (θ : ℝ) :
    bandMass ν (!i) * Λ i (fun t => max (θ - t) 0) =
      bandMass ν (!i) * (θ * ν (.upper i)) - (1 - θ) * (upperEnd ν i * ν .bot) -
        θ * (lowerEnd ν i * ν .top) + defect ν Λ i θ := by
  rw [h.map_max_sub, defect, one_sub_lowerEnd_sub_upperEnd h.mem_simplex.2]
  ring

/-- **The line.** Harris' inequality for a decreasing function `ψ` of the levels of the band `i` and
a step in the other band, with the tent of the other band. -/
theorem defect_le_of_antitone (i : Bool) {ψ : ℝ → ℝ} (hψ : Antitone ψ)
    (hψ01 : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) :
    tiltedMass ν i * (lowerEnd ν (!i) + Λ i ψ) - (1 - lowerEnd ν (!i)) * ν .bot +
        defect ν Λ (!i) (lowerEnd ν (!i) + Λ i ψ) ≤
      bandMass ν i * Λ i fun t => t * ψ t := by
  have h1 := h.mem_simplex.2
  have h2 := h.cut i hψ (antitone_step (lowerEnd ν (!i) + Λ i ψ)) hψ01 (step_mem_Icc _)
  have h3 := h.mul_map_max_sub (!i) (lowerEnd ν (!i) + Λ i ψ)
  have h4 := tiltedMass_eq h1 (!i)
  have h5 := one_sub_lowerEnd_sub_upperEnd h1 (!i)
  rw [map_mul_step] at h2
  rw [Bool.not_not] at h3 h4 h5
  generalize lowerEnd ν (!i) + Λ i ψ = θ at *
  have h6 : θ * lowerEnd ν i + Λ (!i) (fun t => max (θ - t) 0) - ν .bot ≤
      Λ i fun t => t * ψ t := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (h.bandMass_nonneg i)
  linear_combination h7 + θ * h4 - h3 - ν .bot * h5

/-- **Both bands together.** Let `P` be the slope of the line of the band `i`, and let the
decreasing function `ψ` be as good as the step at `P` up to the error `e`. Then both defects
together are at most the slack minus the squared difference of the covariances, up to the integral
of `e`. -/
theorem defect_add_defect_le (i : Bool) {P : ℝ} (hP : bandMass ν i * P = tiltedMass ν i)
    {ψ e : ℝ → ℝ} (hψ : Antitone ψ) (hψ01 : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) 1, t * ψ t ≤ P * ψ t - max (P - t) 0 + e t) :
    bandMass ν (!i) * defect ν Λ (!i) (lowerEnd ν (!i) + Λ i ψ) + bandMass ν i * defect ν Λ i P ≤
      slack ν - (upperCov ν - lowerCov ν) ^ 2 + bandMass ν (!i) * (bandMass ν i * Λ i e) := by
  have h2 : Λ i (fun t => t * ψ t) ≤ P * Λ i ψ - Λ i (fun t => max (P - t) 0) + Λ i e := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub, ← map_add]
    exact h.mono i he
  have h3 := mul_le_mul_of_nonneg_left ((h.defect_le_of_antitone i hψ hψ01).trans
    (mul_le_mul_of_nonneg_left h2 (h.bandMass_nonneg i))) (h.bandMass_nonneg (!i))
  have h4 := h.mul_map_max_sub i P
  have h5 := slack_sub_sq_eq h.mem_simplex.2 i
  rw [← hP] at h3 h5
  linear_combination h3 - bandMass ν i * h4 - h5

/-- The squared difference of the covariances and the defect of the band `i` are paid by the
slack. -/
theorem sq_add_defect_le_slack (i : Bool) {P : ℝ} (hP : bandMass ν i * P = tiltedMass ν i) :
    (upperCov ν - lowerCov ν) ^ 2 + bandMass ν i * defect ν Λ i P ≤ slack ν := by
  have h2 := h.defect_add_defect_le i hP (e := 0) (antitone_step P) (step_mem_Icc P)
    fun t _ => (mul_step_eq P t).trans_le (by simp)
  have h3 : 0 ≤ bandMass ν (!i) * defect ν Λ (!i) (lowerEnd ν (!i) + Λ i (step P)) := by
    have h4 := h.lowerEnd_add_mem_Icc i (step_mem_Icc P)
    obtain ⟨h5, h6⟩ := h.ends_nonneg (!i)
    exact mul_nonneg (h.bandMass_nonneg _)
      (h.defect_nonneg _ ⟨h5.trans h4.1, by linarith [h4.2]⟩)
  rw [map_zero, mul_zero, mul_zero] at h2
  linarith

/-- The slack is at least the squared difference of the covariances if the corrected mass of
`lower i` lies between `0` and the mass of the band. -/
theorem sq_le_slack (i : Bool) (h0 : 0 ≤ tiltedMass ν i) (h1 : tiltedMass ν i ≤ bandMass ν i)
    (hM : 0 < bandMass ν i) : (upperCov ν - lowerCov ν) ^ 2 ≤ slack ν := by
  have h2 := h.sq_add_defect_le_slack i (mul_div_cancel₀ (tiltedMass ν i) hM.ne')
  have h3 := h.defect_nonneg i (θ := tiltedMass ν i / bandMass ν i)
    ⟨div_nonneg h0 hM.le, (div_le_one hM).2 h1⟩
  linarith [mul_nonneg hM.le h3]

/-- The slack of a law of an increasing map of independent bits is nonnegative. -/
theorem slack_nonneg : 0 ≤ slack ν := by
  obtain ⟨h0, h1⟩ := h.mem_simplex
  obtain ⟨ha, hb⟩ := h.ends_nonneg false
  rcases le_or_gt (ν (.lower false)) (upperCov ν - lowerCov ν) with h2 | h2
  · rw [slack_eq_of_lower h1 false]
    have := h0 (.lower false)
    exact add_nonneg (add_nonneg (mul_nonneg (h0 _) (add_nonneg (h0 _) (h0 _)))
      (mul_nonneg ha (this.trans h2))) (mul_nonneg (h0 _) (sub_nonneg.2 h2))
  rcases le_or_gt (ν (.upper false)) (lowerCov ν - upperCov ν) with h3 | h3
  · rw [slack_eq_of_upper h1 false]
    have := h0 (.upper false)
    exact add_nonneg (add_nonneg (mul_nonneg (h0 _) (add_nonneg (h0 _) (h0 _)))
      (mul_nonneg hb (this.trans h3))) (mul_nonneg (h0 _) (sub_nonneg.2 h3))
  · have h4 : 0 < tiltedMass ν false := by unfold tiltedMass; linarith
    have h5 : tiltedMass ν false < bandMass ν false := by unfold tiltedMass bandMass; linarith
    exact (sq_nonneg _).trans (h.sq_le_slack false h4.le h5.le (h4.trans h5))

end PosetLaws.DoubleDiamond.IsBandPair
