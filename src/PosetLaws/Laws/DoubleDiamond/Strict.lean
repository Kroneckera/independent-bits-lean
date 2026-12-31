/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.DoubleDiamond.TwoSteps

/-!
# The opposite-band inequality on the double diamond

Let `ν` be a limit of laws of increasing maps of independent bits into the double diamond. The
product of the masses of the bottom and of the top is at most the upper mass times the covariance of
the two up-sets above the lower points, plus the lower mass times the covariance of the two up-sets
above the upper points. If all six masses are positive, the inequality is strict
(`DoubleDiamond.bot_mul_top_le`).

The inequality passes from the laws of increasing maps to their limits by continuity
(`le_of_mem_closure`). Suppose that equality holds for a limit `ν` with six positive masses. Near
`ν` the slack is at least the squared difference of the covariances, so the two covariances of `ν`
are equal. Then both are equal to the product of the masses of the bottom and of the top, and the
slope of a band lies strictly between its ends. So near `ν` the lower bound with two steps
(`Laws/DoubleDiamond/TwoSteps`) applies with a fixed `r`, and it keeps the slack away from `0`.

See `GUIDE.md` §4.7.
-/

@[expose] public section

namespace PosetLaws.DoubleDiamond

open Filter PosetLaws.Laws Topology

variable {ν : DoubleDiamond → ℝ}

/-- An inequality between continuous functions that holds for the laws of increasing maps near a
limit `ν` of such laws holds for `ν`. -/
theorem le_of_mem_closure (hν : ν ∈ closure (finiteImageLaws DoubleDiamond))
    {F G : (DoubleDiamond → ℝ) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ᶠ μ in 𝓝 ν, ∀ Λ, IsBandPair μ Λ → F μ ≤ G μ) : F ν ≤ G ν := by
  have : (𝓝[finiteImageLaws DoubleDiamond] ν).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hν
  refine le_of_tendsto_of_tendsto (b := 𝓝[finiteImageLaws DoubleDiamond] ν)
    ((hF.tendsto ν).mono_left nhdsWithin_le_nhds) ((hG.tendsto ν).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hFG] with μ hμ h
  obtain ⟨Λ, hΛ⟩ := exists_isBandPair hμ
  exact h Λ hΛ

/-- The slack of a limit of laws of increasing maps of independent bits is nonnegative. -/
theorem slack_nonneg_of_mem_closure (hν : ν ∈ closure (finiteImageLaws DoubleDiamond)) :
    0 ≤ slack ν :=
  le_of_mem_closure hν continuous_const continuous_slack (.of_forall fun _ _ h => h.slack_nonneg)

/-- At equality with six positive masses the corrected mass of `lower i` lies strictly between `0`
and the mass of the band. -/
theorem tiltedMass_mem_Ioo (h1 : ∑ v, ν v = 1) (hpos : ∀ v, 0 < ν v) (h0 : slack ν = 0)
    (i : Bool) : tiltedMass ν i ∈ Set.Ioo 0 (bandMass ν i) := by
  unfold tiltedMass bandMass
  constructor
  · by_contra! h
    have h2 := slack_eq_of_lower h1 i
    have h3 : ν (.lower i) ≤ upperCov ν - lowerCov ν := by linarith
    have h4 := mul_pos (hpos .bot) (add_pos (hpos (.upper i)) (hpos (.upper !i)))
    have h5 := mul_nonneg (add_pos (hpos .bot) (hpos (.lower i))).le ((hpos (.lower i)).le.trans h3)
    have h6 := mul_nonneg (hpos (.lower !i)).le (sub_nonneg.2 h3)
    rw [lowerEnd] at h2
    linarith
  · by_contra! h
    have h2 := slack_eq_of_upper h1 i
    have h3 : ν (.upper i) ≤ lowerCov ν - upperCov ν := by linarith
    have h4 := mul_pos (hpos .top) (add_pos (hpos (.lower i)) (hpos (.lower !i)))
    have h5 := mul_nonneg (add_pos (hpos (.upper i)) (hpos .top)).le ((hpos (.upper i)).le.trans h3)
    have h6 := mul_nonneg (hpos (.upper !i)).le (sub_nonneg.2 h3)
    rw [upperEnd] at h2
    linarith

/-- At equality with six positive masses both covariances are the product of the masses of the
bottom and of the top. -/
theorem cov_eq_of_slack_eq_zero (hν : ν ∈ closure (finiteImageLaws DoubleDiamond))
    (hpos : ∀ v, 0 < ν v) (h0 : slack ν = 0) :
    lowerCov ν = ν .bot * ν .top ∧ upperCov ν = ν .bot * ν .top := by
  have h1 : ∑ v, ν v = 1 := sum_eq_one_of_mem_closure hν
  obtain ⟨hK0, hK1⟩ := tiltedMass_mem_Ioo h1 hpos h0 false
  have h2 : (upperCov ν - lowerCov ν) ^ 2 ≤ slack ν := by
    refine le_of_mem_closure (F := fun μ => (upperCov μ - lowerCov μ) ^ 2) hν (by fun_prop)
      continuous_slack ?_
    have e : ∀ᶠ μ in 𝓝 ν, tiltedMass μ false < bandMass μ false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hK1
    filter_upwards [((continuous_tiltedMass false).tendsto ν).eventually_const_lt hK0, e]
      with μ h3 h4 Λ h
    exact h.sq_le_slack false h3.le h4.le (h3.trans h4)
  have h3 : upperCov ν - lowerCov ν = 0 := by
    rw [h0] at h2
    exact pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _))
  have h4 := slack_eq h1
  rw [h3, mul_zero, h0] at h4
  constructor <;> linarith

/-- The slack of a limit of laws of increasing maps of independent bits with six positive masses is
positive. -/
theorem slack_pos_of_mem_closure (hν : ν ∈ closure (finiteImageLaws DoubleDiamond))
    (hpos : ∀ v, 0 < ν v) : 0 < slack ν := by
  refine (slack_nonneg_of_mem_closure hν).lt_of_ne' fun h0 => ?_
  have h1 : ∑ v, ν v = 1 := sum_eq_one_of_mem_closure hν
  have ha : ∀ i, 0 < lowerEnd ν i := fun i => add_pos (hpos _) (hpos _)
  have hb : ∀ i, 0 < upperEnd ν i := fun i => add_pos (hpos _) (hpos _)
  have hM : ∀ i, 0 < bandMass ν i := fun i => add_pos (hpos _) (hpos _)
  obtain ⟨hl, hu⟩ := cov_eq_of_slack_eq_zero hν hpos h0
  have hc : 0 < ν .bot * ν .top := mul_pos (hpos _) (hpos _)
  have hB : ∀ i, 0 < bandCov ν i := fun i => by
    rw [bandCov, hl, hu]
    exact add_pos (mul_pos (hb i) hc) (mul_pos (ha i) hc)
  -- the slope lies strictly between the ends of the band
  have hlt : ∀ i j, ν .bot * ν .top < lowerEnd ν i * upperEnd ν j := fun i j =>
    mul_lt_mul'' (lt_add_of_pos_right _ (hpos _)) (lt_add_of_pos_left _ (hpos _))
      (hpos _).le (hpos _).le
  have hKa : lowerEnd ν false * bandMass ν false < tiltedMass ν false := by
    linarith [tiltedMass_sub_eq h1 false, hlt false !false]
  have hKb : tiltedMass ν false < (1 - upperEnd ν false) * bandMass ν false := by
    linarith [sub_tiltedMass_eq h1 false, hlt (!false) false]
  -- a radius that works for `ν`
  obtain ⟨r, hr, h2, h3, h4, h5⟩ : ∃ r : ℝ, 0 < r ∧
      (lowerEnd ν false + 2 * r) * bandMass ν false < tiltedMass ν false ∧
      tiltedMass ν false < (1 - upperEnd ν false - 2 * r) * bandMass ν false ∧
      r < lowerEnd ν (!false) ∧ 2 * r < bandCov ν false := by
    have e2 : ∀ᶠ r in 𝓝 (0 : ℝ),
        (lowerEnd ν false + 2 * r) * bandMass ν false < tiltedMass ν false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hKa)
    have e3 : ∀ᶠ r in 𝓝 (0 : ℝ),
        tiltedMass ν false < (1 - upperEnd ν false - 2 * r) * bandMass ν false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hKb)
    have e5 : ∀ᶠ r in 𝓝 (0 : ℝ), 2 * r < bandCov ν false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hB false)
    exact (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Set.Ioi 0)
      (e2.and (e3.and ((eventually_lt_nhds (ha _)).and e5))))).exists
  -- it works near `ν`, so the slack does not tend to `0`
  have h6 : r ^ 2 * (bandMass ν (!false) * bandCov ν (!false)) ≤ 4 * slack ν := by
    refine le_of_mem_closure
      (F := fun μ => r ^ 2 * (bandMass μ (!false) * bandCov μ (!false)))
      (G := fun μ => 4 * slack μ) hν (by fun_prop) (by fun_prop) ?_
    have h7 : 2 * r * (r * bandMass ν false) + slack ν <
        r * bandMass ν false * bandCov ν false := by
      linarith [mul_lt_mul_of_pos_left h5 (mul_pos hr (hM false))]
    have e2 : ∀ᶠ μ in 𝓝 ν, (lowerEnd μ false + 2 * r) * bandMass μ false < tiltedMass μ false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h2
    have e3 : ∀ᶠ μ in 𝓝 ν,
        tiltedMass μ false < (1 - upperEnd μ false - 2 * r) * bandMass μ false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h3
    have e5 : ∀ᶠ μ in 𝓝 ν,
        2 * r * (r * bandMass μ false) + slack μ < r * bandMass μ false * bandCov μ false :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h7
    filter_upwards [((continuous_bandMass false).tendsto ν).eventually_const_lt (hM false), e2, e3,
      ((continuous_lowerEnd !false).tendsto ν).eventually_const_lt h4, e5] with μ e1 e2 e3 e4 e5 Λ h
    exact h.sq_mul_bandCov_le false hr e1 e2.le e3.le e4.le e5.le
  rw [h0, mul_zero] at h6
  exact (mul_pos (pow_pos hr 2) (mul_pos (hM _) (hB _))).not_ge h6

/-- **The opposite-band inequality on the double diamond.** Let `ν` be a limit of laws of increasing
maps of independent bits into the double diamond. The product of the masses of the bottom and of the
top is at most the upper mass times the lower covariance plus the lower mass times the upper
covariance, and the inequality is strict if all six masses are positive. -/
theorem bot_mul_top_le {ν : DoubleDiamond → ℝ}
    (hν : ν ∈ closure (finiteImageLaws DoubleDiamond)) :
    ν .bot * ν .top ≤ upperMass ν * lowerCov ν + lowerMass ν * upperCov ν ∧
      ((∀ v, 0 < ν v) →
        ν .bot * ν .top < upperMass ν * lowerCov ν + lowerMass ν * upperCov ν) :=
  ⟨sub_nonneg.1 (slack_nonneg_of_mem_closure hν), fun hpos =>
    sub_pos.1 (slack_pos_of_mem_closure hν hpos)⟩

end PosetLaws.DoubleDiamond
