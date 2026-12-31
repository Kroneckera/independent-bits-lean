/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.LabelMoments

/-!
# Mean logarithmic cost of a selected clock

A censored tick contributes one residual unit of hazard and has no exponential density
prefactor. Together these give the correction `1 + log (alpha * budget)` times the exact
starred censoring probability. Any further label charge is integrated separately.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {a b : V}

omit [Fintype E] [DecidableEq E] in
private theorem integrable_mul_censor {μ : Measure (Sample E)} {f : Sample E → ℝ}
    (hf : Integrable f μ) : Integrable (fun x => f x * if x.1.2.2 then 1 else 0) μ := by
  have hm : MeasurableSet {x : Sample E | x.1.2.2 = true} :=
    measurableSet_eq_fun measurable_fst.snd.snd measurable_const
  refine hf.mul_bdd (c := 1)
    (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  split
  · exact norm_one.le
  · exact norm_zero.trans_le zero_le_one

namespace Experiment

variable {T : Type*} {M : ClockModel L V E T} (P : Experiment L E (Sample E))
  (nd : ClockNode M G a b)

/-- Probability of the censoring flag under the starred observation law. -/
noncomputable def censorProb : ℝ :=
  ∫ x, nd.mass (P.obs x) * (if x.1.2.2 then 1 else 0) ∂P.law

/-- Compute the starred probability by weighting the reference law. -/
theorem censorProb_def : P.censorProb nd =
    ∫ x, nd.mass (P.obs x) * (if x.1.2.2 then 1 else 0) ∂P.law := rfl

variable {P nd}

/-- The censoring mass of a normalized experiment is a probability. -/
theorem Normalized.censorProb_mem_Icc (hn : P.Normalized nd) : P.censorProb nd ∈ Set.Icc 0 1 := by
  refine ⟨integral_nonneg_of_ae (hn.valid.mono fun _ hx => mul_nonneg hx.mass_nonneg
    (ite_nonneg zero_le_one le_rfl)), ?_⟩
  refine (integral_mono_ae (integrable_mul_censor hn.intMass) hn.intMass ?_).trans_eq
    hn.integral_mass
  filter_upwards [hn.valid] with x hx
  apply mul_le_of_le_one_right hx.mass_nonneg
  split
  · exact le_rfl
  · exact zero_le_one

end Experiment

variable {t : Timing} {M : Model L V E} {nd : ClockNode M G a b} {U : L → Speed E}
  {h : Selection t M nd.state U}

local notation "μ₀" => t.law nd.state.rate
local notation "Obs" => observe t M nd.state U

/-- With no cutoff the censoring flag is absent almost surely. -/
theorem experiment_censorProb_eq_zero (nd : ClockNode M G a b) (U : L → Speed E)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) (hc : t.cut = none) :
    (experiment t M nd.state U vol loss cost).censorProb nd = 0 := by
  rw [Experiment.censorProb_def, experiment_law]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [t.ae_law nd.rate_nonneg] with x hx
  have hw := hx.1
  rw [hc] at hw
  simp only [hw.2, Bool.false_eq_true, ite_false, mul_zero]

private theorem cost_split (m α v s l e : ℝ) (c : Bool) :
    m * (α * v - s - (if c then 0 else l) + e) =
      α * (m * v) - m * (s + if c then 1 else 0) - l * m +
        (1 + l) * (m * if c then 1 else 0) + m * e := by
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring

private theorem sum_integral_labelMass_mul {f : Sample E → ℝ}
    (hi : ∀ j, Integrable (fun x => nd.labelMass (Obs x) j * f x) μ₀) :
    (∑ j, ∫ x, nd.labelMass (Obs x) j * f x ∂μ₀) = ∫ x, nd.mass (Obs x) * f x ∂μ₀ := by
  simp only [ClockNode.mass_eq_sum, sum_mul, integral_finsetSum _ fun j _ => hi j]

namespace Selected

variable (sel : Selected nd h) (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ)
include sel

/-- Censored samples consume the full time horizon, even when the horizon is zero. -/
theorem censorProb_mul_le_duration {H : ℝ} (hc : t.cut = some H) :
    let P := experiment t M nd.state U vol loss cost
    P.censorProb nd * H ≤ P.duration nd := by
  dsimp only
  rw [Experiment.censorProb_def, ← integral_mul_const, experiment_duration]
  have hi := integrable_mul_censor (sel.normalized vol loss cost).intMass
  refine integral_mono_ae (hi.mul_const H)
    (sel.integrable_mass_mul_duration (nd.integrableOnset_of_cut hc)) ?_
  filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
  have hw := hy.1
  rw [hc] at hw
  rcases hw with hw | hw
  · simp only [hw.2, Bool.false_eq_true, ite_false, mul_zero, zero_mul]
    exact mul_nonneg hx.mass_nonneg hw.1.1.le
  · simp only [hw.2, ite_true, mul_one, hw.1, experiment_obs, le_refl]

variable {extra : Sample E → L → ℝ} (honset : nd.IntegrableOnset t U)
  (heq : ∀ᵐ x ∂t.law nd.state.rate, ∀ j, cost x j = t.alpha * x.1.2.1 -
    spent (U j) x.2.word x.1.1 x.1.age / t.budget -
    (if x.1.2.2 then 0 else log (t.alpha * t.budget)) + extra x j)
  (hi : ∀ j, Integrable (fun x => nd.labelMass (observe t M nd.state U x) j * extra x j)
    (t.law nd.state.rate))
include honset heq hi

private theorem labelMass_cost_moment (j : L) :
    let P := experiment t M nd.state U vol loss cost
    let m := fun x => nd.labelMass (P.obs x) j
    Integrable (fun x => m x * P.cost x j) P.law ∧
      (∫ x, m x * P.cost x j ∂P.law) = t.alpha * (∫ x, m x * x.1.2.1 ∂P.law) - nd.post j -
        log (t.alpha * t.budget) * nd.post j + (1 + log (t.alpha * t.budget)) *
          (∫ x, m x * (if x.1.2.2 then 1 else 0) ∂P.law) + (∫ x, m x * extra x j ∂P.law) := by
  let m := fun x => nd.labelMass (Obs x) j
  let l := log (t.alpha * t.budget)
  have hn := sel.normalized vol loss cost
  have hm : Integrable m μ₀ := hn.intLabel j
  have hp : (∫ x, m x ∂μ₀) = nd.post j := hn.integral_labelMass j
  have hd := (sel.integrable_labelMass_mul_duration honset j).const_mul t.alpha
  have hz := sel.labelMass_hazardCost_moment j
  have hl := hm.const_mul l
  have hc := (integrable_mul_censor hm).const_mul (1 + l)
  have he : (fun x => m x * cost x j) =ᵐ[μ₀] fun x =>
      t.alpha * (m x * x.1.2.1) - m x * hazardCost t (U j) x.1 x.2.word - l * m x +
        (1 + l) * (m x * if x.1.2.2 then 1 else 0) + m x * extra x j := by
    filter_upwards [heq] with x hx
    rw [hx j, hazardCost]
    exact cost_split ..
  have hd' := (hd.sub hz.1).sub hl
  refine ⟨((hd'.add hc).add (hi j)).congr he.symm, ?_⟩
  refine (integral_congr_ae he).trans ((integral_add' (hd'.add hc) (hi j)).trans ?_)
  rw [integral_add' hd' hc, integral_sub' (hd.sub hz.1) hl, integral_sub' hd hz.1,
    integral_const_mul, integral_const_mul, integral_const_mul, hp, hz.2]
  simp only [experiment_law, experiment_obs, m, l]

/-- Exact mean log cost, before estimating the extra term. Only its label-weighted
integrability is needed, not a bound or sign condition on individual samples. -/
theorem cost_moment :
    let P := experiment t M nd.state U vol loss cost
    (∀ j, Integrable (fun x => nd.labelMass (P.obs x) j * P.cost x j) P.law) ∧
      (∫ x, ∑ j, nd.labelMass (P.obs x) j * P.cost x j ∂P.law) =
        -1 - log (t.alpha * t.budget) + t.alpha * P.duration nd +
          (1 + log (t.alpha * t.budget)) * P.censorProb nd +
            (∫ x, ∑ j, nd.labelMass (P.obs x) j * extra x j ∂P.law) := by
  have hj := sel.labelMass_cost_moment vol loss cost honset heq hi
  have hm (j : L) : Integrable (fun x => nd.labelMass (Obs x) j) μ₀ :=
    (sel.normalized vol loss cost).intLabel j
  refine ⟨fun j => (hj j).1, ?_⟩
  refine (integral_finsetSum univ (fun j _ => (hj j).1)).trans
    ((sum_congr rfl (fun j _ => (hj j).2)).trans ?_)
  rw [experiment_duration, Experiment.censorProb_def]
  simp only [experiment_law, experiment_obs, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    nd.post_sum, mul_one]
  rw [sum_integral_labelMass_mul (sel.integrable_labelMass_mul_duration honset),
    sum_integral_labelMass_mul (fun j => integrable_mul_censor (hm j)),
    integral_finsetSum _ fun j _ => hi j]
  ring

/-- Weighted cost integrability and the common payment bound with allowance `B` for the
extra term. The coefficient of censoring is retained with its exact sign. -/
theorem cost_bound {B : ℝ}
    (hB : (∫ x, ∑ j, nd.labelMass (Obs x) j * extra x j ∂μ₀) ≤ B) :
    let P := experiment t M nd.state U vol loss cost
    (∀ j, Integrable (fun x => nd.labelMass (P.obs x) j * P.cost x j) P.law) ∧
      (∫ x, ∑ j, nd.labelMass (P.obs x) j * P.cost x j ∂P.law) ≤
        -1 - log (t.alpha * t.budget) + t.alpha * P.duration nd +
          (1 + log (t.alpha * t.budget)) * P.censorProb nd + B := by
  obtain ⟨hint, hcost⟩ := sel.cost_moment vol loss cost honset heq hi
  exact ⟨hint, hcost.trans_le (add_le_add le_rfl hB)⟩

end Selected
end Percolation.Influence.Clock
