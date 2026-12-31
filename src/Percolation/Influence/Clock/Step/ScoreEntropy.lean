/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ConditionalMoment

/-!
# Score and residual surprise at one observation time

Factor the conditional success mass before applying the entropy inequality. The comparison
retains the residual surprise and the mass term, including when the prior success probability
vanishes. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube MeasureTheory ProbabilityTheory
open Real (exp log exp_pos)
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype E] [DecidableEq E] {t : Timing} {M : Model L V E}
  {U : L → Speed E} {state : ClockState V E}

/-- The fixed-tick positivity assumption holds almost everywhere for any selection law. -/
theorem Selection.ae_keep_nonneg (h : Selection t M state U) (hr : ∀ e, 0 ≤ state.rate e) :
    ∀ᵐ x ∂t.base, ∀ᵐ p ∂placementLaw state.rate, ∀ e,
      0 ≤ (M.exposure state (x.age, x.2.2, p.word)).keep e := by
  have := isProbabilityMeasure_placementLaw hr
  have hv := h.valid
  have hm : Measurable fun y : Sample E => ENNReal.ofReal (refDensity t.alpha y.1) :=
    ((measurable_refDensity t.alpha).comp measurable_fst).ennreal_ofReal
  rw [t.law_eq_withDensity hr, ae_withDensity_iff hm] at hv
  exact (Measure.ae_ae_of_ae_prod hv).mono fun x hx => hx.mono fun _ hy e =>
    ((hy (ENNReal.ofReal_pos.mpr (refDensity_pos h.alpha x)).ne').1 e).1

-- A shift by the logarithm of the prior avoids dividing by the residual success.
private theorem weighted_entropy_le {i p q X : ℝ} (hi : 0 ≤ i) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : 0 ≤ q) (hz : q = 0 → ENNReal.ofReal (i * p) = 0) (hX : 0 ≤ X) (C A : ℝ) :
    ENNReal.ofReal X * ENNReal.ofReal (i * p) + ENNReal.ofReal (i * p * -log p) +
        ENNReal.ofReal (i * p) ≤
      ENNReal.ofReal (C - log q) * ENNReal.ofReal (i * p) +
        ENNReal.ofReal (q * exp (A - C)) * ENNReal.ofReal (exp (X - A)) * ENNReal.ofReal i := by
  have hj := mul_nonneg hi hp.1
  have hs := mul_nonneg hj (neg_nonneg.mpr (Real.log_nonpos hp.1 hp.2))
  by_cases h0 : i * p = 0
  · simp only [h0, zero_mul, ENNReal.ofReal_zero, mul_zero, add_zero, zero_add, zero_le]
  have hq' : 0 < q := hq.lt_of_ne fun h => h0 (le_antisymm
    (ENNReal.ofReal_eq_zero.mp (hz h.symm)) hj)
  have hy := mul_le_mul_log_sub_add_exp hp.1 (b := (X - (C - log q)))
  rw [show X - (C - log q) = log q + (A - C) + (X - A) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hq'] at hy
  have hb : X * (i * p) + i * p * -log p + i * p ≤
      (C - log q) * (i * p) + q * exp (A - C) * exp (X - A) * i := by
    linarith only [mul_le_mul_of_nonneg_left hy hi]
  rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_add (mul_nonneg hX hj) hs,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hX hj) hs) hj,
    ← ENNReal.ofReal_mul' hj, ← ENNReal.ofReal_mul' (exp_pos _).le, ← ENNReal.ofReal_mul' hi]
  exact (ENNReal.ofReal_le_ofReal hb).trans ENNReal.ofReal_add_le

private theorem exponential_remainder {q i B : ℝ} (hi : 0 ≤ i) (hB : 0 ≤ B)
    (v w : ℝ) :
    ENNReal.ofReal (q * exp (1052 / 1000 * v - ((1052 / 1000 + 1 / w) * v + log 6))) *
        (ENNReal.ofReal B * ENNReal.ofReal (6 * i)) =
      ENNReal.ofReal (q * i * B * exp (-v / w)) := by
  rw [show 1052 / 1000 * v - ((1052 / 1000 + 1 / w) * v + log 6) = -v / w - log 6 by ring,
    Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 6), ← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_mul' (mul_nonneg hB (mul_nonneg (by norm_num) hi))]
  congr 1
  ring

variable [Fintype L] [DecidableEq L] [Fintype V] {G : Network V E} {a b : V}
  {nd : ClockNode M G a b} {z : Bool} {γ : ArmState L V E}

/-- The conditional joint probability factors even if the observation has zero density.
Use an observation with the same exposure but unit multiplier, then cancel the arm density. -/
theorem ClockNode.conditionalTest_joint_eq (nd : ClockNode M G a b)
    (hγ : 0 < nd.armDensity z γ) (o : Observation L E) :
    conditionalTest nd.state o.exposure (fun ω => γ.Interior ω ∧
      γ.Success G nd.state.eqv (if z then b else a) ω) =
    conditionalTest nd.state o.exposure γ.Interior * nd.residualSuccess o z γ := by
  let o' : Observation L E := ⟨o.exposure, fun _ => 1⟩
  have he := nd.historyMass_eq_bernProb o' z γ
  rw [ClockNode.historyMass, ClockNode.interiorMass_eq_bernProb, mul_assoc] at he
  exact mul_left_cancel₀ (show nd.armDensity z γ * o'.factor γ.label ≠ 0 by
    simpa only [o', mul_one] using hγ.ne') he.symm

namespace Selection

variable (h : Selection t M nd.state U)

include h in
private theorem test_weighted_surprise (hγ : 0 < nd.armDensity z γ) (x : Tick) :
    let g := endpointWeight t (U γ.label) x
    let d := fun w => M.exposure nd.state (x.age, x.2.2, w)
    let P := fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω
    Search.Test (fun w => ENNReal.ofReal (g w * conditionalTest nd.state (d w) P *
      -log (nd.residualSuccess (observe t M nd.state U (x, Placement.ofWord w)) z γ))) := by
  intro g d P
  refine ⟨fun w v hw => ?_, ?_⟩
  · simp only [g, d, observe, Placement.word_ofWord, ClockNode.residualSuccess,
      ClockNode.residual, endpointWeight, survival, spent, h.perm γ.label w v hw,
      h.exposure_perm _ _ w v hw]
  have hj := measurable_conditionalTest nd.state h.opened h.keep P
  have hi := measurable_conditionalTest nd.state h.opened h.keep γ.Interior
  have hm := ((measurable_endpointWeight_of_measurable_speed t (h.measurable γ.label)).mul hj).mul
    (hj.div hi).log.neg
  have ht : Measurable fun p : Placement E => ENNReal.ofReal
      (g p.word * conditionalTest nd.state (d p.word) P *
        -log (nd.residualSuccess (observe t M nd.state U (x, Placement.ofWord p.word)) z γ)) := by
    convert hm.ennreal_ofReal.comp ((measurable_const (a := x)).prodMk measurable_id) using 1
    funext p
    rw [Placement.ofWord_word]
    let o := observe t M nd.state U (x, p)
    change ENNReal.ofReal (g p.word * conditionalTest nd.state o.exposure P *
        -log (nd.residualSuccess o z γ)) = ENNReal.ofReal (g p.word *
      conditionalTest nd.state o.exposure P * -log (conditionalTest nd.state o.exposure P /
        conditionalTest nd.state o.exposure γ.Interior))
    rw [show conditionalTest nd.state o.exposure P = _ from nd.conditionalTest_joint_eq hγ o]
    by_cases h0 : conditionalTest nd.state o.exposure γ.Interior = 0
    · simp only [h0, zero_mul, mul_zero]
    rw [mul_div_cancel_left₀ _ h0]
  exact Placement.measurable_iff.mp ht

private theorem mass_eq_selected (x : Tick) (h₀ : ℝ)
    (hf : FreshAt nd.state (fun w => M.exposure nd.state (x.age, x.2.2, w)) (exp (-x.age))
      (endpointWeight t (U γ.label) x)) (z : Bool) :
    let P := fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω
    let A := γ.test G nd.state.eqv (if z then b else a) t (U γ.label) h₀
    (poissonLIntegral nd.state.rate fun w => ENNReal.ofReal (endpointWeight t (U γ.label) x w *
        conditionalTest nd.state (M.exposure nd.state (x.age, x.2.2, w)) P)) =
      poissonLIntegral nd.state.rate (A.selected x) := by
  classical
  intro P A
  have he := hf.lintegral_completion P zero_le_one
  simp only [one_mul] at he
  rw [← lintegral_placementLaw_word, ← lintegral_placementLaw_word]
  refine he.trans (lintegral_congr fun p => ?_)
  simp only [A, ArmState.test, ArmTest.selected, ArmState.jointTest, Set.indicator_apply,
    Set.mem_ofPred_eq, P, apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero]

include h in
private theorem selected_eq_zero_of_successProb_eq_zero (hγ : 0 < nd.armDensity z γ)
    (hz : γ.successProb G nd.state (if z then b else a) = 0) (x : Tick) (h₀ : ℝ) :
    let A := γ.test G nd.state.eqv (if z then b else a) t (U γ.label) h₀
    poissonLIntegral nd.state.rate (A.selected x) = 0 := by
  classical
  intro A
  let P := {ω | γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω}
  have hc := nd.compatible z γ hγ
  have he := poissonLIntegral_occupied_eq_bernExp nd.rate_nonneg (Ψ := P.indicator 1)
    (Set.indicator_nonneg fun _ _ => zero_le_one)
  rw [← bernProb_def, show bernProb (rateBias nd.state.rate) P = _ from
    γ.prob_inter G nd.state _ hc.closed hc.positive, hz, mul_zero, ENNReal.ofReal_zero] at he
  let B : ℝ := if x.2.2 then 1 else 1 / t.budget
  refine nonpos_iff_eq_zero.mp ((poissonLIntegral_mono (G := fun w => ENNReal.ofReal B *
    ENNReal.ofReal (P.indicator 1 (wordOccupied w))) ?_).trans_eq ?_)
  · intro w
    change (if wordOccupied w ∈ P then 1 else 0) *
      ENNReal.ofReal (endpointWeight t (U γ.label) x w) ≤ _
    by_cases hw : wordOccupied w ∈ P
    · simp only [hw, ite_true, one_mul, Set.indicator_of_mem hw, Pi.one_apply,
        ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_le_ofReal (h.endpointWeight_mem_Icc _ _ _).2
    simp only [hw, ite_false, zero_mul, zero_le]
  · rw [poissonLIntegral_const_mul _ ENNReal.ofReal_ne_top, he, mul_zero]

include h in
private theorem good_placements (hγ : 0 < nd.armDensity z γ) {x : Tick}
    (hf : FreshAt nd.state (fun w => M.exposure nd.state (x.age, x.2.2, w)) (exp (-x.age))
      (endpointWeight t (U γ.label) x))
    (hkeep : ∀ᵐ p ∂placementLaw nd.state.rate, ∀ e,
      0 ≤ (M.exposure nd.state (x.age, x.2.2, p.word)).keep e) :
    let P := fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω
    let d := fun w => M.exposure nd.state (x.age, x.2.2, w)
    let J := fun w => ENNReal.ofReal (endpointWeight t (U γ.label) x w *
      conditionalTest nd.state (d w) P)
    let q := γ.successProb G nd.state (if z then b else a)
    let B := fun w => (∀ e, 0 ≤ (d w).keep e) ∧ (q ≠ 0 ∨ J w = 0)
    MeasurableSet {p : Placement E | B p.word} ∧
      (∀ w v, List.Perm w v → (B w ↔ B v)) ∧ ∀ᵐ p ∂placementLaw nd.state.rate, B p.word := by
  intro P d J q B
  have hJ : Search.Test J := h.test_weighted_conditional _ _ P
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable fun p : Placement E => (d p.word).keep :=
      h.keep.comp ((measurable_const (a := x)).prodMk measurable_id)
    have hn : MeasurableSet {p : Placement E | q ≠ 0} :=
      (measurableSet_eq_fun (measurable_const (a := q)) (measurable_const (a := 0))).compl
    have hk : MeasurableSet {p : Placement E | ∀ e, 0 ≤ (d p.word).keep e} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun e => measurableSet_le measurable_const
        ((measurable_pi_apply e).comp hm)
    exact hk.inter (hn.union (measurableSet_eq_fun hJ.measurable (measurable_const (a := 0))))
  · intro w v hw
    simp only [B, hJ.perm w v hw, d, h.exposure_perm _ _ w v hw]
  · by_cases hq : q = 0
    · have hzero : poissonLIntegral nd.state.rate J = 0 :=
        (mass_eq_selected x 0 hf z).trans (h.selected_eq_zero_of_successProb_eq_zero hγ hq x 0)
      rw [← lintegral_placementLaw_word] at hzero
      filter_upwards [hkeep, (lintegral_eq_zero_iff hJ.measurable).mp hzero] with p hp hzp
      exact ⟨hp, Or.inr hzp⟩
    exact hkeep.mono fun _ hp => ⟨hp, Or.inl hq⟩

include h in
private theorem entropy_on_word (hγ : 0 < nd.armDensity z γ) (x : Tick)
    (w : List (E × ℝ)) {X : ℝ} (hX : 0 ≤ X) (C A : ℝ) :
    let g := endpointWeight t (U γ.label) x w
    let d := M.exposure nd.state (x.age, x.2.2, w)
    let P := fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω
    let J := g * conditionalTest nd.state d P
    let I := g * conditionalTest nd.state d γ.Interior
    let q := γ.successProb G nd.state (if z then b else a)
    let p := nd.residualSuccess (observe t M nd.state U (x, Placement.ofWord w)) z γ
    (∀ e, 0 ≤ d.keep e) ∧ (q ≠ 0 ∨ ENNReal.ofReal J = 0) →
      ENNReal.ofReal X * ENNReal.ofReal J + ENNReal.ofReal (J * -log p) + ENNReal.ofReal J ≤
        ENNReal.ofReal (C - log q) * ENNReal.ofReal J +
          ENNReal.ofReal (q * exp (A - C)) * ENNReal.ofReal (exp (X - A)) * ENNReal.ofReal I := by
  intro g d P J I q p hw
  let o := observe t M nd.state U (x, Placement.ofWord w)
  have hd : o.exposure = d := by simp only [o, observe, Placement.word_ofWord, d]
  have he : J = I * p := by
    have heq : conditionalTest nd.state d P = conditionalTest nd.state d γ.Interior * p := by
      rw [← hd]
      exact nd.conditionalTest_joint_eq hγ o
    exact (congrArg (g * ·) heq).trans (mul_assoc _ _ _).symm
  have hb := isBias_rateBias (fun e => mul_nonneg (hw.1 e) (nd.rate_nonneg e))
  have hb' : IsBias (rateBias (nd.residual o).rate) := by
    rw [ClockNode.residual, hd]
    exact hb
  have hi : 0 ≤ I := mul_nonneg (h.endpointWeight_mem_Icc _ _ _).1 (bernProb_nonneg hb _)
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨bernProb_nonneg hb' _, bernProb_le_one hb' _⟩
  have hq : 0 ≤ q := bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
  rw [he]
  exact weighted_entropy_le hi hp hq (fun hz => he ▸ hw.2.resolve_left (not_not.mpr hz)) hX C A

variable [DecidableEq V]

include h in
/-- **Observed score entropy inequality at a fixed tick.** The successful hidden history pays
its residual surprise as well as its observed score. Only almost-sure nonnegativity of the
retained fractions is required, as provided by `Selection.ae_keep_nonneg`. -/
theorem observed_score_entropy_le (hγ : 0 < nd.armDensity z γ) (all : Bool) {x : Tick}
    (hx : 0 < x.1) (hxl : x.1 ≤ x.age) {h₀ : ℝ} (hh : 0 < h₀)
    (hk : 6 * 10 ^ 6 ≤ threshIdx h₀ x.1)
    (hf : FreshAt nd.state (fun w => M.exposure nd.state (x.age, x.2.2, w)) (exp (-x.age))
      (endpointWeight t (U γ.label) x))
    (hkeep : ∀ᵐ p ∂placementLaw nd.state.rate, ∀ e,
      0 ≤ (M.exposure nd.state (x.age, x.2.2, p.word)).keep e) :
    let s := γ.search G nd.state all
    let A := γ.test G nd.state.eqv (if z then b else a) t (U γ.label) h₀
    let g := endpointWeight t (U γ.label) x
    let d := fun w => M.exposure nd.state (x.age, x.2.2, w)
    let P := fun ω => γ.Interior ω ∧ γ.Success G nd.state.eqv (if z then b else a) ω
    let p₀ := γ.successProb G nd.state (if z then b else a)
    let p' := fun w => nd.residualSuccess (observe t M nd.state U (x, Placement.ofWord w)) z γ
    A.observed s x (ENNReal.ofReal ∘ scoreIntegral h₀ x) +
        (poissonLIntegral nd.state.rate fun w => ENNReal.ofReal
          (g w * conditionalTest nd.state (d w) P * -log (p' w))) +
        poissonLIntegral nd.state.rate (A.selected x) ≤
      ENNReal.ofReal ((1052 / 1000 + 1 / t.budget) * x.2.1 + log 6 - log p₀) *
        poissonLIntegral nd.state.rate (A.selected x) +
      ENNReal.ofReal (p₀ * γ.interiorProb nd.state * (if x.2.2 then 1 else 1 / t.budget) *
        exp (-x.2.1 / t.budget)) := by
  intro s A g d P p₀ p'
  let u := exp (-x.age)
  let k := threshIdx h₀ x.age
  let c := (1052 / 1000 + 1 / t.budget) * x.2.1 + log 6
  let a₀ := 1052 / 1000 * x.2.1
  let R := ENNReal.ofReal (p₀ * exp (a₀ - c))
  let X := ENNReal.ofReal ∘ scoreIntegral h₀ x
  let Y := fun W => ENNReal.ofReal (exp (scoreIntegral h₀ x W - a₀))
  let F := fun Q w => ENNReal.ofReal (g w * conditionalTest nd.state (d w) Q)
  have hJ : Search.Test (F P) := h.test_weighted_conditional _ _ P
  have hI : Search.Test (F γ.Interior) := h.test_weighted_conditional _ _ γ.Interior
  have hu : 0 ≤ u := (exp_pos _).le
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hx.trans_le hxl))
  obtain ⟨hm, hp, ha⟩ := h.good_placements hγ hf hkeep
  have hcomp := s.mean_restore_comparison hu hu' nd.rate_nonneg k hJ
    (h.test_weighted_surprise hγ x) hI (X := X) (C := ENNReal.ofReal (c - log p₀))
    (Y := fun W => R * Y W) (fun _ => ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hm hp ha
    (fun W w => h.entropy_on_word hγ x w (scoreIntegral_nonneg h₀ x W) c a₀)
  have heq : s.mean (1 - u) k (s.restore u (F P)) X = A.observed s x X := by
    refine (h.mean_restore_conditional s (γ.search_rate G nd.state all) nd.rate_nonneg k γ.label
      (hx.trans_le hxl) hf P X).trans ?_
    refine congrArg (fun H => s.mean (1 - u) k (s.restore u H) X)
      (show _ = A.selected x from funext fun w => ?_)
    by_cases hw : P (wordOccupied w) <;>
      simp only [A, ArmState.test, ArmTest.selected, ArmState.jointTest, P] at hw ⊢ <;>
      simp only [hw, ite_false]
  have hmass : poissonLIntegral s.rate (F P) = poissonLIntegral nd.state.rate (A.selected x) :=
    mass_eq_selected x h₀ hf z
  have hscale : s.mean (1 - u) k (s.restore u (F γ.Interior)) (fun W => R * Y W) =
      R * s.mean (1 - u) k (s.restore u (F γ.Interior)) Y := by
    simp only [Search.mean, mul_assoc, R, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [heq, hmass, hscale] at hcomp
  refine hcomp.trans (add_le_add le_rfl ?_)
  have hc := nd.compatible z γ hγ
  have he := h.mean_restore_conditional_exp_le γ G all nd.rate_nonneg hc.closed hc.positive k
    hx hxl hf hh hk
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ R from zero_le)).trans_eq ?_
  have hi : 0 ≤ γ.interiorProb nd.state := bernProb_nonneg (isBias_rateBias nd.rate_nonneg) _
  have hB : 0 ≤ (if x.2.2 then 1 else 1 / t.budget) := by
    split
    · exact zero_le_one
    exact div_nonneg zero_le_one (zero_le_one.trans h.budget)
  exact exponential_remainder hi hB x.2.1 t.budget

end Selection

end Percolation.Influence.Clock
