/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScreenTransfer

/-!
# Integrating one-sided screen charges

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {A : ArmTest E} {s : Search V E} {p : DelayParameters} {ν : Measure ℝ}
  {P : Pass E} {b l : ℝ}

/-- The pass and miss masses partition the full survival weight. -/
theorem ArmTest.Screen.pass_add_miss (hs : A.Screen s p ν P b l) (h : A.Regular b) :
    (∫⁻ ξ, poissonLIntegral s.rate (A.passTest P b l ξ) ∂ν) +
      A.missed s.rate (missProb ν P) b l = poissonLIntegral s.rate (A.alive b l) := by
  classical
  have := hs.prob
  have hsf : SFinite (placementLaw s.rate) := by
    unfold placementLaw
    infer_instance
  have hAlive : Measurable fun q : Placement E => A.alive b l q.word :=
    Placement.measurable_iff.mpr fun m π => (h.test_alive b l).meas m π
  have hPass : Measurable fun z : ℝ × Placement E => A.passTest P b l z.1 z.2.word := by
    simp only [ArmTest.passTest]
    exact Measurable.ite hs.measurable (hAlive.comp measurable_snd) measurable_const
  have hGuard : Measurable fun z : ℝ × Placement E =>
      if P l z.1 z.2.word then (0 : ℝ≥0∞) else A.alive b l z.2.word :=
    Measurable.ite hs.measurable measurable_const (hAlive.comp measurable_snd)
  have hset : ∀ w : List (E × ℝ), MeasurableSet {ξ : ℝ | P l ξ w} := fun w => by
    have h1 := hs.measurable.preimage
      (measurable_id.prodMk (measurable_const (a := Placement.ofWord w)))
    simpa only [Set.preimage_ofPred_eq, id, Placement.word_ofWord] using h1
  have hmiss : ∀ w, A.alive b l w * ENNReal.ofReal (missProb ν P l w) =
      ∫⁻ ξ, (if P l ξ w then (0 : ℝ≥0∞) else A.alive b l w) ∂ν := by
    intro w
    have hi : Integrable (fun ξ : ℝ => if P l ξ w then (0 : ℝ) else 1) ν :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (Measurable.ite (hset w) measurable_const measurable_const).aestronglyMeasurable
        (ae_of_all ν fun ξ => by
          change ‖(if P l ξ w then (0 : ℝ) else 1)‖ ≤ 1
          split_ifs <;> norm_num)
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[ν] fun ξ : ℝ => if P l ξ w then (0 : ℝ) else 1 :=
      ae_of_all ν fun ξ => by
        change (0 : ℝ) ≤ (if P l ξ w then (0 : ℝ) else 1)
        split_ifs <;> norm_num
    have hm : Measurable fun ξ : ℝ => ENNReal.ofReal (if P l ξ w then (0 : ℝ) else 1) :=
      (Measurable.ite (hset w) measurable_const measurable_const).ennreal_ofReal
    unfold missProb
    rw [ofReal_integral_eq_lintegral_ofReal hi hnn, ← lintegral_const_mul _ hm]
    exact lintegral_congr fun ξ => by split_ifs <;> simp
  have hsplit : ∀ (ξ : ℝ) (w : List (E × ℝ)), A.passTest P b l ξ w +
      (if P l ξ w then (0 : ℝ≥0∞) else A.alive b l w) = A.alive b l w := by
    intro ξ w
    unfold ArmTest.passTest
    split_ifs <;> simp
  have hm1 : Measurable fun ξ : ℝ => ∫⁻ p, A.passTest P b l ξ p.word ∂placementLaw s.rate :=
    hPass.lintegral_prod_right'
  have hsw : AEMeasurable (Function.uncurry fun (p : Placement E) (ξ : ℝ) =>
      (if P l ξ p.word then (0 : ℝ≥0∞) else A.alive b l p.word))
      ((placementLaw s.rate).prod ν) :=
    (hGuard.comp measurable_swap).aemeasurable
  have hJ : ∀ ξ : ℝ, (∫⁻ p, A.passTest P b l ξ p.word ∂placementLaw s.rate) +
      ∫⁻ p, (if P l ξ p.word then (0 : ℝ≥0∞) else A.alive b l p.word) ∂placementLaw s.rate =
      ∫⁻ p, A.alive b l p.word ∂placementLaw s.rate := by
    intro ξ
    have hpm : Measurable fun p : Placement E => A.passTest P b l ξ p.word :=
      hPass.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hpm]
    exact lintegral_congr fun p => hsplit ξ p.word
  change (∫⁻ ξ, poissonLIntegral s.rate (A.passTest P b l ξ) ∂ν) +
      poissonLIntegral s.rate (fun w => A.alive b l w * ENNReal.ofReal (missProb ν P l w)) =
        poissonLIntegral s.rate (A.alive b l)
  rw [show (fun w => A.alive b l w * ENNReal.ofReal (missProb ν P l w)) =
      fun w => ∫⁻ ξ, (if P l ξ w then (0 : ℝ≥0∞) else A.alive b l w) ∂ν from funext hmiss]
  simp only [← lintegral_placementLaw_word]
  calc (∫⁻ ξ, ∫⁻ p, A.passTest P b l ξ p.word ∂placementLaw s.rate ∂ν) +
        ∫⁻ p, ∫⁻ ξ, (if P l ξ p.word then (0 : ℝ≥0∞) else A.alive b l p.word) ∂ν
          ∂placementLaw s.rate
      = (∫⁻ ξ, ∫⁻ p, A.passTest P b l ξ p.word ∂placementLaw s.rate ∂ν) +
        ∫⁻ ξ, ∫⁻ p, (if P l ξ p.word then (0 : ℝ≥0∞) else A.alive b l p.word)
          ∂placementLaw s.rate ∂ν := by
        rw [lintegral_lintegral_swap hsw]
    _ = ∫⁻ ξ, ((∫⁻ p, A.passTest P b l ξ p.word ∂placementLaw s.rate) +
          ∫⁻ p, (if P l ξ p.word then (0 : ℝ≥0∞) else A.alive b l p.word)
            ∂placementLaw s.rate) ∂ν :=
        (lintegral_add_left hm1 _).symm
    _ = ∫⁻ ξ, ∫⁻ p, A.alive b l p.word ∂placementLaw s.rate ∂ν :=
        lintegral_congr fun ξ => hJ ξ
    _ = ∫⁻ p, A.alive b l p.word ∂placementLaw s.rate := by
        simp only [lintegral_const, measure_univ, mul_one]

omit [Fintype E] in
/-- The mean discount times two plus the penalty is at least two. -/
theorem ArmTest.Screen.discount_add_penalty (hs : A.Screen s p ν P b l)
    (x : ℝ) (hx : 0 ≤ x) :
    2 ≤ 2 * (∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ x) ∂ν) + ENNReal.ofReal (p.penalty x) := by
  have := hs.prob
  have hdn : ∀ ξ : ℝ, 0 ≤ p.discount A.timing ξ x := fun ξ => (Real.exp_pos _).le
  have hmeas : Measurable fun ξ : ℝ => p.discount A.timing ξ x := by
    unfold DelayParameters.discount
    fun_prop
  have hint : Integrable (fun ξ : ℝ => p.discount A.timing ξ x) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards [hs.discount_le] with ξ hξ
    rw [Real.norm_of_nonneg (hdn ξ)]
    exact hξ x hx
  have hpen := hs.penalty x hx
  have hI : ENNReal.ofReal (∫ ξ, p.discount A.timing ξ x ∂ν) =
      ∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ x) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hdn)
  have hreal : 2 ≤ 2 * (∫ ξ, p.discount A.timing ξ x ∂ν) + p.penalty x := by linarith
  calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    _ ≤ ENNReal.ofReal (2 * (∫ ξ, p.discount A.timing ξ x ∂ν) + p.penalty x) :=
        ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (2 * (∫ ξ, p.discount A.timing ξ x ∂ν)) +
        ENNReal.ofReal (p.penalty x) := ENNReal.ofReal_add_le
    _ = 2 * (∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ x) ∂ν) +
        ENNReal.ofReal (p.penalty x) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hI]

/-- The multiplier can be integrated before the first waits. -/
theorem ArmTest.Screen.mean_discount (hs : A.Screen s p ν P b l) (h : A.Regular b)
    (hm : Measurable p.penalty) (hr : ∀ e, 0 ≤ s.rate e) :
    let k := threshIdx A.threshold l
    2 * poissonLIntegral s.rate (A.alive b l) ≤
      2 * (∫⁻ ξ, s.mean 1 k (A.alive b l)
        (fun W => ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W))) ∂ν) +
      s.mean 1 k (A.alive b l) (fun W => ENNReal.ofReal (p.penalty (score A.threshold l W))) := by
  intro k
  have := hs.prob
  have := isProbabilityMeasure_expSeqLaw (one_pos : (0 : ℝ) < 1)
  have hK : Measurable (s.kernel 1 k (A.alive b l)) :=
    s.measurable_kernel 1 k (h.test_alive b l).meas
  have hscore : Measurable (score A.threshold l) := by fun_prop
  have hdisc : Measurable fun q : ℝ × (ℕ → ℝ) =>
      ENNReal.ofReal (p.discount A.timing q.1 (score A.threshold l q.2)) := by
    unfold DelayParameters.discount
    fun_prop
  have hdW : ∀ W : ℕ → ℝ, Measurable fun ξ : ℝ =>
      ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) := fun W =>
    hdisc.comp (measurable_id.prodMk (measurable_const (a := W)))
  have hI : Measurable fun W : ℕ → ℝ =>
      ∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) ∂ν :=
    (hdisc.comp measurable_swap).lintegral_prod_right'
  have hone : ∫⁻ W, s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1 =
      poissonLIntegral s.rate (A.alive b l) := by
    have := s.mean_one one_pos hr k (h.test_alive b l)
    simpa only [Search.mean, one_mul] using this
  have hW : ∀ W : ℕ → ℝ, 2 * s.kernel 1 k (A.alive b l) W ≤
      2 * (∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) ∂ν) *
          s.kernel 1 k (A.alive b l) W +
        ENNReal.ofReal (p.penalty (score A.threshold l W)) * s.kernel 1 k (A.alive b l) W := by
    intro W
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hs.discount_add_penalty _ (score_nonneg A.threshold l W))
      zero_le
  have hpen : Measurable fun W : ℕ → ℝ =>
      ENNReal.ofReal (p.penalty (score A.threshold l W)) :=
    (hm.comp hscore).ennreal_ofReal
  have hswap : (∫⁻ ξ, ∫⁻ W, ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) *
        s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1 ∂ν) =
      ∫⁻ W, (∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) ∂ν) *
        s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1 := by
    rw [lintegral_lintegral_swap (hdisc.mul (hK.comp measurable_snd)).aemeasurable]
    exact lintegral_congr fun W => lintegral_mul_const _ (hdW W)
  rw [← hone]
  calc 2 * ∫⁻ W, s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1
      = ∫⁻ W, 2 * s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1 :=
        (lintegral_const_mul' 2 _ (by finiteness)).symm
    _ ≤ ∫⁻ W, (2 * (∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) ∂ν) *
          s.kernel 1 k (A.alive b l) W +
        ENNReal.ofReal (p.penalty (score A.threshold l W)) * s.kernel 1 k (A.alive b l) W)
          ∂expSeqLaw 1 := lintegral_mono hW
    _ = (∫⁻ W, 2 * (∫⁻ ξ, ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W)) ∂ν) *
          s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1) +
        ∫⁻ W, ENNReal.ofReal (p.penalty (score A.threshold l W)) *
          s.kernel 1 k (A.alive b l) W ∂expSeqLaw 1 :=
        lintegral_add_right _ (hpen.mul hK)
    _ = 2 * (∫⁻ ξ, s.mean 1 k (A.alive b l)
          (fun W => ENNReal.ofReal (p.discount A.timing ξ (score A.threshold l W))) ∂ν) +
        s.mean 1 k (A.alive b l) (fun W => ENNReal.ofReal (p.penalty (score A.threshold l W))) := by
        simp only [Search.mean]
        rw [hswap, ← lintegral_const_mul' 2 _ (by finiteness)]
        congr 1
        exact lintegral_congr fun W => mul_assoc _ _ _

/-- The screen price pays for the one-sided misses, averaged over the multiplier. -/
theorem ArmTest.Screen.paid (hs : A.Screen s p ν P b l) (h : A.Regular b)
    (hr : ∀ e, 0 ≤ s.rate e) (hm : Measurable p.penalty) : A.Paid s p (missProb ν P) b l := by
  have hfin : poissonLIntegral s.rate (A.alive b l) ≠ ⊤ := by
    have hle : ∀ w, A.alive b l w ≤ 1 := by
      intro w
      have hsp : 0 ≤ spent A.speed w b l :=
        setIntegral_nonneg measurableSet_Ioo fun r _ => (h.bounds w r).1
      have hsv : survival A.timing A.speed w b l ≤ 1 := by
        unfold survival
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsp) h.budget.le)
      exact (mul_le_mul' (hs.bound w) (ENNReal.ofReal_le_one.mpr hsv)).trans_eq (one_mul 1)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((poissonLIntegral_mono hle).trans_eq (poissonLIntegral_one hr))
  have hc := hs.mean_discount h hm hr
  have he := hs.pass_add_miss h
  have hp := lintegral_mono_ae (hs.prefix_pass h hr)
  rw [← he, mul_add] at hc
  have hf : 2 * (∫⁻ ξ, poissonLIntegral s.rate (A.passTest P b l ξ) ∂ν) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top hfin
      ((le_add_of_nonneg_right bot_le).trans_eq he))
  exact (ENNReal.add_le_add_iff_left hf).mp
    (hc.trans (add_le_add (mul_le_mul_right hp _) le_rfl))

end Percolation.Influence.Clock
