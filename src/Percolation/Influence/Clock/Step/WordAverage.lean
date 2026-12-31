/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.WordLoss
public import Percolation.Influence.Clock.Step.ArmSurprise
public import Percolation.Influence.Clock.Step.TailAge
public import Percolation.Influence.Clock.Step.SpeedStable

/-!
# Word averages of the complete and lost durations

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

/-- The ordinary product law on the offset and placement, before the duration is sampled. -/
noncomputable def Timing.startLaw (t : Timing) (r : E → ℝ) : Measure (ℝ × Placement E) :=
  t.offset.prod (placementLaw r)

/-- The labelled selected density integrated against the duration, as a posterior mass. -/
private theorem lintegral_selectedWeight_mul_duration_eq (H : Selection t M nd.state U)
    (j : L) (hd : ∀ᵐ y ∂t.base, 0 ≤ y.2.1) :
    ∫⁻ x : Sample E, nd.selectedWeight t U j x * ENNReal.ofReal x.1.2.1
        ∂(t.base.prod (placementLaw nd.state.rate)) =
      ∫⁻ x : Sample E, ENNReal.ofReal (nd.labelMass (observe t M nd.state U x) j * x.1.2.1)
        ∂t.law nd.state.rate := by
  have hm : Measurable fun x : Sample E => x.1.2.1 := measurable_fst.snd.fst
  refine (Timing.lintegral_law_of_completion
    (f := fun x : Sample E => nd.labelMass (observe t M nd.state U x) j * x.1.2.1)
    (g := fun x : Sample E => nd.selectedWeight t U j x * ENNReal.ofReal x.1.2.1)
    H.alpha nd.rate_nonneg ((H.measurable_labelMass j).mul hm)
    ((H.measurable_selectedWeight nd j).mul hm.ennreal_ofReal) ?_).symm
  filter_upwards [H.labelMass_completion j, hd] with y he hy
  simp only [← mul_assoc (refDensity t.alpha y), ENNReal.ofReal_mul' hy,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (· * ENNReal.ofReal y.2.1) he

omit [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] in
/-- The joint success test of one history is an indicator, hence finite. -/
private theorem jointTest_ne_top_aux (γ : ArmState L V E) (G : Network V E) (π : Setoid V)
    (tgt : V) (w : List (E × ℝ)) : γ.jointTest G π tgt w ≠ ⊤ := by
  unfold ArmState.jointTest
  split_ifs <;> simp

omit [DecidableEq E] in
/-- Tonelli in the order placement, offset, and early window for a finite word functional. -/
private theorem lintegral_wordLoss_test {q : List (E × ℝ) → ℝ≥0∞}
    (hq : Measurable fun w : Placement E => q w.word) (hq' : ∀ w, q w ≠ ⊤)
    {u : Speed E} (hu : Measurable fun x : ℝ × Placement E => u x.2.word x.1)
    {f : ℝ → List (E × ℝ) → ℝ} (hf : Measurable fun x : ℝ × Placement E => f x.1 x.2.word)
    (p : DelayParameters) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    (∫⁻ x, q x.2.word * wordLoss t u p f x.1 x.2.word ∂(t.offset.prod (placementLaw r))) =
      ∫⁻ b, ∫⁻ l in {l | t.active b l ∧ p.early t b l}, ∫⁻ w : Placement E,
        q w.word * (ENNReal.ofReal (survival t u w.word b l) * ENNReal.ofReal (f l w.word))
          ∂placementLaw r ∂volume ∂t.offset := by
  have := isProbabilityMeasure_placementLaw hr
  have hm2 : ∀ b : ℝ, Measurable fun z : Placement E × ℝ => q z.1.word *
      (ENNReal.ofReal (survival t u z.1.word b z.2) * ENNReal.ofReal (f z.2 z.1.word)) := by
    intro b
    have hsp : Measurable fun z : Placement E × ℝ => spent u z.1.word b z.2 :=
      measurable_spent_of_measurable_speed hu measurable_fst measurable_const measurable_snd
    have hsv : Measurable fun z : Placement E × ℝ =>
        ENNReal.ofReal (survival t u z.1.word b z.2) :=
      ((hsp.neg.div_const t.budget).exp).ennreal_ofReal
    have hfz : Measurable fun z : Placement E × ℝ => ENNReal.ofReal (f z.2 z.1.word) :=
      (hf.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
    exact (hq.comp measurable_fst).mul (hsv.mul hfz)
  have hmeas : Measurable fun x : ℝ × Placement E =>
      q x.2.word * wordLoss t u p f x.1 x.2.word :=
    (hq.comp measurable_snd).mul (measurable_wordLoss t p hu hf)
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun b => ?_
  have hin : ∀ w : Placement E, q w.word * wordLoss t u p f b w.word =
      ∫⁻ l in {l | t.active b l ∧ p.early t b l}, q w.word *
        (ENNReal.ofReal (survival t u w.word b l) * ENNReal.ofReal (f l w.word)) ∂volume := by
    intro w
    rw [wordLoss, lintegral_const_mul' _ _ (hq' w.word)]
  calc ∫⁻ w : Placement E, q w.word * wordLoss t u p f b w.word ∂placementLaw r
      = ∫⁻ w : Placement E, ∫⁻ l in {l | t.active b l ∧ p.early t b l}, q w.word *
          (ENNReal.ofReal (survival t u w.word b l) * ENNReal.ofReal (f l w.word))
            ∂volume ∂placementLaw r := lintegral_congr fun w => hin w
    _ = _ := lintegral_lintegral_swap (f := fun (w : Placement E) (l : ℝ) => q w.word *
          (ENNReal.ofReal (survival t u w.word b l) * ENNReal.ofReal (f l w.word)))
        (hm2 b).aemeasurable

/-- The duration sum over labels, as one integral over the offset and the placement. -/
private theorem lintegral_startLaw_labelTest_duration (H : Selection t M nd.state U) :
    (∫⁻ x, ∑ j, nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word
        ∂t.startLaw nd.state.rate) =
      ∑ j, ∫⁻ q : Placement E, nd.labelTest j q.word *
        ∫⁻ b, wordDuration t (U j) b q.word ∂t.offset ∂placementLaw nd.state.rate := by
  have := isProbabilityMeasure_placementLaw nd.rate_nonneg
  have := H.prob
  have hW : ∀ j, Measurable fun y : ℝ × Placement E => wordDuration t (U j) y.1 y.2.word :=
    fun j => measurable_wordDuration t (H.measurable j)
  have hF : Measurable fun x : ℝ × Placement E =>
      ∑ j, nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word :=
    Finset.measurable_sum _ fun j _ =>
      ((nd.measurable_labelTest j).comp measurable_snd).mul (hW j)
  have hmb : ∀ (j : L) (q : Placement E),
      Measurable fun b : ℝ => wordDuration t (U j) b q.word := by
    intro j q
    have hq : Measurable fun b : ℝ => ((b, q) : ℝ × Placement E) := measurable_prodMk_right
    have hc := (hW j).comp hq
    exact hc
  have hI : ∀ j, Measurable fun q : Placement E =>
      ∫⁻ b, wordDuration t (U j) b q.word ∂t.offset :=
    fun j => (hW j).lintegral_prod_left'
  have hin : ∀ q : Placement E,
      (∫⁻ b, ∑ j, nd.labelTest j q.word * wordDuration t (U j) b q.word ∂t.offset) =
        ∑ j, nd.labelTest j q.word * ∫⁻ b, wordDuration t (U j) b q.word ∂t.offset := by
    intro q
    have hmbc : ∀ j, Measurable fun b : ℝ =>
        nd.labelTest j q.word * wordDuration t (U j) b q.word :=
      fun j => (hmb j q).const_mul _
    rw [lintegral_finsetSum _ fun j _ => hmbc j]
    refine sum_congr rfl fun j _ => lintegral_const_mul' _ _ ?_
    exact ((nd.labelTest_le j q.word).trans_lt ENNReal.ofReal_lt_top).ne
  unfold Timing.startLaw
  rw [lintegral_prod_symm _ hF.aemeasurable]
  refine (lintegral_congr fun q => hin q).trans ?_
  have hJ : ∀ j, Measurable fun q : Placement E =>
      nd.labelTest j q.word * ∫⁻ b, wordDuration t (U j) b q.word ∂t.offset :=
    fun j => (nd.measurable_labelTest j).mul (hI j)
  rw [lintegral_finsetSum _ fun j _ => hJ j]

/-- One label of the selected duration, as an integral over the placement. -/
private theorem lintegral_selectedWeight_eq_labelTest (H : Selection t M nd.state U) (j : L) :
    (∫⁻ x : Sample E, nd.selectedWeight t U j x * ENNReal.ofReal x.1.2.1
        ∂(t.base.prod (placementLaw nd.state.rate))) =
      ∫⁻ q : Placement E, nd.labelTest j q.word *
        ∫⁻ b, wordDuration t (U j) b q.word ∂t.offset ∂placementLaw nd.state.rate := by
  refine (H.lintegral_selectedWeight_mul nd j
    (f := fun x : Sample E => ENNReal.ofReal x.1.2.1)
    measurable_fst.snd.fst.ennreal_ofReal).trans ?_
  simp only [wordDuration]

/-- The sum over labels of the completed masses times the duration. -/
private theorem lintegral_sum_labelMass_duration (H : Selection t M nd.state U)
    (sel : Selected nd H) (hon : nd.IntegrableOnset t U) :
    (∑ j, ∫⁻ x : Sample E, ENNReal.ofReal (nd.labelMass (observe t M nd.state U x) j * x.1.2.1)
        ∂t.law nd.state.rate) =
      ENNReal.ofReal (∫ x : Sample E, nd.mass (observe t M nd.state U x) * x.1.2.1
        ∂t.law nd.state.rate) := by
  have hmeas_j : ∀ j, Measurable fun x : Sample E =>
      ENNReal.ofReal (nd.labelMass (observe t M nd.state U x) j * x.1.2.1) :=
    fun j => ((H.measurable_labelMass j).mul measurable_fst.snd.fst).ennreal_ofReal
  have hint : (∑ j, ∫⁻ x : Sample E, ENNReal.ofReal
        (nd.labelMass (observe t M nd.state U x) j * x.1.2.1) ∂t.law nd.state.rate) =
      ∫⁻ x : Sample E, ENNReal.ofReal (nd.mass (observe t M nd.state U x) * x.1.2.1)
        ∂t.law nd.state.rate := by
    rw [← lintegral_finsetSum _ fun j _ => hmeas_j j]
    refine lintegral_congr_ae ?_
    filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
    rw [ClockNode.mass_eq_sum, sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (hx.labelMass_nonneg j) (hy.1.duration_nonneg H.cut)]
  rw [hint]
  refine (ofReal_integral_eq_lintegral_ofReal (sel.integrable_mass_mul_duration hon) ?_).symm
  filter_upwards [sel.admissible, t.ae_law nd.rate_nonneg] with x hx hy
  exact mul_nonneg hx.mass_nonneg (hy.1.duration_nonneg H.cut)

/-- The selected duration as a single integral over words and offsets. -/
theorem Selected.wordDuration_eq (sel : Selected nd H) (hon : nd.IntegrableOnset t U)
    (vol loss : Sample E → ℝ) (cost : Sample E → L → ℝ) :
    (∫⁻ x, ∑ j, nd.labelTest j x.2.word * wordDuration t (U j) x.1 x.2.word
        ∂t.startLaw nd.state.rate) =
      ENNReal.ofReal ((experiment t M nd.state U vol loss cost).duration nd) := by
  have := H.prob
  have hn : ∀ᵐ y ∂t.base, 0 ≤ y.2.1 :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_durationBase t.cut)).mono fun y hy =>
      (hy y.1).duration_nonneg H.cut
  rw [experiment_duration]
  refine (lintegral_startLaw_labelTest_duration H).trans ?_
  refine Eq.trans ?_ (lintegral_sum_labelMass_duration H sel hon)
  refine sum_congr rfl fun j _ => ?_
  exact (lintegral_selectedWeight_eq_labelTest H j).symm.trans
    (lintegral_selectedWeight_mul_duration_eq H j hn)

/-- Without an elapsed-time factor the posterior has mass one. -/
theorem Selection.startLaw_label_mass (H : Selection t M nd.state U) :
    (∫⁻ x, ∑ j, nd.labelTest j x.2.word ∂t.startLaw nd.state.rate) = 1 := by
  have := isProbabilityMeasure_placementLaw nd.rate_nonneg
  have := H.prob
  have hm : Measurable fun x : ℝ × Placement E => ∑ j, nd.labelTest j x.2.word :=
    Finset.measurable_sum _ fun j _ => (nd.measurable_labelTest j).comp measurable_snd
  have hpl : (∫⁻ q : Placement E, ∑ j, nd.labelTest j q.word ∂placementLaw nd.state.rate) = 1 := by
    rw [lintegral_finsetSum _ (f := fun j (q : Placement E) => nd.labelTest j q.word)
      fun j _ => nd.measurable_labelTest j]
    simp only [nd.lintegral_labelTest]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => nd.post_nonneg j, nd.post_sum,
      ENNReal.ofReal_one]
  unfold Timing.startLaw
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [hpl, lintegral_const, measure_univ, mul_one]

/-- The arm-wise one-sided loss of a fixed word, as a placement integral. -/
private theorem armTest_missed_eq (γ : ArmState L V E) (z : Bool) (b₀ l : ℝ)
    (g : ℝ → List (E × ℝ) → ℝ) :
    (nd.armTest t U h z γ).missed nd.state.rate g b₀ l =
      ∫⁻ w : Placement E, γ.jointTest G nd.state.eqv (if z then b else a) w.word *
        (ENNReal.ofReal (survival t (U γ.label) w.word b₀ l) * ENNReal.ofReal (g l w.word))
          ∂placementLaw nd.state.rate := by
  rw [ArmTest.missed, ← lintegral_placementLaw_word]
  refine lintegral_congr fun w => ?_
  simp only [ClockNode.armTest, ArmState.test, ArmTest.alive, mul_assoc]

/-- One arm of the hidden loss, with the label test of the completed word. -/
private theorem lintegral_jointTest_wordLoss_eq (H : Selection t M nd.state U) (h : ℝ)
    (p : DelayParameters) (miss : Bool → L → ℝ → List (E × ℝ) → ℝ)
    (hm : ∀ z j, Measurable fun x : ℝ × Placement E => miss z j x.1 x.2.word) (z : Bool)
    (γ : ArmState L V E) :
    (∫⁻ x, γ.jointTest G nd.state.eqv (if z then b else a) x.2.word *
        wordLoss t (U γ.label) p (miss z γ.label) x.1 x.2.word
          ∂(t.offset.prod (placementLaw nd.state.rate))) =
      ∫⁻ b₀, ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
        (nd.armTest t U h z γ).missed nd.state.rate (miss z γ.label) b₀ l ∂volume ∂t.offset := by
  refine (lintegral_wordLoss_test (q := fun w => γ.jointTest G nd.state.eqv
    (if z then b else a) w) ((γ.test_jointTest G nd.state.eqv (if z then b else a)).measurable)
    (fun w => jointTest_ne_top_aux γ G nd.state.eqv (if z then b else a) w)
    (H.measurable γ.label) (hm z γ.label) p nd.rate_nonneg).trans ?_
  exact lintegral_congr fun b₀ => lintegral_congr fun l => (armTest_missed_eq γ z b₀ l _).symm

/-- The hidden loss equals the integral on the original word with the public label test. -/
theorem Selection.wordLoss_eq (H : Selection t M nd.state U) (h : ℝ) (p : DelayParameters)
    (miss : Bool → L → ℝ → List (E × ℝ) → ℝ)
    (hm : ∀ z j, Measurable fun x : ℝ × Placement E => miss z j x.1 x.2.word) (z : Bool) :
    (∫⁻ x, ∑ j, nd.labelTest j x.2.word * wordLoss t (U j) p (miss z j) x.1 x.2.word
        ∂t.startLaw nd.state.rate) = nd.lostBill t U h p miss z := by
  have := isProbabilityMeasure_placementLaw nd.rate_nonneg
  have := H.prob
  have hpt : ∀ᵐ x ∂(t.offset.prod (placementLaw nd.state.rate)),
      ∑ j, nd.labelTest j x.2.word * wordLoss t (U j) p (miss z j) x.1 x.2.word =
        ∑ γ : ArmState L V E, ENNReal.ofReal (nd.armDensity z γ) *
          (γ.jointTest G nd.state.eqv (if z then b else a) x.2.word *
            wordLoss t (U γ.label) p (miss z γ.label) x.1 x.2.word) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := t.offset)).ae
      (ae_placementLaw_word nd.rate_nonneg)] with x hx
    exact nd.sum_labelTest_mul z x.2.word (fun q hq => (hx q hq).2) fun j =>
      wordLoss t (U j) p (miss z j) x.1 x.2.word
  have hmeas : ∀ γ : ArmState L V E, Measurable fun x : ℝ × Placement E =>
      ENNReal.ofReal (nd.armDensity z γ) * (γ.jointTest G nd.state.eqv (if z then b else a)
        x.2.word * wordLoss t (U γ.label) p (miss z γ.label) x.1 x.2.word) := fun γ =>
    (((γ.test_jointTest G nd.state.eqv (if z then b else a)).measurable.comp measurable_snd).mul
      (measurable_wordLoss t p (H.measurable γ.label) (hm z γ.label))).const_mul _
  unfold Timing.startLaw
  rw [lintegral_congr_ae hpt, lintegral_finsetSum _ fun γ _ => hmeas γ]
  unfold ClockNode.lostBill
  refine sum_congr rfl fun γ _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_jointTest_wordLoss_eq H h p miss hm z γ]

end Percolation.Influence.Clock
