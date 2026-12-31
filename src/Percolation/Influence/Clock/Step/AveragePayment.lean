/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.WordAverage
public import Percolation.Influence.Clock.Step.EarlyPayment
public import Percolation.Influence.Clock.Step.Shift

/-!
# Averaging the early payment over offsets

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

omit [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V] [Fintype L] [DecidableEq L] in
/-- Either rule for discarded scores gives a nonnegative coefficient. -/
theorem TailBound.nonneg (hc : ∀ H, t.cut = some H → 0 ≤ H) (ht : TailBound t p τ) : 0 ≤ τ := by
  cases ht with
  | full _ => exact le_refl 0
  | @censored H R hH _ _ => exact div_nonneg (mul_nonneg zero_le_two (hc H hH)) (sq_nonneg R)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The mean elapsed time on a single history is measurable in the starting offset. -/
theorem ArmTest.measurable_elapsed {A : ArmTest E} (s : Search V E) (hr : ∀ i, 0 ≤ s.rate i)
    (he : Search.Test A.event) (hu : Measurable fun z : ℝ × Placement E => A.speed z.2.word z.1) :
    Measurable (A.elapsed s) := by
  have := isProbabilityMeasure_placementLaw hr
  have hsel : Measurable fun x : Sample E => ENNReal.ofReal x.1.2.1 * A.selected x.1 x.2.word :=
    measurable_fst.snd.fst.ennreal_ofReal.mul (A.measurable_selected he.measurable hu)
  have hint : ∀ b : ℝ, A.elapsed s b = ∫⁻ d, ∫⁻ p, ENNReal.ofReal d.1 * A.selected (b, d) p.word
      ∂placementLaw s.rate ∂durationBase A.timing.cut := by
    intro b
    rw [ArmTest.elapsed]
    refine lintegral_congr fun d => ?_
    rw [← lintegral_placementLaw_word, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [funext hint]
  exact (hsel.lintegral_prod_right' (ν := placementLaw s.rate)).lintegral_prod_right'
    (ν := durationBase A.timing.cut)

/-- The one-sided budget on a history, averaged over the initial offset. -/
theorem Selection.mean_early_miss_le (H : Selection t M nd.state U)
    (ctrl : DelayControl nd t U h all p miss θ) (ht : TailBound t p τ)
    (hγ : 0 < nd.armDensity z γ) :
    let q := γ.successProb G nd.state (if z then b else a)
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    2 * (∫⁻ b₀, ∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
        A.missed nd.state.rate (miss z γ.label) b₀ l ∂volume ∂t.offset) ≤
      ENNReal.ofReal p.intercept * (∫⁻ b₀, A.elapsed s b₀ ∂t.offset) +
      ENNReal.ofReal p.slope * (∫⁻ b₀, A.observedScore s b₀ ∂t.offset) +
      2 * ENNReal.ofReal (τ * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2)) := by
  intro q A s
  have hae : ∀ᵐ b₀ ∂t.offset, 2 * (∫⁻ l in {l | t.active b₀ l ∧ p.early t b₀ l},
        A.missed nd.state.rate (miss z γ.label) b₀ l) ≤
      ENNReal.ofReal p.intercept * A.elapsed s b₀ + ENNReal.ofReal p.slope * A.observedScore s b₀ +
        2 * ENNReal.ofReal (τ * (γ.interiorProb nd.state * q) * (-Real.log q + Real.log 2)) :=
    (H.early_miss_le ctrl ht).mono fun b₀ hb => hb z γ hγ
  have hr : ∀ e, 0 ≤ s.rate e := fun e => nd.rate_nonneg e
  have he : Search.Test A.event := γ.test_jointTest G nd.state.eqv (if z then b else a)
  have hu : Measurable fun x : ℝ × Placement E => A.speed x.2.word x.1 := H.measurable γ.label
  have hE : Measurable (A.elapsed s) := ArmTest.measurable_elapsed s hr he hu
  have : IsProbabilityMeasure t.offset := H.prob
  rw [← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
  refine le_trans (lintegral_mono_ae hae) ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_left (hE.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one]

end Percolation.Influence.Clock
