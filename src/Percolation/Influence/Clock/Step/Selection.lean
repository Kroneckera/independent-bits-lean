/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.DelayData

/-!
# Fixed-age disintegration of the selected law

The conditional expectation of a completion event can be used in place of its indicator
against tests of the initially visible marks. This is the form shared by the two exposure
rules. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BernoulliCube Finset
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype E] [DecidableEq E]

/-- Weighted completion probability for a fixed exposure. -/
noncomputable def conditionalTest (s : ClockState V E) (d : Exposure E) (P : (E → Bool) → Prop) :
    ℝ := bernProb (rateBias fun i => d.keep i * s.rate i) {y | P (d.opened ⊔ y)}

/-- Observable high marks suffice to test freshness of the conditional probability. -/
def FreshAt (s : ClockState V E) (d : List (E × ℝ) → Exposure E) (u : ℝ)
    (g : List (E × ℝ) → ℝ) : Prop :=
  ∀ (P : (E → Bool) → Prop) (F : List (E × ℝ) → ℝ),
    (∀ w, F w ∈ Set.Icc (0 : ℝ) 1) → (∀ w z, List.Perm w z → F w = F z) →
    (∀ (m : ℕ) (π : Fin m → E), Measurable fun x : Fin m → ℝ => F (List.ofFn fun i => (π i, x i))) →
    (∀ w z, (∀ p ∈ z, p.2 ≤ u) → F (w ++ z) = F w) →
    open scoped Classical in
    (poissonLIntegral s.rate fun w => ENNReal.ofReal (F w * g w * conditionalTest s (d w) P)) =
      poissonLIntegral s.rate fun w => ENNReal.ofReal
        (F w * g w * (if P (wordOccupied w) then 1 else 0))

/-- The sampling assumptions used to integrate over the duration and the independent marks. -/
structure Selection (t : Timing) (M : Model L V E) (s : ClockState V E)
    (U : L → Speed E) : Prop where
  /-- The offset has mass one. -/
  prob : IsProbabilityMeasure t.offset
  /-- Reference rate. -/
  alpha : 0 < t.alpha
  /-- The mean budget bounds the uncensored density by one. -/
  budget : 1 ≤ t.budget
  /-- The censoring horizon, when present, is nonnegative. -/
  cut : ∀ H, t.cut = some H → 0 ≤ H
  /-- The reference offset is strictly positive. -/
  start : ∀ᵐ b ∂t.offset, 0 < b
  /-- The speeds are bounded between zero and one. -/
  bounds : ∀ j w l, U j w l ∈ Set.Icc (0 : ℝ) 1
  /-- The speed path is insensitive to atom ordering. -/
  perm : ∀ j w z, List.Perm w z → U j w = U j z
  /-- Joint measurability in log age and placement. -/
  measurable : ∀ j, Measurable fun p : ℝ × Placement E => U j p.2.word p.1
  /-- Exposure depends only on the unordered word. -/
  exposure_perm : ∀ l c w z, List.Perm w z → M.exposure s (l,c,w) = M.exposure s (l,c,z)
  /-- Almost every reference observation is a valid thinning and exposure. -/
  valid : ∀ᵐ x ∂t.law s.rate, (observe t M s U x).exposure.Valid s
  /-- Measurable opened coordinates. -/
  opened : Measurable fun x => (observe t M s U x).exposure.opened
  /-- Measurable retained fractions. -/
  keep : Measurable fun x => (observe t M s U x).exposure.keep
  /-- The conditional completion identity for selection and integrated hazard. -/
  fresh : ∀ᵐ x ∂t.offset.prod (durationBase t.cut), ∀ j,
    let d := fun w => M.exposure s (x.age,x.2.2,w)
    FreshAt s d (Real.exp (-x.age)) (endpointWeight t (U j) x) ∧
    FreshAt s d (Real.exp (-x.age))
      (fun w => endpointWeight t (U j) x w * (spent (U j) w x.1 x.age / t.budget))

/-- The labelled selection law runs to completion on every supported contact word. -/
structure Selected {t : Timing} {M : Model L V E} {U : L → Speed E} [Fintype L] [DecidableEq L]
    [Fintype V] {G : Network V E} {a b : V} (nd : ClockNode M G a b)
    (h : Selection t M nd.state U) : Prop where
  /-- The designated rate is retained. -/
  admissible : ∀ᵐ x ∂t.law nd.state.rate, nd.Admissible (observe t M nd.state U x)
  /-- Uncensored words with positive posterior density eventually run at unit speed. -/
  eventual : ∀ j, 0 < nd.density j → ∀ w : List (E × ℝ),
    (∀ p ∈ w, p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < nd.state.rate p.1) →
    M.labelEvent G nd.state j (wordOccupied w) → t.cut = none →
      ∀ᶠ l in Filter.atTop, U j w l = 1

/-- The ordinary law on offsets and the duration base measure, without age tilting. -/
noncomputable def Timing.base (t : Timing) : Measure Tick := t.offset.prod (durationBase t.cut)

end Percolation.Influence.Clock
