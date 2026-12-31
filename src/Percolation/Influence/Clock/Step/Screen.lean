/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ArmEstimate
public import Percolation.Influence.Clock.Step.AgeTransfer
public import Percolation.Influence.Clock.Step.AgeAverage

/-!
# Random threshold tests on a single arm

The multiplier determines both the disclosure threshold and the displacement charged
when comparing survival factors. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- At a physical age, an auxiliary multiplier chooses the disclosure level for a port. -/
abbrev Pass (E : Type*) := ℝ → ℝ → List (E × ℝ) → Prop

open Classical in
/-- The probability that the port fails the threshold test. -/
noncomputable def missProb {E : Type*} (ν : Measure ℝ) (P : Pass E) (l : ℝ)
    (w : List (E × ℝ)) : ℝ := ∫ ξ, if P l ξ w then (0 : ℝ) else 1 ∂ν

/-- Exponential lower bound on the promoted fraction, before averaging the multiplier. -/
noncomputable def DelayParameters.discount (p : DelayParameters) (t : Timing) (ξ x : ℝ) : ℝ :=
  Real.exp (-(ξ * (p.linear * x + p.shift / t.budget) + p.quadratic * ξ ^ 2))

/-- The word after promoting a high prefix and inserting low marks. -/
def promoted {E : Type*} (u : ℝ) (pre lo rem : List (E × ℝ)) : List (E × ℝ) :=
  pre.map (fun z => (z.1, u + (1 - u) * z.2)) ++ lo.map (fun z => (z.1, u * z.2)) ++ rem

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- One-sided comparison at a fixed physical age and with a random threshold multiplier. -/
structure ArmTest.Screen (A : ArmTest E) (s : Search V E) (p : DelayParameters) (ν : Measure ℝ)
    (P : Pass E) (b l : ℝ) : Prop where
  /-- Probability law of the multiplier. -/
  prob : IsProbabilityMeasure ν
  /-- Joint measurability of the port test at this age. -/
  measurable : MeasurableSet {z : ℝ × Placement E | P l z.1 z.2.word}
  /-- Symmetry of the test in atom order. -/
  perm : ∀ ξ w z, List.Perm w z → (P l ξ w ↔ P l ξ z)
  /-- The selected survival mass is a subprobability. -/
  bound : ∀ w, A.event w ≤ 1
  /-- Nonnegative multiplier, giving a valid splitting threshold. -/
  range : ∀ᵐ ξ ∂ν, 0 ≤ ξ ∧ ξ * Real.exp (-l) < 1
  /-- Discount inequality averaged over the multiplier. -/
  penalty : ∀ x, 0 ≤ x → 2 * (1 - ∫ ξ, p.discount A.timing ξ x ∂ν) ≤ p.penalty x
  /-- The discount is at most one on nonnegative scores. -/
  discount_le : ∀ᵐ ξ ∂ν, ∀ x, 0 ≤ x → p.discount A.timing ξ x ≤ 1
  /-- Prefix likelihood bound for each multiplier. -/
  prefix_le : ∀ᵐ ξ ∂ν, ∀ W, let k := threshIdx A.threshold l
    Real.exp (-(ξ * p.linear * score A.threshold l W + p.quadratic * ξ ^ 2)) ≤
      prefixLikelihood (ξ * Real.exp (-l)) (waitSum k W) k
  /-- Promotion gives success and a passing port, up to the change of clock speed. -/
  pass : ∀ᵐ ξ ∂ν, let u := ξ * Real.exp (-l)
    ∀ W M : ℕ → ℝ, (∀ i, 0 ≤ W i) → (∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) →
      let q := s.run (threshIdx A.threshold l) W M
      ∀ lo rem : List (E × ℝ),
        (∀ z ∈ lo, 0 < u * (s.rate z.1 - q.2.1 z.1) ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ z ∈ rem, 0 < q.2.1 z.1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) →
        let w := promoted u q.1 lo rem
        A.alive b l (q.1 ++ rem) ≠ 0 → P l ξ w ∧
          A.alive b l (q.1 ++ rem) ≤ ENNReal.ofReal (Real.exp (ξ * p.shift / A.timing.budget)) *
            A.alive b l w

end Percolation.Influence.Clock
