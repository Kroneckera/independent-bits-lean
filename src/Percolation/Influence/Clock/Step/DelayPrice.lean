/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Selection

/-!
# Observable tests for the delay comparison

Separate the pointwise retiming payment from the integration in the age and the two
conditional entropies. All tests below are nonnegative. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- Coefficients for the retiming and the one-sided estimate. -/
structure DelayParameters where
  /-- Linear score penalty in the log likelihood. -/
  linear : ℝ
  /-- Quadratic log-likelihood allowance. -/
  quadratic : ℝ
  /-- Maximum loss in cumulative operational time under promotion at the endpoint. -/
  shift : ℝ
  /-- Constant term of the affine score payment. -/
  intercept : ℝ
  /-- Coefficient of the positive score. -/
  slope : ℝ
  /-- One-sided miss estimate, already doubled. -/
  penalty : ℝ → ℝ
  /-- First moment lower payment for the residual waiting time, including the shift. -/
  credit : ℝ → ℝ
  /-- Scores to which the retiming estimate applies. -/
  accepted : ℝ → Prop
  /-- Last part of a finite duration omitted from the score comparison. -/
  omitTail : ℝ

variable {V E L : Type*} (A : ArmTest E) (s : Search V E) (p : DelayParameters)

/-- A physical age above the offset and below the censor, if present. -/
def Timing.active (t : Timing) (b l : ℝ) : Prop :=
  b < l ∧ ∀ H, t.cut = some H → l < b + H

/-- Ages at which the retiming argument uses the full credit. -/
def DelayParameters.early (t : Timing) (b l : ℝ) : Prop :=
  b < l ∧ ∀ H, t.cut = some H → l ≤ b + H - p.omitTail

/-- The affine test, read on the first arrivals through a fixed age. -/
noncomputable def DelayParameters.fee (h l : ℝ) (W : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.intercept + p.slope * score h l W)

/-- Unnormalized selected observation cost at a physical age. -/
noncomputable def ArmTest.later [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (b l : ℝ) : ℝ≥0∞ :=
  ∫⁻ d : ℝ × Bool,
    if l ≤ b + d.1 then A.observed s (b, d) (p.fee A.threshold l) else 0
    ∂durationBase A.timing.cut

/-- Predicate that the stated price covers this age's loss after integrating the multiplier. -/
def ArmTest.Paid [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (miss : ℝ → List (E × ℝ) → ℝ) (b l : ℝ) : Prop :=
  2 * A.missed s.rate miss b l ≤
    s.mean 1 (threshIdx A.threshold l) (A.alive b l)
      (fun W => ENNReal.ofReal (p.penalty (score A.threshold l W)))

/-- The common assumptions needed to compare the observed clock with the original one. -/
structure ArmTest.Regular (b : ℝ) : Prop where
  /-- Positive offset. -/
  start : 0 < b
  /-- The sampling budget is positive. -/
  budget : 0 < A.timing.budget
  /-- Positive threshold coefficient. -/
  threshold : 0 < A.threshold
  /-- The event is measurable and symmetric. -/
  test : Search.Test A.event
  /-- Measurability in age and placement. -/
  measurable : Measurable fun z : ℝ × Placement E => A.speed z.2.word z.1
  /-- The clock depends only on the unordered set of marked atoms. -/
  perm : ∀ w z, List.Perm w z → A.speed w = A.speed z
  /-- All speeds belong to the unit interval. -/
  bounds : ∀ w l, A.speed w l ∈ Set.Icc (0 : ℝ) 1

/-- The comparison of a successful completion with its promoted prefix. -/
def ArmTest.Promotable [Fintype V] [DecidableEq V] [DecidableEq E]
    (b : ℝ) : Prop :=
  ∀ l, A.timing.active b l → ∀ d : ℝ × Bool, InWindow A.timing.cut (b, d) → l ≤ b + d.1 →
    let u := Real.exp (-(b + d.1))
    ∀ W M : ℕ → ℝ, (∀ i, 0 ≤ W i) → (∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) →
      let q := s.run (threshIdx A.threshold l) W M
      ∀ lo rem : List (E × ℝ),
        (∀ z ∈ lo, 0 < u * (s.rate z.1 - q.2.1 z.1) ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ z ∈ rem, 0 < q.2.1 z.1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) →
        A.selected (b, d) (q.1 ++ rem) ≤ ENNReal.ofReal (Real.exp (p.shift / A.timing.budget)) *
          A.selected (b, d) (q.1.map (fun z => (z.1, u + (1 - u) * z.2)) ++
            lo.map (fun z => (z.1, u * z.2)) ++ rem)

/-- Pure retiming comparison on each supported word, before integrating the scan. -/
def ArmTest.Credited (r : E → ℝ) (b : ℝ) : Prop :=
  ∀ l, A.timing.active b l → p.early A.timing b l → ∀ x, 0 ≤ x → p.accepted x →
    ∀ w : List (E × ℝ), (∀ z ∈ w, z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r z.1) → A.event w ≠ 0 →
      ENNReal.ofReal (survival A.timing A.speed w b l * p.credit x) ≤
        ∫⁻ d : ℝ × Bool, if l ≤ b + d.1 then
          ENNReal.ofReal (endpointWeight A.timing A.speed (b, d) w *
            retimingTest (p.linear * x) p.quadratic (b + d.1 - l)) else 0
          ∂durationBase A.timing.cut

/-- Conditions on the scalar payment including ceiling errors. -/
structure DelayParameters.Valid (A : ArmTest E) (b : ℝ) : Prop where
  /-- Nonnegative affine coefficients and penalties. -/
  nonneg : 0 ≤ p.intercept ∧ 0 ≤ p.slope ∧ 0 ≤ p.linear ∧ 0 ≤ p.quadratic
  /-- Every one-sided miss is at most one. -/
  upper : ∀ x, 0 ≤ x → p.penalty x ≤ 2
  /-- The affine fee, adjusted for promotion, covers the one-sided penalty. -/
  affine : ∀ x, 0 ≤ x → p.accepted x →
    p.penalty x * Real.exp (p.shift / A.timing.budget) ≤ p.credit x * (p.intercept + p.slope * x)
  /-- Prefix log-likelihood bound for a later observation. -/
  prefix_fee : ∀ l, A.timing.active b l → ∀ y, l ≤ y → ∀ W,
    retimingTest (p.linear * score A.threshold l W) p.quadratic (y - l) ≤
      prefixLikelihood (Real.exp (-y)) (waitSum (threshIdx A.threshold l) W)
        (threshIdx A.threshold l)

end Percolation.Influence.Clock
