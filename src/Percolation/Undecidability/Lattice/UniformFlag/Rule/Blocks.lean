/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Scales
public import Percolation.Undecidability.Lattice.Labels

/-!
# Scale and clock blocks for a bias-independent inequality

Outline: `GUIDE.md` §10.18. The scale block bounds the subcritical parameters of an accepted
placement. The clock has a logarithmic upper bound and admits placements with a prescribed
asymptotic time. Both blocks share label zero, so the two witnessing placements can be combined.
-/

@[expose] public section

open Filter PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- A block of pair tests returning a positive scale at accepted placements. -/
structure ScaleBlock where
  /-- Label budget, including the common origin. -/
  labels : ℕ
  /-- Rational residuals tested at a placement. -/
  tests : List (RatForm (ℕ × ℕ))
  /-- Scale read from the same labels. -/
  scale : RatForm (ℕ × ℕ)

/-- A clock using the origin and a block of labels starting at a variable offset. -/
structure ClockBlock where
  /-- Number of labels other than the origin. -/
  extraLabels : ℕ
  /-- Clock tests at the given offset. -/
  tests : ℕ → List (RatForm (ℕ × ℕ))
  /-- Time read by the clock. -/
  time : ℕ → LogForm (ℕ × ℕ)
  /-- Measured log-distances controlling the clock time. -/
  dists : ℕ → List (LogForm (ℕ × ℕ))

/-- The reciprocal of an accepted scale bounds the full subcritical scale. -/
def ScaleBlock.Sound (d : ℕ) (ph : ScaleBlock) : Prop :=
  ∀ p : unitInterval, 0 < p → p < criticalBias d → ∀ x : ℕ → Site d,
    Accepts ph.tests (pairReading p x) →
      ph.scale.Defined (pairReading p x) ∧
      0 < ph.scale.eval (pairReading p x) ∧
      ph.scale.eval (pairReading p x) < 1 / 2 ∧
      fullSubcriticalScale d p ≤ 1 / ph.scale.eval (pairReading p x)

/-- The residuals and the positive scale can be made arbitrarily small simultaneously. -/
def ScaleBlock.Complete (d : ℕ) (ph : ScaleBlock) : Prop :=
  ∀ p : unitInterval, 0 < p → p < criticalBias d → ∀ ε : ℝ, 0 < ε →
    ∃ f : ℕ → Site d, f 0 = 0 ∧ ∀ x : ℕ → Site d,
      (∀ k < ph.labels, x k = f k) →
        AcceptsWithin ε ph.tests (pairReading p x) ∧
        ph.scale.Defined (pairReading p x) ∧
        0 < ph.scale.eval (pairReading p x) ∧ ph.scale.eval (pairReading p x) < ε

/-- The time is nonnegative and bounded logarithmically in the largest measured distance. -/
def ClockBlock.Sound (d : ℕ) (cl : ClockBlock) (C : ℕ) : Prop :=
  1 ≤ C ∧ ∀ (o : ℕ) (p : unitInterval), 0 < p → p < criticalBias d → ∀ x : ℕ → Site d,
    Accepts (cl.tests o) (pairReading p x) →
      (cl.time o).Defined (pairReading p x) ∧
      (cl.time o).ArgsNonneg (pairReading p x) ∧
      0 ≤ (cl.time o).eval (pairReading p x) ∧
      (∀ E ∈ cl.dists o, E.Defined (pairReading p x) ∧ E.ArgsNonneg (pairReading p x) ∧
        0 ≤ E.eval (pairReading p x)) ∧
      ∀ L : ℝ, 0 ≤ L → (∀ E ∈ cl.dists o, E.eval (pairReading p x) ≤ L) →
        (cl.time o).eval (pairReading p x) ≤ C * Real.log (subcriticalScale d p * (1 + L))

/-- Along a family of placements the time is asymptotic to `(d - 1) / 2 * log h` up to an
additive constant, with vanishing residuals and at most cubic growth of measured distances. -/
def ClockBlock.Complete (d : ℕ) (cl : ClockBlock) : Prop :=
  ∀ o : ℕ, 1 ≤ o → ∀ p : unitInterval, 0 < p → p < criticalBias d →
    ∃ (f : ℕ → ℕ → Site d) (Cₜ Cₗ : ℝ), 0 < Cₗ ∧ (∀ h, f h 0 = 0) ∧
      ∀ x : ℕ → ℕ → Site d, (∀ h, x h 0 = 0) →
        (∀ h k, k < cl.extraLabels → x h (o + k) = f h (o + k)) →
          (∀ r ∈ cl.tests o, r.Vanishes atTop (fun h => pairReading p (x h))) ∧
          Tendsto (fun h => (cl.time o).eval (pairReading p (x h)) -
            ((d : ℝ) - 1) / 2 * Real.log h) atTop (𝓝 Cₜ) ∧
          ∀ᶠ h in atTop, (cl.time o).Defined (pairReading p (x h)) ∧
            ∀ E ∈ cl.dists o, E.Defined (pairReading p (x h)) ∧
              E.eval (pairReading p (x h)) ≤ Cₗ * (h : ℝ) ^ 3

/-- Label of the first clock's first fresh site. -/
def clock1Off (nPhase : ℕ) : ℕ := nPhase

/-- Label of the second clock's first fresh site. -/
def clock2Off (nPhase nClock : ℕ) : ℕ := nPhase + nClock

/-- First frame label, following both clocks. -/
def frameOff (nPhase nClock : ℕ) : ℕ := nPhase + 2 * nClock

/-- Frame column `j`. -/
def uLabel (nPhase nClock j : ℕ) : ℕ := frameOff nPhase nClock + j

/-- The third anchor, placed opposite the first frame column. -/
def cLabel (nPhase nClock d : ℕ) : ℕ := frameOff nPhase nClock + d

/-- The first member of probe pair `i`. -/
def yLabel (nPhase nClock d i : ℕ) : ℕ := frameOff nPhase nClock + d + 1 + 2 * i

/-- The second member of probe pair `i`. -/
def y'Label (nPhase nClock d i : ℕ) : ℕ := yLabel nPhase nClock d i + 1

/-- First available label after the frame and probes. -/
def markOff (nPhase nClock d : ℕ) : ℕ := frameOff nPhase nClock + 3 * d + 1

/-- Pack the unknowns and three extra coordinates into groups of size `d`. -/
def numMarks (d b : ℕ) : ℕ := (b + 3 + d - 1) / d

/-- Label carrying group `k`. -/
def markLabel (nPhase nClock d k : ℕ) : ℕ := markOff nPhase nClock d + k

/-- Total budget of the scale block, two clocks, frame, probes and marks. -/
def ruleLabels (nPhase nClock d b : ℕ) : ℕ := markOff nPhase nClock d + numMarks d b

/-- Closed form of the label budget. -/
theorem ruleLabels_def (nPhase nClock d b : ℕ) :
    ruleLabels nPhase nClock d b =
      nPhase + 2 * nClock + 3 * d + 1 + (b + 3 + d - 1) / d := rfl

end Percolation.Lattice.UniformFlag
