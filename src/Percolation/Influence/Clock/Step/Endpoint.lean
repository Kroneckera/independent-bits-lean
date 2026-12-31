/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Account
public import Percolation.Influence.Clock.Scan.PrefixTransfer
public import Percolation.Tools.Probability.WaitExpMoment

/-!
# Observation ages and completed scans

Use an uncensored exponential reference age or place its tail at a finite cutoff.
A scan reads exponential waits and uniform marks, with a fresh independent completion
on the remaining intervals. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- Offset, elapsed time, and an indicator of censoring. -/
abbrev Tick := ℝ × ℝ × Bool

/-- The observation age. -/
def Tick.age (x : Tick) : ℝ := x.1 + x.2.1

/-- The observation law for durations, relative to Lebesgue measure and a possible atom. -/
noncomputable def refDensity (α : ℝ) (x : Tick) : ℝ :=
  (if x.2.2 then 1 else α) * Real.exp (-α * x.2.1)

/-- On uncensored durations, the ordinary law uses the exponential density. -/
@[simp] theorem refDensity_false (α b v : ℝ) :
    refDensity α (b, v, false) = α * Real.exp (-α * v) := rfl

/-- The weight of the atom is the surviving tail probability. -/
@[simp] theorem refDensity_true (α b v : ℝ) :
    refDensity α (b, v, true) = Real.exp (-α * v) := one_mul _

/-- Base measure on elapsed durations: Lebesgue measure with a possible censoring atom. -/
noncomputable def durationBase : Option ℝ → Measure (ℝ × Bool)
  | none => (volume.restrict (Set.Ioi (0 : ℝ))).map fun v => (v, false)
  | some H => (volume.restrict (Set.Ioo (0 : ℝ) H)).map (fun v => (v, false)) +
      Measure.dirac (H, true)

/-- A fixed or random initial offset, followed by a reference duration. -/
noncomputable def tickLaw (ν : Measure ℝ) (α : ℝ) (cut : Option ℝ) : Measure Tick :=
  (ν.prod (durationBase cut)).withDensity fun x => ENNReal.ofReal (refDensity α x)

/-- Uniform offset on an open interval. -/
noncomputable def offsetLaw (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (b - a)) • volume.restrict (Set.Ioo a b)

/-- The physical ages are nonnegative and the censoring bit encodes the endpoint atom. -/
def InWindow (cut : Option ℝ) (x : Tick) : Prop :=
  match cut with
  | none => 0 < x.2.1 ∧ x.2.2 = false
  | some H => (x.2.1 ∈ Set.Ioo 0 H ∧ x.2.2 = false) ∨ (x.2.1 = H ∧ x.2.2 = true)

/-- Clock observations consist of a time and a one-mark placement. -/
abbrev Sample (E : Type*) := Tick × Placement E

/-- A scan's deterministic choices, independent of the clock's age and sampling densities. -/
structure Search (V E : Type*) where
  /-- The underlying network. -/
  network : Network V E
  /-- Public partition before this scan. -/
  partition : Setoid V
  /-- Deterministic decision at a frontier. -/
  chooseNext : Finset V → Finset E → Option E
  /-- Count every atom, rather than just those merging different classes. -/
  allAtoms : Bool
  /-- Maximum number of attempts between arrivals. -/
  fuel : ℕ
  /-- The fresh lengths at the beginning of the scan. -/
  rate : E → ℝ
  /-- Vertices in the starting component. -/
  initial : Finset V
  /-- Edges excluded from the search. -/
  done : Finset E

namespace Search

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (s : Search V E)

/-- The first `k` arrivals and unexamined lengths, before the residual completion. -/
noncomputable def run (k : ℕ) (W U : ℕ → ℝ) :=
  scanPrefix s.network s.partition s.chooseNext s.allAtoms s.fuel k s.rate s.initial s.done W U

/-- Conditional mean of a test of the completion at intensity `v`, over all marks. -/
noncomputable def kernel (v : ℝ) (k : ℕ) (F : List (E × ℝ) → ℝ≥0∞) (W : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ U,
    let p := s.run k W U
    poissonLIntegral (fun i => v * p.2.1 i) (fun w => F (p.1 ++ w)) ∂unitSeqLaw

/-- Joint unnormalized integral of a prefix statistic and a completion test. -/
noncomputable def mean (v : ℝ) (k : ℕ) (F : List (E × ℝ) → ℝ≥0∞)
    (f : (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ W, f W * s.kernel v k F W ∂expSeqLaw v

/-- A completion test that does not read the order of the atoms and is measurable on
all finite mark cubes. -/
structure Test (F : List (E × ℝ) → ℝ≥0∞) : Prop where
  /-- Only the multiset of marked atoms matters. -/
  perm : ∀ w z, List.Perm w z → F w = F z
  /-- The marks for each fixed word of names are measurable. -/
  meas : ∀ (m : ℕ) (π : Fin m → E), Measurable fun u : Fin m → ℝ =>
    F (List.ofFn fun i => (π i, u i))

/-- Restore a full word by promoting the high word and independently inserting low marks. -/
noncomputable def restore (u : ℝ) (F : List (E × ℝ) → ℝ≥0∞) (w : List (E × ℝ)) : ℝ≥0∞ :=
  poissonLIntegral (fun e => u * s.rate e) fun z =>
    F (w.map (fun p => (p.1, u + (1 - u) * p.2)) ++ z.map (fun p => (p.1, u * p.2)))

/-- Ignoring the waits leaves the original Poisson law at intensity `v`. -/
theorem mean_one {v : ℝ} (hv : 0 < v) (hr : ∀ e, 0 ≤ s.rate e) (k : ℕ)
    {F : List (E × ℝ) → ℝ≥0∞} (hF : Test F) :
    s.mean v k F (fun _ => 1) = poissonLIntegral (fun i => v * s.rate i) F := by
  simp only [mean, one_mul]
  exact (scanPrefix_poisson_law s.network s.partition s.chooseNext s.allAtoms s.fuel k hv hr
    s.initial s.done hF.perm hF.meas).symm

end Search
end Percolation.Influence.Clock
