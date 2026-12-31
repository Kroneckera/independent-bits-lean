/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Layout
import Mathlib.Tactic.IntervalCases

/-!
# Costs of marginal elimination

A step with overlap `c` replaces a marginal of size `m + 1` by marginals of sizes `m` and
`c + 1`. The cost counts the fresh labels in the step and in both subproblems. We compute
it for sizes up to eight using the sample counts for the rectangular star families.
See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

namespace Percolation.BondPair

/-- Overlap chosen for each marginal of size three through eight. -/
def stepC : ℕ → ℕ
  | 5 | 6 => 2
  | 7 => 3
  | 8 => 4
  | _ => 1

/-- Extra labels needed to eliminate one marginal, defined to be zero outside sizes 3–8. -/
def elimCost : ℕ → ℕ
  | 3 => addStepLabels 2 1
  | 4 => addStepLabels 3 1 + elimCost 3
  | 5 => addStepLabels 4 2 + elimCost 4 + elimCost 3
  | 6 => addStepLabels 5 2 + elimCost 5 + elimCost 3
  | 7 => addStepLabels 6 3 + elimCost 6 + elimCost 4
  | 8 => addStepLabels 7 4 + elimCost 7 + elimCost 5
  | _ => 0

/-- The overlap is nonempty and both new marginals are strictly smaller. -/
theorem stepC_bounds {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 8) :
    1 ≤ stepC k ∧ stepC k < k - 1 := by
  interval_cases k <;> simp only [stepC] <;> omega

/-- Marginals on at most two labels need no additional terminals. -/
theorem elimCost_eq_zero {k : ℕ} (hk : k ≤ 2) : elimCost k = 0 := by
  interval_cases k <;> simp only [elimCost]

/-- Recurrence for the label cost of the chosen step. -/
theorem elimCost_step {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 8) :
    elimCost k = addStepLabels (k - 1) (stepC k) + elimCost (k - 1) +
      elimCost (stepC k + 1) := by
  interval_cases k <;> simp only [elimCost, stepC, Nat.reduceSub, Nat.reduceAdd, Nat.add_zero]

/-- Exact recursive costs, including the six monitor labels at every arity step. -/
theorem elimCost_values :
    elimCost 3 = 33 ∧ elimCost 4 = 98 ∧ elimCost 5 = 299 ∧ elimCost 6 = 850 ∧
      elimCost 7 = 2290 ∧ elimCost 8 = 6373 := by
  obtain ⟨⟨h₂, l₁⟩, ⟨h₃, -⟩, ⟨h₄, l₂⟩, ⟨h₅, -⟩, ⟨h₆, l₃⟩, h₇, l₄⟩ := rectHL_values
  simp only [elimCost, addStepLabels_eq, h₂, h₃, h₄, h₅, h₆, h₇, l₁, l₂, l₃, l₄, and_self]

/-- Total number of fresh labels for a list of marginals of size at most eight. -/
def specElimCost {n : ℕ} (ms : MargSpec n) : ℕ := (ms.map fun s => elimCost s.1).sum

/-- No additional terminals are needed if only the pair matrix is read. -/
@[simp] theorem specElimCost_nil (n : ℕ) : specElimCost ([] : MargSpec n) = 0 := List.sum_nil

/-- Contributions to the cost add over the list. -/
@[simp] theorem specElimCost_cons {n : ℕ} (s : Σ k, Fin k ↪ Fin n) (ms : MargSpec n) :
    specElimCost (s :: ms) = elimCost s.1 + specElimCost ms := List.sum_cons

/-- Relabelling does not change any of the arities. -/
@[simp] theorem specElimCost_mapLabels {n m : ℕ} (f : Fin n ↪ Fin m) (ms : MargSpec n) :
    specElimCost (ms.mapLabels f) = specElimCost ms := by
  simp only [specElimCost, MargSpec.mapLabels, List.map_map, Function.comp_def]

end Percolation.BondPair
