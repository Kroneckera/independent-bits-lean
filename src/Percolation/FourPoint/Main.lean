/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.DoubledLadder.Law
public import Percolation.FourPoint.HyperedgeExample
public import Percolation.FourPoint.Statements

/-!
# Proofs of the statements on four terminals

Outline: `GUIDE.md` §9.9.

Assembles the proofs of the counterexamples of `Percolation.FourPoint.Statements`, with names and
types matching `PercolationChallenge.lean` and `comparator.json`. `InfluencePowerSaving` and
`FourPointPowerRate` are proved in `Percolation.Influence.Main`.

`hyperedgeFourPointFails` is proved in its own module (`HyperedgeExample`). Every other statement is
closed here from the library theorems that prove it.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

/-! ### Counterexamples -/

/-- The fair doubled ladder has `ε = 8 ^ (-n)` and `v ≥ ε log (1 / ε) / (4 log 2)`, so no bound
`v ≤ f(ε)` with `f(ε) = o(ε log (1 / ε))` holds on the laws of finite bond networks. -/
theorem fourPointRateLowerBound : FourPointRateLowerBound :=
  ⟨fun n => ⟨DoubledLadder.crossProb_law n, DoubledLadder.crossProb_mul_log_le_fourCov_law n⟩,
    fun _ hf => exists_mem_bondLaws_lt_fourCov_of_isLittleO hf⟩

end Percolation
