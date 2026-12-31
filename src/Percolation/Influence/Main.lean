/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.Statements
public import Percolation.Influence.BondExponent.Main
public import Percolation.Influence.Explicit.Bound
public import Percolation.Influence.HyperedgeClock.Main
public import Percolation.Influence.LowerBound.Main
public import Percolation.Influence.Statements

/-!
# Proofs of the statements on influences

Outline: `GUIDE.md` §11.

Assembles the proofs of the propositions of `Percolation.Influence.Statements`, and the
unconditional proofs of `InfluencePowerSaving` and `FourPointPowerRate` of
`Percolation.FourPoint.Statements`, with names and types matching `PercolationChallenge.lean`
and `comparator.json`.
-/

@[expose] public section

open scoped Finset

namespace Percolation

universe u v

/-- **The explicit influence bound**: `∑ᵢ Iᵢ ≤ 3000 √(m / ln m) / ln ln m` for at most `m ≥ 3` fair
random hyperedges. -/
theorem explicitInfluenceBound : ExplicitInfluenceBound.{u, v} :=
  fun G _ hp x y _ hcard hm => G.sum_influence_le_three_thousand hp x y hm hcard

/-- **The bond connection norm bound**: for fair edges of a finite bond network, the
`1000 / 501`-norm of their influences on the event that two vertices are joined is at most
`2 max (P, 1 - P)`. -/
theorem bondInfluenceNorm : BondInfluenceNorm.{u, v} :=
  fun hG _ hp _ hS x y => Network.IsBond.sum_influence_rpow_le_two_mul_max hG hp hS x y

/-- **The power saving for weighted influences**: in every finite hyperedge network with `S` a set
of hyperedges, `∑ᵢ∈S 2 min (pᵢ, 1 - pᵢ) Iᵢ ≤ e ^ 60 (∑ᵢ∈S 2 min (pᵢ, 1 - pᵢ)) ^ (49975 / 100000)`
for the event that two vertices are joined. -/
theorem influencePowerSaving : InfluencePowerSaving.{u, v} :=
  fun G _ hp S x y => G.sum_two_mul_min_mul_influence_le_mul_rpow hp S x y

/-- **The four-point inequality with a power rate**:
`0 ≤ v ≤ 1018 ε ^ (1 / 1001)` for every law of four terminals in the closed law space
of bond percolation. -/
theorem fourPointPowerRate : FourPointPowerRate :=
  fun _ hμ => fourCov_le_mul_rpow_of_mem_bondClosure hμ

/-- **A power saving for weighted influences with some exponent below `1/2`**: the existential form
of `influencePowerSaving`. -/
theorem exists_sum_min_mul_influence_le_rpow :
    ∃ C γ : ℝ, γ < 1 / 2 ∧ ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E]
      (G : Network V E) {p : E → ℝ}, BernoulliCube.IsBias p → ∀ (S : Finset E) (x y : V),
        ∑ e ∈ S, 2 * min (p e) (1 - p e) *
          BernoulliCube.influence p ({ω | G.conn ω x y}.indicator 1) e ≤
            C * (∑ e ∈ S, 2 * min (p e) (1 - p e)) ^ γ :=
  ⟨Real.exp 60, 49975 / 100000, by norm_num, influencePowerSaving⟩

/-- **The four-point inequality with some power rate**: the existential form of
`fourPointPowerRate`. -/
theorem exists_fourCov_le_rpow : ∃ C α : ℝ, 0 < α ∧
    ∀ μ ∈ bondClosure (Fin 4), 0 ≤ fourCov μ ∧ fourCov μ ≤ C * crossProb μ ^ α :=
  ⟨1018, 1 / 1001, by norm_num, fourPointPowerRate⟩

end Percolation
