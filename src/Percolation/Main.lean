/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.BHK
public import Percolation.Elimination.CovarianceCap
public import Percolation.Elimination.External
public import Percolation.Elimination.NormalForm
public import Percolation.Elimination.Regeneration
public import Percolation.Elimination.Surplus
public import Percolation.Elimination.Transfer
public import Percolation.PathComparison.Main
public import Percolation.Statements

/-!
# Proofs of the main statements

Outline: `GUIDE.md` §5.5.

Assembles the proofs of every proposition in `Percolation.Statements`.
-/

@[expose] public section

namespace Percolation

universe u v

/-- Monotone covariance transfer for an avoiding cluster, in conditional form. -/
theorem covarianceTransfer : CovarianceTransfer :=
  fun G _ hp _ _ hq _ hf => G.exists_avoidCov_eq_avoidCondCov hp hq hf

/-- External representation of rooted covariance. -/
theorem externalRepresentation : ExternalRepresentation :=
  fun G _ hp _ _ hq _ => G.exists_external hp hq

/-- The maximum-weight and the chain normal forms of an avoiding cluster functional. -/
theorem clusterNormalForm : ClusterNormalForm :=
  fun G _ hp B _ hF hF0 => ⟨G.exists_normalForm hp B hF hF0, G.exists_chain_normalForm hp B hF hF0⟩

/-- Kozma–Nitzan Conjecture 1, in the generalized surplus form for signed monotone cluster
functionals with an excluded set. -/
theorem kozmaNitzan : KozmaNitzan :=
  fun G _ hp A B _ hF _ => G.surplus_le hp A B hF

/-- `BHK06` Theorem 1.1 for exact open hyperedge clusters. -/
theorem bhkTwoSet : BHKTwoSet :=
  fun G _ hp U X Y _ _ => G.openCluster_twoSet_le hp U X Y

/-- `BHK06` Theorem 1.4 for the open hyperedge clusters of two separated root sets and signed
monotone functions. -/
theorem bhkRepulsion : BHKRepulsion :=
  fun G _ hp A B _ _ => G.openCluster_repulsion hp A B

/-- Classical four-point covariance cap for connection events. -/
theorem covarianceCap : CovarianceCap :=
  fun G _ hp => G.covariance_cap hp

/-- Separated-cluster squared covariance regeneration contraction by `1 - P(A ≁ B)`, and the
sharpness of this constant. -/
theorem regenerationContraction : RegenerationContraction :=
  ⟨fun G _ hp => G.regeneration_sq_le hp, fun hq => exists_regeneration_sq_eq hq⟩

/-- Path comparison (Feng, Theorem 2) for bond networks with finitely many bonds. -/
theorem pathComparison : PathComparison :=
  fun _ hG _ hp o A T _ h => hG.pathComparison hp o A T h

/-- Hyperedge path comparison, without division, for networks whose hyperedges have at most `k`
vertices, from `Network.pathComparison_of_card_le`. -/
theorem hyperedgePathComparison : HyperedgePathComparison.{u, v} :=
  fun _ _ hk hG _ hp o A T _ h => Network.pathComparison_of_card_le hk hG hp o A T h

end Percolation
