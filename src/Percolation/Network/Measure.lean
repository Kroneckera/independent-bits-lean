/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Measure
public import Percolation.Law.Basic
public import Percolation.Network.Cluster

/-!
# Percolation under Mathlib's product of Bernoulli measures

Outline: `GUIDE.md` §2.6.

For opening probabilities `p : E → unitInterval`, the law of the configuration of a finite network
is the product `Measure.pi fun e => Ber(true, false, p e)` of Mathlib's Bernoulli measures. The
finite sums `bernExp` and `bernProb` of this library are integrals and probabilities under this
measure:

* `Network.bernExp_cluster_eq_integral`: the mean of a function of a cluster is an integral.
* `Network.bernProb_conn_eq_measureReal`: a connection probability is the measure of the connection
  event.
* `Network.termLaw_eq_map_measureReal`: the law of the terminal partition is the image of the
  product measure under `Network.termPartition`, for the discrete `MeasurableSpace` on partitions
  from `open scoped Percolation.Partitions`.
-/

@[expose] public section

open BernoulliCube MeasureTheory ProbabilityTheory
open scoped Percolation.Partitions

namespace Percolation.Network

variable {V E T : Type*} [Fintype E] [DecidableEq E] (G : Network V E)

/-- The mean of a function of the cluster of `U` is its integral against the product of the
Bernoulli measures. -/
theorem bernExp_cluster_eq_integral [Fintype V] (p : E → unitInterval) (U : Finset V)
    (f : Finset V → ℝ) :
    bernExp (fun e => (p e : ℝ)) (fun ω => f (G.cluster ω U)) =
      ∫ ω, f (G.cluster ω U) ∂Measure.pi fun e => Ber(true, false, p e) :=
  bernExp_eq_integral p _

/-- A connection probability is the measure of the connection event. -/
theorem bernProb_conn_eq_measureReal (p : E → unitInterval) (x y : V) :
    bernProb (fun e => (p e : ℝ)) {ω | G.conn ω x y} =
      (Measure.pi fun e => Ber(true, false, p e)).real {ω | G.conn ω x y} :=
  bernProb_eq_measureReal p _

/-- The law of the terminal partition is the image of the product of the Bernoulli measures under
`G.termPartition t`. -/
theorem termLaw_eq_map_measureReal (t : T → V) (p : E → unitInterval) (π : Setoid T) :
    G.termLaw t (fun e => (p e : ℝ)) π =
      ((Measure.pi fun e => Ber(true, false, p e)).map (G.termPartition t)).real {π} := by
  rw [map_measureReal_apply .of_discrete .of_discrete]
  exact bernProb_eq_measureReal p _

end Percolation.Network
