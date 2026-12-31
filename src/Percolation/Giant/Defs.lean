/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Rates
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
public import Percolation.Network.CycleRank

/-!
# Masses of the largest clusters: definitions

Outline: `GUIDE.md` §8.1.

Let `w` be a weight on a finite set `V`, and let `r` be a partition of `V`, such as the partition
`G.conn ω` into the open clusters of a network. The mass of a class is the sum of its weights.

* `IsProbWeight w` says that `w` is a probability weight: `w ≥ 0` and `∑ v, w v = 1`.
* `Setoid.mergePair r P` joins the two classes in `P`.
* `Setoid.mass r w U` is the total mass of the classes that meet `U`; `r.mass w {v}` is the mass of
  the class of `v`.
* `Setoid.topMass r w k` is the largest total mass of `k` classes, `S_k = L₁ + ⋯ + L_k`.
* `Setoid.nthMass r w k` is the `k`-th largest mass of a class, `L_k = S_k - S_{k-1}`.
* `Setoid.softMass r w Λ` is the soft macroscopic mass `∑_C w(C) (1 - exp (-Λ w(C)))`, and
  `softKernel` is the function of the bound for its variance.
* `HasCappedMergers G w a F` says that a merger of clusters of masses `x` and `y` changes `F` by at
  most `min {x, y, a}`.
* `openBy ξ t` is the configuration at time `t` when the hyperedge `e` opens at the time `ξ e`,
  `clockLaw rate` is the law of independent exponential opening times, and
  `Network.hittingTime G w ξ s` is the first time at which some cluster has mass at least `s`.
* `ClockGraph` is a finite connected multigraph with positive rates, and `IsAldousSequence` collects
  the hypotheses of Aldous's Conjecture 3.2.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace Setoid

variable {V : Type*} (π : Setoid V)

/-- The partition obtained by joining the two classes in `P`. -/
def mergePair (P : Sym2 (Quotient π)) : Setoid V :=
  (block {q | q ∈ P}).comap (Quotient.mk π)

/-- A pair merger adds exactly the connections within the selected classes. -/
theorem mergePair_apply (P : Sym2 (Quotient π)) (x y : V) :
    π.mergePair P x y ↔ π x y ∨ (⟦x⟧ : Quotient π) ∈ P ∧ (⟦y⟧ : Quotient π) ∈ P := by
  rw [mergePair, comap_rel, block_rel, Quotient.eq]
  rfl

/-- Representatives give the same merger by adjoining one two-point block. -/
@[simp]
theorem mergePair_mk (x y : V) :
    π.mergePair s(⟦x⟧, ⟦y⟧) = π ⊔ block {x, y} := by
  ext a b
  simp only [mergePair_apply, sup_block_pair_iff, Sym2.mem_iff, Quotient.eq]

/-- A merger preserves every old connection. -/
theorem le_mergePair (P : Sym2 (Quotient π)) : π ≤ π.mergePair P :=
  fun a b h => (π.mergePair_apply P a b).2 (.inl h)

end Setoid

namespace Setoid

variable {V : Type*} [Fintype V] (r : Setoid V) (w : V → ℝ)

/-! ### Masses of the classes of a partition -/

open Classical in
/-- The total weight of the classes of `r` that meet `U`. -/
noncomputable def mass (U : Finset V) : ℝ :=
  ∑ v with ∃ u ∈ U, r u v, w v

open Classical in
/-- Unfolding of `Setoid.mass`. -/
theorem mass_def (U : Finset V) : r.mass w U = ∑ v with ∃ u ∈ U, r u v, w v :=
  rfl

/-- For the partition into open clusters, the mass is the weight of the cluster of `U`. -/
theorem mass_conn {E : Type*} (G : Percolation.Network V E) (ω : E → Bool) (U : Finset V) :
    (G.conn ω).mass w U = ∑ v ∈ G.cluster ω U, w v :=
  rfl

/-- No classes have mass zero. -/
@[simp]
theorem mass_empty : r.mass w ∅ = 0 := by
  simp [mass]

variable {r w} in
/-- Masses are nonnegative. -/
theorem mass_nonneg (hw : ∀ v, 0 ≤ w v) (U : Finset V) : 0 ≤ r.mass w U :=
  sum_nonneg fun v _ => hw v

variable {w} in
/-- A coarser partition and a larger set of roots give a larger mass. -/
theorem mass_mono (hw : ∀ v, 0 ≤ w v) {r s : Setoid V} (h : r ≤ s) {U W : Finset V} (hU : U ⊆ W) :
    r.mass w U ≤ s.mass w W := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hw v
  obtain ⟨u, hu, huv⟩ := (mem_filter.1 hv).2
  exact mem_filter.2 ⟨mem_univ v, u, hU hu, h huv⟩

variable {r w} in
/-- A mass is at most the total weight. -/
theorem mass_le_sum (hw : ∀ v, 0 ≤ w v) (U : Finset V) : r.mass w U ≤ ∑ v, w v :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hw v

/-- The largest total weight of `k` classes: the sum `S_k = L₁ + ⋯ + L_k` of the `k` largest
masses. The classes are given by a set of at most `k` representatives. -/
noncomputable def topMass (k : ℕ) : ℝ :=
  ({U | #U ≤ k} : Finset (Finset V)).sup' (filter_nonempty_iff.2 ⟨∅, mem_univ _, by simp⟩)
    (r.mass w)

variable {r w} in
/-- The defining property of `Setoid.topMass`. -/
theorem topMass_le_iff {k : ℕ} {a : ℝ} :
    r.topMass w k ≤ a ↔ ∀ U : Finset V, #U ≤ k → r.mass w U ≤ a := by
  rw [topMass, sup'_le_iff]
  simp only [mem_filter, mem_univ, true_and]

variable {r w} in
/-- The classes of at most `k` vertices have total mass at most `S_k`. -/
theorem mass_le_topMass {k : ℕ} {U : Finset V} (hU : #U ≤ k) : r.mass w U ≤ r.topMass w k :=
  topMass_le_iff.1 le_rfl U hU

/-- The maximum in the definition of `S_k` is attained. -/
theorem exists_mass_eq_topMass (k : ℕ) : ∃ U : Finset V, #U ≤ k ∧ r.mass w U = r.topMass w k := by
  obtain ⟨U, hU, h⟩ := exists_mem_eq_sup' (s := ({U | #U ≤ k} : Finset (Finset V)))
    (filter_nonempty_iff.2 ⟨∅, mem_univ _, by simp⟩) (r.mass w)
  exact ⟨U, by simpa using hU, h.symm⟩

/-- `S_0 = 0`. -/
@[simp]
theorem topMass_zero : r.topMass w 0 = 0 := by
  obtain ⟨U, hU, h⟩ := r.exists_mass_eq_topMass w 0
  rw [← h, card_eq_zero.1 (Nat.le_zero.1 hU), mass_empty]

variable {w} in
/-- `S_k` grows with the partition and with `k`. -/
theorem topMass_mono (hw : ∀ v, 0 ≤ w v) {r s : Setoid V} (h : r ≤ s) {k l : ℕ} (hk : k ≤ l) :
    r.topMass w k ≤ s.topMass w l :=
  topMass_le_iff.2 fun _ hU => (mass_mono hw h subset_rfl).trans (mass_le_topMass (hU.trans hk))

variable {r w} in
/-- `S_k` is at most the total weight. -/
theorem topMass_le_sum (hw : ∀ v, 0 ≤ w v) (k : ℕ) : r.topMass w k ≤ ∑ v, w v :=
  topMass_le_iff.2 fun U _ => mass_le_sum hw U

variable {r w} in
/-- `S_k` is nonnegative. -/
theorem topMass_nonneg (k : ℕ) : 0 ≤ r.topMass w k :=
  (r.mass_empty w).symm.trans_le (mass_le_topMass (by simp))

/-- The `k`-th largest mass `L_k` of a class, for `k ≥ 1`: the difference `S_k - S_{k-1}`. It is
zero if there are fewer than `k` classes. -/
noncomputable def nthMass (k : ℕ) : ℝ :=
  r.topMass w k - r.topMass w (k - 1)

/-- `L_{k+1} = S_{k+1} - S_k`. -/
theorem nthMass_succ (k : ℕ) : r.nthMass w (k + 1) = r.topMass w (k + 1) - r.topMass w k :=
  rfl

/-- The largest mass is `L₁ = S₁`. -/
theorem nthMass_one : r.nthMass w 1 = r.topMass w 1 := by
  simp [nthMass]

variable {r w} in
/-- The ordered masses are nonnegative. -/
theorem nthMass_nonneg (hw : ∀ v, 0 ≤ w v) (k : ℕ) : 0 ≤ r.nthMass w k :=
  sub_nonneg.2 (topMass_mono hw le_rfl (Nat.sub_le k 1))

/-- The soft macroscopic mass `∑_C w(C) (1 - exp (-Λ w(C)))`, written as a sum over the vertices.
It counts the mass of the classes of mass well above `1 / Λ`. -/
noncomputable def softMass (Λ : ℝ) : ℝ :=
  ∑ v, w v * (1 - Real.exp (-(Λ * r.mass w {v})))

/-- Unfolding of `Setoid.softMass`. -/
theorem softMass_def (Λ : ℝ) :
    r.softMass w Λ = ∑ v, w v * (1 - Real.exp (-(Λ * r.mass w {v}))) :=
  rfl

end Setoid

namespace Percolation

/-- A probability weight on a finite set: nonnegative numbers with sum one. -/
structure IsProbWeight {V : Type*} [Fintype V] (w : V → ℝ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ v, 0 ≤ w v
  /-- The weights have sum one. -/
  sum_eq_one : ∑ v, w v = 1

/-- The function `K` in the bound for the variance of the soft mass. Its values lie in `[0, 1)` for
`a > 0`, and its limit at `0` is `0`; the value of the formula at `a = 0` is never used, because it
is multiplied by the weight of a cluster of mass zero. -/
noncomputable def softKernel (a : ℝ) : ℝ :=
  1 - (1 - Real.exp (-(2 * a))) / (2 * a) + (2 * a ^ 2 / 3 - 2 * a) * Real.exp (-a) +
    a * Real.exp (-(2 * a))

/-- Unfolding of `softKernel`. -/
theorem softKernel_def (a : ℝ) : softKernel a =
    1 - (1 - Real.exp (-(2 * a))) / (2 * a) + (2 * a ^ 2 / 3 - 2 * a) * Real.exp (-a) +
      a * Real.exp (-(2 * a)) :=
  rfl

/-! ### Capped mergers -/

/-- `F` has **mergers capped by `a`**: opening an edge that merges two clusters of masses `x` and
`y` changes `F` by at most `min {x, y, a}`. The function `F` need not be monotone. -/
def HasCappedMergers {V E : Type*} [Fintype V] [DecidableEq E] (G : Network V E) (w : V → ℝ)
    (a : ℝ) (F : Setoid V → ℝ) : Prop :=
  ∀ (ω : E → Bool) (e : E), ∀ x ∈ G.members e, ∀ y ∈ G.members e, ¬G.conn ω x y →
    |F (G.conn (Function.update ω e true)) - F (G.conn ω)| ≤
      min (min ((G.conn ω).mass w {x}) ((G.conn ω).mass w {y})) a

/-! ### Exponential clocks -/

section Clocks

variable {V E : Type*}

/-- The configuration at time `t` when the hyperedge `e` opens at the time `ξ e`. -/
noncomputable def openBy (ξ : E → ℝ) (t : ℝ) : E → Bool :=
  fun e => decide (ξ e ≤ t)

/-- A hyperedge is open at time `t` when its opening time is at most `t`. -/
@[simp]
theorem openBy_eq_true {ξ : E → ℝ} {t : ℝ} {e : E} : openBy ξ t e = true ↔ ξ e ≤ t := by
  simp [openBy]

/-- More hyperedges are open at later times. -/
theorem openBy_mono (ξ : E → ℝ) : Monotone (openBy ξ) := fun s t h e => by
  simp only [Bool.le_iff_imp, openBy_eq_true]
  exact fun he => he.trans h

/-- The law of independent exponential opening times with the rates `rate e`. -/
noncomputable def clockLaw [Fintype E] (rate : E → ℝ) : Measure (E → ℝ) :=
  Measure.pi fun e => expMeasure (rate e)

/-- Unfolding of `clockLaw`. -/
theorem clockLaw_def [Fintype E] (rate : E → ℝ) :
    clockLaw rate = Measure.pi fun e => expMeasure (rate e) :=
  rfl

/-- The first time at which some cluster has mass at least `s`. -/
noncomputable def Network.hittingTime [Fintype V] (G : Network V E) (w : V → ℝ) (ξ : E → ℝ)
    (s : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ s ≤ (G.conn (openBy ξ t)).topMass w 1}

/-- Unfolding of `Network.hittingTime`. -/
theorem Network.hittingTime_def [Fintype V] (G : Network V E) (w : V → ℝ) (ξ : E → ℝ) (s : ℝ) :
    G.hittingTime w ξ s = sInf {t | 0 ≤ t ∧ s ≤ (G.conn (openBy ξ t)).topMass w 1} :=
  rfl

end Clocks

/-! ### Aldous's conjecture -/

/-- A finite connected multigraph with positive rates on its edges. The edge `e` opens at an
exponential time of rate `rate e`, independently of the other edges. -/
structure ClockGraph where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The multigraph. -/
  graph : Network (Fin numVertices) (Fin numEdges)
  /-- Every edge has at most two ends. -/
  isBond : graph.IsBond
  /-- The graph is connected. -/
  conn_true : ∀ x y, graph.conn (fun _ => true) x y
  /-- The rates of the edges. -/
  rate : Fin numEdges → ℝ
  /-- The rates are positive. -/
  rate_pos : ∀ e, 0 < rate e

namespace ClockGraph

variable (A : ClockGraph)

/-- The law of the opening times. -/
noncomputable def law : Measure (Fin A.numEdges → ℝ) :=
  clockLaw A.rate

/-- The number of vertices of the `k`-th largest cluster at time `t`, divided by the number of all
vertices. -/
noncomputable def fraction (k : ℕ) (t : ℝ) (ξ : Fin A.numEdges → ℝ) : ℝ :=
  (A.graph.conn (openBy ξ t)).nthMass (fun _ => (A.numVertices : ℝ)⁻¹) k

/-- The expected fraction of the vertices in the largest cluster at time `t`. -/
noncomputable def meanFraction (t : ℝ) : ℝ :=
  ∫ ξ, A.fraction 1 t ξ ∂A.law

/-- The first time at which the largest cluster contains the fraction `s` of the vertices. -/
noncomputable def hittingTime (s : ℝ) (ξ : Fin A.numEdges → ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ s ≤ A.fraction 1 t ξ}

/-- The hitting time of a graph is that of its network with equal weights. -/
theorem hittingTime_eq (s : ℝ) (ξ : Fin A.numEdges → ℝ) :
    A.hittingTime s ξ = A.graph.hittingTime (fun _ => (A.numVertices : ℝ)⁻¹) ξ s := by
  simp only [hittingTime, fraction, Setoid.nthMass_one, Network.hittingTime]

end ClockGraph

/-- The hypotheses of Aldous's Conjecture 3.2 for a sequence of graphs: the number of vertices tends
to infinity, the giant cluster emerges at times of order one, and it is unique, that is, the second
largest cluster stays small at all times. -/
structure IsAldousSequence (A : ℕ → ClockGraph) : Prop where
  /-- The number of vertices tends to infinity. -/
  tendsto_numVertices : Tendsto (fun n => (A n).numVertices) atTop atTop
  /-- There is no giant cluster at small times. -/
  tendsto_limsup : Tendsto (fun t => limsup (fun n => (A n).meanFraction t) atTop) (𝓝[>] 0) (𝓝 0)
  /-- The giant cluster contains almost all vertices at large times. -/
  tendsto_liminf : Tendsto (fun t => liminf (fun n => (A n).meanFraction t) atTop) atTop (𝓝 1)
  /-- The supremum over the time of the second largest fraction tends to zero in probability. -/
  tendsto_second : ∀ ε > 0,
    Tendsto (fun n => (A n).law.real {ξ | ∃ t, 0 ≤ t ∧ ε ≤ (A n).fraction 2 t ξ}) atTop (𝓝 0)

end Percolation
