/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Order.Partition.Finpartition
public import Percolation.DisjointOccurrence.Defs
public import Percolation.Network.Cluster

/-!
# Statements on disjoint occurrence

Outline: `GUIDE.md` §6.7.

The headline theorems of this part are recorded here as `def … : Prop`, without proofs. This file
imports only definitions, and `PercolationChallenge.lean` tests the proofs of
`Percolation.DisjointOccurrence.Main` against it.

* Reimer's inequality for families of arbitrary events and in its cardinality form.
* Log-concavity of the rank of independent random elements of a matroid.
* Gladkov's Conjecture 1.4: log-concavity and root monotonicity of the number of disjoint open
  connections, for hyperedge networks and directed multigraphs.
* Even clusters and pairings: the identity of events and the hafnian bound.
* The sharp Loomis–Whitney inequality for disjoint occurrences of one increasing event.
* Failure of root monotonicity for general increasing events.

The special cases and steps (finite Bernoulli products, random matrices, vertex-disjoint and
edge-disjoint paths, four points, the Loomis–Whitney inequality for a family, small total mass, the
transfer to one bias, failure of log-concavity) are library theorems.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation

universe u v w

/-! ### Reimer's inequality -/

/-- **Reimer's inequality**, in its two forms.

* *Families of events*: for a finite family of arbitrary events on a countable product of finite
  probability spaces, the probability that they occur disjointly is at most the product of their
  probabilities. Finite Bernoulli products are the case of two-point spaces
  (`bernProb_boxAll_le_prod`).
* *Cardinality form*: `|A □ B| ≤ |A ∩ (B ⊕ z)|` on the Boolean cube, for every shift `z`. The
  all-ones shift gives the antipodal form `|A ∩ σ(B)|`. -/
def Reimer : Prop :=
  (∀ {ι : Type u} [Countable ι] {α : ι → Type v} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {J : Type w} [Fintype J] (A : J → Set (∀ i, α i)),
    Measure.infinitePi μ (boxAll A) ≤ ∏ j, Measure.infinitePi μ (A j)) ∧
  ∀ {ι : Type u} [Finite ι] (A B : Set (ι → Bool)) (z : ι → Bool),
    (box A B).ncard ≤ (A ∩ {x | (fun i => xor (x i) (z i)) ∈ B}).ncard

/-! ### Independent elements of a matroid -/

/-- **Log-concavity of the rank of independent random elements** of a matroid `M`: the tail
`k ↦ P(rk {X₁, …, Xₙ} ≥ k)` is log-concave when `X₁, …, Xₙ` are independent and take finitely many
values. -/
def RankTailLogConcave : Prop :=
  ∀ {α : Type u} (M : Matroid α) {ι : Type v} [Fintype ι] {Ω : ι → Type w} [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (X : ∀ i, Ω i → α) (k : ℕ),
    (Measure.pi μ).real {ω | (k : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i))} *
        (Measure.pi μ).real {ω | ((k + 2 : ℕ) : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i))} ≤
      (Measure.pi μ).real {ω | ((k + 1 : ℕ) : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i))} ^ 2

/-! ### Disjoint open paths -/

/-- **Gladkov's Conjecture 1.4**: let `f(k)` be the probability of `k` disjoint open connections
from `s` to `t`. Then `f` is log-concave, `f(k) f(k + 2) ≤ f(k + 1) ^ 2`, and its `k`-th root does
not increase, `f(k + 1) ^ k ≤ f(k) ^ (k + 1)`. Both hold for networks with countably many
hyperedges (disjoint sets of open hyperedges) and for directed multigraphs with countably many arcs
(arc-disjoint open directed paths). Edge-disjoint paths in a simple graph are the case of its bond
network (`edgeDisjointPaths_logConcave`). -/
def GladkovConjecture : Prop :=
  (∀ {V : Type u} {E : Type v} [Countable E] (G : Network V E) (p : E → unitInterval) (s t : V)
    (k : ℕ), G.disjointPathProb p s t k * G.disjointPathProb p s t (k + 2) ≤
        G.disjointPathProb p s t (k + 1) ^ 2 ∧
      G.disjointPathProb p s t (k + 1) ^ k ≤ G.disjointPathProb p s t k ^ (k + 1)) ∧
  ∀ {V : Type u} {E : Type v} [Countable E] (tail head : E → V) (p : E → unitInterval) (s t : V)
    (k : ℕ),
    let f : ℕ → ℝ := fun k => (Measure.infinitePi fun e => Ber(true, false, p e)).real
      (boxPow {ω | Relation.ReflTransGen
        (fun x y => ∃ e, ω e = true ∧ tail e = x ∧ head e = y) s t} k)
    f k * f (k + 2) ≤ f (k + 1) ^ 2 ∧ f (k + 1) ^ k ≤ f k ^ (k + 1)

/-! ### Even clusters and pairings -/

/-- **Even clusters and pairings**: in a multigraph, every cluster contains an even number of the
vertices of `T` exactly when, for some partition of `T` into pairs, the two vertices of each pair
are joined and these connections occur disjointly. Hence, by the BK inequality, the probability of
this event is at most the hafnian `∑_M ∏_{{x, y} ∈ M} P(x ∼ y)` over the partitions `M` of `T` into
pairs. For four vertices this is
`P(Even_{abcd}) ≤ P_{ab} P_{cd} + P_{ac} P_{bd} + P_{ad} P_{bc}`
(`Network.bernProb_four_point_le_pairing`). -/
def EvenClustersHafnian : Prop :=
  (∀ {V : Type u} {E : Type v} [DecidableEq V] [Fintype V] [Finite E] (G : Network V E),
    G.IsBond → ∀ T : Finset V,
      {ω | ∀ v, Even (T ∩ G.cluster ω {v}).card} =
        ⋃ M ∈ {M : Finpartition T | ∀ P ∈ M.parts, P.card = 2},
          boxAll fun P : M.parts => {ω | ∀ x ∈ P.val, ∀ y ∈ P.val, G.conn ω x y}) ∧
  ∀ {V : Type u} {E : Type v} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    (G : Network V E), G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ T : Finset V,
      bernProb p {ω | ∀ v, Even (T ∩ G.cluster ω {v}).card} ≤
        ∑ M : Finpartition T with ∀ P ∈ M.parts, P.card = 2,
          ∏ P ∈ M.parts, bernProb p {ω | ∀ x ∈ P, ∀ y ∈ P, G.conn ω x y}

/-! ### The Loomis–Whitney inequality for increasing events -/

/-- **Sharp Loomis–Whitney inequality for disjoint occurrences of one increasing event**: for an
increasing event `A ≠ univ` and generating weights `l ≥ 0`,
`(k + 1) ^ k Z(A^{□(k+1)}) ^ k ≤ k! Z(A^{□k}) ^ (k + 1)`, and the constant `k! / (k + 1) ^ k` is
best possible: for every smaller `c` some increasing event violates the inequality with `c`. -/
def BoxPowLoomisWhitney : Prop :=
  (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {l : ι → ℝ}, (∀ i, 0 ≤ l i) →
    ∀ {A : Set (ι → Bool)}, IsUpperSet A → A ≠ Set.univ → ∀ k : ℕ,
      (k + 1 : ℝ) ^ k * openWeight l (boxPow A (k + 1)) ^ k ≤
        k.factorial * openWeight l (boxPow A k) ^ (k + 1)) ∧
  ∀ (k : ℕ) {c : ℝ}, c < k.factorial / (k + 1 : ℝ) ^ k →
    ∃ (n : ℕ) (l : Fin n → ℝ) (A : Set (Fin n → Bool)), (∀ i, 0 ≤ l i) ∧ IsUpperSet A ∧
      A ≠ Set.univ ∧ c * openWeight l (boxPow A k) ^ (k + 1) < openWeight l (boxPow A (k + 1)) ^ k

/-! ### What fails for general increasing events -/

/-- **Root monotonicity fails at every step and every bias**: for `k ≥ 2`, every `p ∈ (0, 1)`, and
every constant `C`, some increasing event violates
`P(A^{□(k+1)}) ^ k ≤ C * P(A^{□k}) ^ (k + 1)`. The case `k = 2` also refutes the inequality of
Shearer type for three equal events, and with the BK inequality it refutes log-concavity
(`exists_bernProb_const_boxPow_two_sq_lt`). So Gladkov's Conjecture 1.4 is special to connection
events. -/
def BoxPowRootMonotoneFails : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ {p : ℝ}, p ∈ Set.Ioo 0 1 → ∀ C : ℝ,
    ∃ (n : ℕ) (A : Set (Fin n → Bool)), IsUpperSet A ∧
      C * bernProb (fun _ => p) (boxPow A k) ^ (k + 1) <
        bernProb (fun _ => p) (boxPow A (k + 1)) ^ k

end Percolation
