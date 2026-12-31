/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Percolation.Network.Basic

/-!
# Laws of terminal partitions

Outline: `GUIDE.md` §3.1.

Let the hyperedges of a network be open independently with probabilities `p`. The open clusters
induce a random partition of the terminals `T`, and its law is a function `Setoid T → ℝ`.

* `Network.termLaw G t p` is the law of `G.termPartition t`.
* `siteLaw A p` is the law for site percolation on a graph `A` with the vertices `T ⊕ K`: the
  terminals `T` are always open, and the site `k : K` is open with probability `p k`.
* `hyperLaws T`, `bondLaws T`, and `siteLaws T` are the sets of terminal-partition laws realized on
  finite hyperedge networks, bond networks, and site graphs with terminals `T`, and `bondClosure T`
  is the topological closure `closure (bondLaws T)` in `Setoid T → ℝ`.
* `lawJoin μ ν` is the law of the supremum `σ ⊔ τ` of independent partitions with laws `μ` and
  `ν`, and `lawComap f μ` is the law of the trace `σ.comap f` along `f : T' → T`.

The values lie in `[0, 1]` when `IsBias p`. Their sum is one for every real vector `p`; the
`Fintype` instance on `Setoid T` in the sums comes from `open scoped Percolation.Partitions`. The
law is continuous in `p` (`Network.continuous_termLaw`), and at biases `0` and `1` it is a point
mass (`Network.termLaw_ite`). The closure of a set of laws of hyperedge networks is compact
(`isCompact_closure_of_subset_hyperLaws`).
-/

@[expose] public section

open BernoulliCube
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V W E T : Type*} [Fintype E] [DecidableEq E]

/-- The law of the partition that the open clusters induce on the terminals `t`, when the
hyperedges are open independently with probabilities `p`. -/
noncomputable def termLaw (G : Network V E) (t : T → V) (p : E → ℝ) (π : Setoid T) : ℝ :=
  bernProb p {ω | G.termPartition t ω = π}

/-- Unfolding of `Network.termLaw`. -/
theorem termLaw_apply (G : Network V E) (t : T → V) (p : E → ℝ) (π : Setoid T) :
    G.termLaw t p π = bernProb p {ω | G.termPartition t ω = π} :=
  rfl

/-- Networks with the same terminal partition in every configuration have the same law. -/
theorem termLaw_congr {G : Network V E} {G' : Network W E} {t : T → V} {t' : T → W}
    (h : ∀ ω, G.termPartition t ω = G'.termPartition t' ω) (p : E → ℝ) :
    G.termLaw t p = G'.termLaw t' p := by
  funext π
  simp only [termLaw, h]

/-- Probabilities of terminal partitions are nonnegative. -/
theorem termLaw_nonneg (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (π : Setoid T) : 0 ≤ G.termLaw t p π :=
  bernProb_nonneg hp _

/-- Probabilities of terminal partitions are at most one. -/
theorem termLaw_le_one (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (π : Setoid T) : G.termLaw t p π ≤ 1 :=
  bernProb_le_one hp _

/-- The probabilities of the terminal partitions add up to one. -/
theorem sum_termLaw_eq_one [Finite T] (G : Network V E) (t : T → V) (p : E → ℝ) :
    ∑ π, G.termLaw t p π = 1 :=
  sum_bernProb_eq_one p (G.termPartition t)

/-- At the bias of a configuration `ω`, the law of a network is the point mass at the terminal
partition of `ω`. -/
theorem termLaw_ite (G : Network V E) (t : T → V) (ω : E → Bool) :
    G.termLaw t (fun e => if ω e then 1 else 0) = Pi.single (G.termPartition t ω) 1 := by
  funext π
  rw [termLaw_apply, bernProb_ite_word, Pi.single_apply]
  by_cases h : G.termPartition t ω = π
  · simp [h]
  · simp [h, Ne.symm h]

/-- The law of a network is continuous in the biases. -/
theorem continuous_termLaw (G : Network V E) (t : T → V) :
    Continuous fun p : E → ℝ => G.termLaw t p :=
  continuous_pi fun _ => continuous_bernProb _

end Network

/-! ### Site percolation -/

variable {T K : Type*} [Fintype K] [DecidableEq K]

/-- The law of the partition of the terminals `T` in site percolation on `A`, when the terminals
are open and the other sites are open independently with probabilities `p`. -/
noncomputable def siteLaw (A : SimpleGraph (T ⊕ K)) (p : K → ℝ) (π : Setoid T) : ℝ :=
  bernProb p {ω | (siteConn A (Sum.elim (fun _ => true) ω)).comap Sum.inl = π}

/-- Unfolding of `siteLaw`. -/
theorem siteLaw_apply (A : SimpleGraph (T ⊕ K)) (p : K → ℝ) (π : Setoid T) :
    siteLaw A p π =
      bernProb p {ω | (siteConn A (Sum.elim (fun _ => true) ω)).comap Sum.inl = π} :=
  rfl

/-- Probabilities of terminal partitions are nonnegative. -/
theorem siteLaw_nonneg (A : SimpleGraph (T ⊕ K)) {p : K → ℝ} (hp : IsBias p) (π : Setoid T) :
    0 ≤ siteLaw A p π :=
  bernProb_nonneg hp _

/-- Probabilities of terminal partitions are at most one. -/
theorem siteLaw_le_one (A : SimpleGraph (T ⊕ K)) {p : K → ℝ} (hp : IsBias p) (π : Setoid T) :
    siteLaw A p π ≤ 1 :=
  bernProb_le_one hp _

/-- The probabilities of the terminal partitions add up to one. -/
theorem sum_siteLaw_eq_one [Finite T] (A : SimpleGraph (T ⊕ K)) (p : K → ℝ) :
    ∑ π, siteLaw A p π = 1 :=
  sum_bernProb_eq_one p fun ω => (siteConn A (Sum.elim (fun _ => true) ω)).comap Sum.inl

/-! ### Classes of terminal-partition laws and their algebra -/

section Classes

/-- Terminal-partition laws realized by finite independent hyperedge networks on `T ⊕ Fin h`. -/
def hyperLaws (T : Type*) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    IsBias p ∧ ν = G.termLaw Sum.inl p}

/-- Membership in `hyperLaws`. -/
theorem mem_hyperLaws_iff {T : Type*} {ν : Setoid T → ℝ} :
    ν ∈ hyperLaws T ↔ ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      IsBias p ∧ ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- Terminal-partition laws realized by finite bond networks (`|e| ≤ 2`) on `T ⊕ Fin h`. -/
def bondLaws (T : Type*) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    G.IsBond ∧ IsBias p ∧ ν = G.termLaw Sum.inl p}

/-- Membership in `bondLaws`. -/
theorem mem_bondLaws_iff {T : Type*} {ν : Setoid T → ℝ} :
    ν ∈ bondLaws T ↔ ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      G.IsBond ∧ IsBias p ∧ ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- Terminal-partition laws realized by finite site-percolation graphs on `T ⊕ Fin h` with
terminals open. -/
def siteLaws (T : Type*) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h : ℕ) (A : SimpleGraph (T ⊕ Fin h)) (p : Fin h → ℝ),
    IsBias p ∧ ν = siteLaw A p}

/-- Membership in `siteLaws`. -/
theorem mem_siteLaws_iff {T : Type*} {ν : Setoid T → ℝ} :
    ν ∈ siteLaws T ↔ ∃ (h : ℕ) (A : SimpleGraph (T ⊕ Fin h)) (p : Fin h → ℝ),
      IsBias p ∧ ν = siteLaw A p :=
  Iff.rfl

/-- The closure of a set of laws of hyperedge networks is compact: it lies in the cube
`[0, 1] ^ Setoid T`. -/
theorem isCompact_closure_of_subset_hyperLaws {T : Type*} {S : Set (Setoid T → ℝ)}
    (hS : S ⊆ hyperLaws T) : IsCompact (closure S) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).closure_of_subset fun _ hμ => by
    obtain ⟨_, _, G, _, hp, rfl⟩ := hS hμ
    exact Set.mem_univ_pi.2 fun π => ⟨G.termLaw_nonneg _ hp π, G.termLaw_le_one _ hp π⟩

/-- The closed terminal-partition law space `K(T) = closure (bondLaws T)` in `Setoid T → ℝ`. -/
def bondClosure (T : Type*) : Set (Setoid T → ℝ) :=
  closure (bondLaws T)

/-- Unfolding of `bondClosure`. -/
theorem bondClosure_def (T : Type*) : bondClosure T = closure (bondLaws T) :=
  rfl

/-- Convolution on the partition join semilattice: the law of `σ ⊔ τ` for independent partitions
of laws `μ` and `ν`. -/
noncomputable def lawJoin {T : Type*} [Finite T] (μ ν : Setoid T → ℝ) (π : Setoid T) : ℝ :=
  ∑ σ : Setoid T, ∑ τ : Setoid T, if σ ⊔ τ = π then μ σ * ν τ else 0

/-- Unfolding of `lawJoin`. -/
theorem lawJoin_apply {T : Type*} [Finite T] (μ ν : Setoid T → ℝ) (π : Setoid T) :
    lawJoin μ ν π =
      ∑ σ : Setoid T, ∑ τ : Setoid T, if σ ⊔ τ = π then μ σ * ν τ else 0 :=
  rfl

/-- Pushforward of a partition law along the trace `σ ↦ σ.comap f` for `f : T' → T`. -/
noncomputable def lawComap {T T' : Type*} [Finite T] (f : T' → T) (μ : Setoid T → ℝ)
    (π : Setoid T') : ℝ :=
  ∑ σ : Setoid T, if σ.comap f = π then μ σ else 0

/-- Unfolding of `lawComap`. -/
theorem lawComap_apply {T T' : Type*} [Finite T] (f : T' → T) (μ : Setoid T → ℝ)
    (π : Setoid T') :
    lawComap f μ π = ∑ σ : Setoid T, if σ.comap f = π then μ σ else 0 :=
  rfl

end Classes

end Percolation
