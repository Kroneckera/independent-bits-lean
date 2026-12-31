/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic
public import BernoulliCube.Event
public import Percolation.Law.Classes
public import Percolation.Tools.Probability.FiniteLaw

/-!
# Probabilities of connections under a law of partitions

Outline: `GUIDE.md` §3.1 and §3.3 (probabilities under a law).

Let `μ` be a law on the partitions of a finite set `T` of terminals. The probability of a set `A` of
partitions is `lawProb μ A` (`Percolation.Tools.Probability.FiniteLaw`).

* `alone i` is the partition with the blocks `{i}` and `{i}ᶜ`.
* `connProb μ i j` is the probability that `i` and `j` are joined, and `isolProb μ i` the
  probability that `i` is joined to no other terminal. For the law of a network these are the
  probabilities of the corresponding connection events (`lawProb_termLaw`, `lawProb_siteLaw`,
  `connProb_termLaw`, `isolProb_termLaw`). They are continuous in `μ`, so an inequality between them
  for all bond networks holds on `bondClosure T` (`bondClosure_subset_of_forall_termLaw_mem`). There
  they lie in `[0, 1]` (`lawProb_mem_Icc_of_mem_bondClosure`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*}

/-! ### The partition in which one terminal is alone -/

/-- The partition with the blocks `{i}` and `{i}ᶜ`: the terminal `i` is alone, and all other
terminals are joined. -/
def alone (i : T) : Setoid T :=
  Setoid.block {i}ᶜ

/-- Two distinct terminals are joined in `alone i` when both differ from `i`. -/
@[simp]
theorem alone_rel {i x y : T} : alone i x y ↔ x = y ∨ x ≠ i ∧ y ≠ i :=
  Iff.rfl

/-! ### Connection and isolation -/

variable [Finite T]

/-- The probability that the terminals `i` and `j` are joined. -/
noncomputable def connProb (μ : Setoid T → ℝ) (i j : T) : ℝ :=
  lawProb μ {π | π i j}

/-- Unfolding of `connProb`. -/
theorem connProb_def (μ : Setoid T → ℝ) (i j : T) : connProb μ i j = lawProb μ {π | π i j} :=
  rfl

/-- The connection probability is symmetric. -/
theorem connProb_comm (μ : Setoid T → ℝ) (i j : T) : connProb μ i j = connProb μ j i := by
  simp only [connProb_def, Setoid.comm']

/-- The probability that the terminal `i` is joined to no other terminal. -/
noncomputable def isolProb (μ : Setoid T → ℝ) (i : T) : ℝ :=
  lawProb μ {π | ∀ j, π i j → j = i}

/-- Unfolding of `isolProb`. -/
theorem isolProb_def (μ : Setoid T → ℝ) (i : T) :
    isolProb μ i = lawProb μ {π | ∀ j, π i j → j = i} :=
  rfl

/-- The connection probabilities are continuous in the law. -/
theorem continuous_connProb (i j : T) : Continuous fun μ : Setoid T → ℝ => connProb μ i j :=
  continuous_lawProb _

/-- The isolation probabilities are continuous in the law. -/
theorem continuous_isolProb (i : T) : Continuous fun μ : Setoid T → ℝ => isolProb μ i :=
  continuous_lawProb _

/-! ### Laws of networks -/

section Networks

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (t : T → V) (p : E → ℝ)

/-- **Events of the terminal partition.** The probability of a set of partitions under the law of a
network is the probability that the terminal partition belongs to it. -/
theorem lawProb_termLaw (A : Set (Setoid T)) :
    lawProb (G.termLaw t p) A = bernProb p {ω | G.termPartition t ω ∈ A} := by
  classical
  have h := sum_bernExp_ite_mul p (G.termPartition t) (fun _ => 1) (A.indicator 1)
  simp only [one_mul, bernExp_ite_one] at h
  rw [lawProb, bernProb]
  refine Eq.trans (sum_congr rfl fun π _ => ?_) h
  by_cases hπ : π ∈ A <;> simp [hπ, Network.termLaw_apply]

/-- The connection probabilities under the law of a network. -/
theorem connProb_termLaw (i j : T) :
    connProb (G.termLaw t p) i j = bernProb p {ω | G.conn ω (t i) (t j)} :=
  lawProb_termLaw G t p _

/-- The isolation probabilities under the law of a network. -/
theorem isolProb_termLaw (i : T) :
    isolProb (G.termLaw t p) i = bernProb p {ω | ∀ j, G.conn ω (t i) (t j) → j = i} :=
  lawProb_termLaw G t p _

/-- **Events of the partition in site percolation**: the probability of a set of partitions of the
terminals is the probability that the partition belongs to it. -/
theorem lawProb_siteLaw {K : Type*} [Fintype K] [DecidableEq K] (A : SimpleGraph (T ⊕ K))
    (p : K → ℝ) (E : Set (Setoid T)) :
    lawProb (siteLaw A p) E =
      bernProb p {ω | (siteConn A (Sum.elim (fun _ => true) ω)).comap Sum.inl ∈ E} := by
  classical
  have h := sum_bernExp_ite_mul p
    (fun ω => (siteConn A (Sum.elim (fun _ => true) ω)).comap Sum.inl) (fun _ => 1) (E.indicator 1)
  simp only [one_mul, bernExp_ite_one] at h
  rw [lawProb, bernProb]
  refine (sum_congr rfl fun π _ => ?_).trans h
  by_cases hπ : π ∈ E <;> simp [hπ, siteLaw_apply]

omit [Finite T] in
/-- **From networks to the closed law space.** A closed set that contains the laws of all bond
networks with the terminals `T` contains `bondClosure T`. -/
theorem bondClosure_subset_of_forall_termLaw_mem {S : Set (Setoid T → ℝ)} (hS : IsClosed S)
    (h : ∀ (n m : ℕ) (G : Network (T ⊕ Fin n) (Fin m)) (p : Fin m → ℝ), G.IsBond → IsBias p →
      G.termLaw Sum.inl p ∈ S) : bondClosure T ⊆ S :=
  closure_minimal (fun _ ⟨n, m, G, p, hG, hp, hν⟩ => hν ▸ h n m G p hG hp) hS

end Networks

section Bounds

variable {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T)

include hμ

/-- Probabilities under a law in the closed law space lie in `[0, 1]`. -/
theorem lawProb_mem_Icc_of_mem_bondClosure (A : Set (Setoid T)) : lawProb μ A ∈ Set.Icc 0 1 :=
  ⟨lawProb_nonneg (nonneg_of_mem_bondClosure hμ) A,
    lawProb_le_one (nonneg_of_mem_bondClosure hμ) (sum_eq_one_of_mem_bondClosure hμ) A⟩

/-- Connection probabilities under a law in the closed law space lie in `[0, 1]`. -/
theorem connProb_mem_Icc_of_mem_bondClosure (i j : T) : connProb μ i j ∈ Set.Icc 0 1 :=
  lawProb_mem_Icc_of_mem_bondClosure hμ _

/-- Isolation probabilities under a law in the closed law space lie in `[0, 1]`. -/
theorem isolProb_mem_Icc_of_mem_bondClosure (i : T) : isolProb μ i ∈ Set.Icc 0 1 :=
  lawProb_mem_Icc_of_mem_bondClosure hμ _

end Bounds

end Percolation
