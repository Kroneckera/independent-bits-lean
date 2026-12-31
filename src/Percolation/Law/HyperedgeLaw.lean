/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Probability

/-!
# The law of one hyperedge

Outline: `GUIDE.md` §3.5.

`hyperedgeLaw S q` is the law of the partition of the terminals `T` when there is only one
hyperedge, with the members `S`, and it is open with probability `q`: the block of `S` has the
probability `q`, and the finest partition the probability `1 - q`. It is the law of one random bit
(`Percolation.coinLaw`).

* `lawProb_hyperedgeLaw`: the probability of a set of partitions; in particular the distribution
  function (`lawProb_Iic_hyperedgeLaw_of_le`, `lawProb_Iic_hyperedgeLaw_of_not_le`).
* `hyperedgeLaw_bot`, `isolProb_hyperedgeLaw_of_mem`, `isolProb_hyperedgeLaw_of_notMem`: the mass of
  `⊥` and the isolation probabilities. These numbers are multiplicative under joins
  (`lawJoin_apply_bot`, `isolProb_lawJoin`), so they give the laws of small networks.

The realization by a network is in `Percolation.Law.TransformClasses`.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*}

/-- The law of one hyperedge `S` of probability `q`. -/
noncomputable def hyperedgeLaw (S : Finset T) (q : ℝ) : Setoid T → ℝ :=
  coinLaw q ⊥ (Setoid.block (S : Set T))

/-- Unfolding of `hyperedgeLaw`. -/
theorem hyperedgeLaw_def (S : Finset T) (q : ℝ) :
    hyperedgeLaw S q = coinLaw q ⊥ (Setoid.block (S : Set T)) :=
  rfl

/-- The masses of the law of one hyperedge. -/
theorem hyperedgeLaw_apply (S : Finset T) (q : ℝ) (π : Setoid T) :
    hyperedgeLaw S q π =
      q * (if Setoid.block (S : Set T) = π then 1 else 0) + (1 - q) * if ⊥ = π then 1 else 0 := by
  simp only [hyperedgeLaw, coinLaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    eq_comm, add_comm]

/-- The law of one hyperedge is nonnegative when `q` is a probability. -/
theorem hyperedgeLaw_nonneg (S : Finset T) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (π : Setoid T) : 0 ≤ hyperedgeLaw S q π :=
  coinLaw_nonneg hq _ _ π

variable [Finite T]

open scoped Classical in
/-- The probability of an event under the law of one hyperedge. -/
theorem lawProb_hyperedgeLaw (S : Finset T) (q : ℝ) (A : Set (Setoid T)) :
    lawProb (hyperedgeLaw S q) A =
      (if Setoid.block (S : Set T) ∈ A then q else 0) + if ⊥ ∈ A then 1 - q else 0 :=
  (lawProb_coinLaw q _ _ A).trans (add_comm _ _)

/-- The distribution function of one hyperedge, below a partition that joins its members. -/
theorem lawProb_Iic_hyperedgeLaw_of_le (S : Finset T) (q : ℝ) {π : Setoid T}
    (h : Setoid.block (S : Set T) ≤ π) : lawProb (hyperedgeLaw S q) (Set.Iic π) = 1 := by
  classical
  simp [lawProb_hyperedgeLaw, h]

/-- The distribution function of one hyperedge, below a partition that separates two of its
members. -/
theorem lawProb_Iic_hyperedgeLaw_of_not_le (S : Finset T) (q : ℝ) {π : Setoid T}
    (h : ¬Setoid.block (S : Set T) ≤ π) : lawProb (hyperedgeLaw S q) (Set.Iic π) = 1 - q := by
  classical
  simp [lawProb_hyperedgeLaw, h]

/-- The law of one hyperedge has total mass one. -/
theorem sum_hyperedgeLaw (S : Finset T) (q : ℝ) : ∑ π, hyperedgeLaw S q π = 1 :=
  sum_coinLaw q _ _

/-- A hyperedge with two members or more leaves all terminals separated with the probability
`1 - q`. -/
theorem hyperedgeLaw_bot {S : Finset T} (hS : 1 < S.card) (q : ℝ) :
    hyperedgeLaw S q ⊥ = 1 - q := by
  have hnot : ¬Setoid.block (S : Set T) ≤ ⊥ := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
    exact hab (Setoid.block_le_iff.1 h a (Finset.mem_coe.2 ha) b (Finset.mem_coe.2 hb))
  simpa only [Set.Iic_bot, lawProb_singleton] using lawProb_Iic_hyperedgeLaw_of_not_le S q hnot

/-- A member of a hyperedge with two members or more is isolated with the probability `1 - q`. -/
theorem isolProb_hyperedgeLaw_of_mem {S : Finset T} (hS : 1 < S.card) {i : T} (hi : i ∈ S)
    (q : ℝ) : isolProb (hyperedgeLaw S q) i = 1 - q := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hS i
  have hnot : ¬Setoid.block (S : Set T) ≤ alone i := fun h =>
    (alone_rel.1 (Setoid.block_le_iff.1 h i (Finset.mem_coe.2 hi) j (Finset.mem_coe.2 hj))).elim
      (hne ·.symm) fun e => e.1 rfl
  rw [isolProb_eq_lawProb_Iic]
  exact lawProb_Iic_hyperedgeLaw_of_not_le S q hnot

/-- A terminal outside a hyperedge is isolated. -/
theorem isolProb_hyperedgeLaw_of_notMem {S : Finset T} {i : T} (hi : i ∉ S) (q : ℝ) :
    isolProb (hyperedgeLaw S q) i = 1 := by
  have hle : Setoid.block (S : Set T) ≤ alone i :=
    Setoid.block_le_iff.2 fun x hx y hy => alone_rel.2 (.inr
      ⟨fun e => hi (e ▸ Finset.mem_coe.1 hx), fun e => hi (e ▸ Finset.mem_coe.1 hy)⟩)
  rw [isolProb_eq_lawProb_Iic]
  exact lawProb_Iic_hyperedgeLaw_of_le S q hle

end Percolation
