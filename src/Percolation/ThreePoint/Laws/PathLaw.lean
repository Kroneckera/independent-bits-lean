/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.TransformClasses
public import Percolation.ThreePoint.Defs

/-!
# Laws of three terminals: joins, thinning, and two edges at one terminal

Outline: `GUIDE.md` §3.5 and §7.7.

* On three terminals the masses of a join and of a thinned law have closed forms
  (`lawJoin_fin_three_alone`, `lawThin_fin_three_bot`, `lawThin_fin_three_alone`).
* `edgePairPartition a b` is the partition of the terminals `0, 1, 2` cut out by the edges `{0, 1}`
  and `{0, 2}` in the states `a` and `b`.
* `pathLaw i j k a b` is the law of two independent edges at one terminal: the edge `{i, j}` is open
  with probability `a` and the edge `{i, k}` with probability `b`. For distinct `i, j, k` its masses
  are `(1 - a) (1 - b)` at `⊥`, `0` at `alone i`, `(1 - a) b` at `alone j`, `a (1 - b)` at
  `alone k`, and `a b` at `⊤` (`pathLaw_bot` and its neighbours).
* `eq_pathLaw_of_alone_eq_zero`: every law of total mass one in which the terminal `i` is never
  alone, and in which the connections of `i` to the two other terminals are uncorrelated, is of this
  form.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Joins and thinning -/

/-- The mass of `alone i` in a join of two laws on three terminals. -/
theorem lawJoin_fin_three_alone (μ ν : Setoid (Fin 3) → ℝ) (i : Fin 3) :
    lawJoin μ ν (alone i) = (μ ⊥ + μ (alone i)) * (ν ⊥ + ν (alone i)) - μ ⊥ * ν ⊥ := by
  have h := isolProb_lawJoin μ ν i
  rw [isolProb_fin_three, isolProb_fin_three, isolProb_fin_three, lawJoin_apply_bot] at h
  linarith

/-- Thinning at `i` on three terminals: the mass of the finest partition. -/
theorem lawThin_fin_three_bot {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (q : ℝ)
    (μ : Setoid (Fin 3) → ℝ) :
    lawThin i q μ ⊥ = μ ⊥ + (1 - q) * (μ (alone j) + μ (alone k)) := by
  have huniv : univ.erase i = {j, k} := by
    have h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → univ.erase i = {j, k} := by decide
    exact h i j k hij hik hjk
  rw [lawThin_apply_bot, huniv, sum_pair hjk, block_pair_fin_three hij hik hjk,
    block_pair_fin_three hik hij hjk.symm, add_comm (μ (alone k))]

/-- Thinning at `i` on three terminals: the mass of `alone j` for `j ≠ i`, in which `i` is joined
to the third terminal. -/
theorem lawThin_fin_three_alone {i j : Fin 3} (hij : i ≠ j) (q : ℝ) (μ : Setoid (Fin 3) → ℝ) :
    lawThin i q μ (alone j) = q * μ (alone j) := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    have key : ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j := by decide
    exact key i j
  exact lawThin_apply_of_rel hki (alone_rel.2 (.inr ⟨hij, hkj⟩)) q μ

/-! ### The partition of two edges -/

/-- The partition of three terminals cut out by the edges `{0, 1}` and `{0, 2}` in the states `a`
and `b`. -/
def edgePairPartition (a b : Bool) : Setoid (Fin 3) :=
  (if a then Setoid.block {0, 1} else ⊥) ⊔ (if b then Setoid.block {0, 2} else ⊥)

/-- Both edges open: all three terminals are joined. -/
@[simp]
theorem edgePairPartition_true_true : edgePairPartition true true = ⊤ := by
  have hunion : ({0, 1} : Set (Fin 3)) ∪ {0, 2} = Set.univ := by
    ext x
    fin_cases x <;> simp
  simp only [edgePairPartition, ite_true]
  rw [Setoid.block_sup_block_of_nonempty_inter ⟨0, by simp, by simp⟩, hunion, Setoid.block_univ]

/-- Only the edge `{0, 1}` open: the terminal `2` is alone. -/
@[simp]
theorem edgePairPartition_true_false : edgePairPartition true false = alone 2 := by
  have hset : ({0, 1} : Set (Fin 3)) = {2}ᶜ := by
    ext x
    fin_cases x <;> simp
  simp only [edgePairPartition, Bool.false_eq_true, ite_true, ite_false, sup_bot_eq]
  rw [alone, hset]

/-- Only the edge `{0, 2}` open: the terminal `1` is alone. -/
@[simp]
theorem edgePairPartition_false_true : edgePairPartition false true = alone 1 := by
  have hset : ({0, 2} : Set (Fin 3)) = {1}ᶜ := by
    ext x
    fin_cases x <;> simp
  simp only [edgePairPartition, Bool.false_eq_true, ite_true, ite_false, bot_sup_eq]
  rw [alone, hset]

/-- Both edges closed: the terminals are pairwise disjoint. -/
@[simp]
theorem edgePairPartition_false_false : edgePairPartition false false = ⊥ := by
  simp [edgePairPartition]

/-- The image of the partition of the two edges: the blocks of the images of the open edges. -/
theorem map_edgePairPartition {V : Type*} (ι : Fin 3 → V) (a b : Bool) :
    (edgePairPartition a b).map ι = (if a then Setoid.block {ι 0, ι 1} else ⊥) ⊔
      (if b then Setoid.block {ι 0, ι 2} else ⊥) := by
  unfold edgePairPartition
  rw [Setoid.map_sup]
  cases a <;> cases b <;> simp [Setoid.map_bot, Setoid.map_block]

/-! ### The law of two edges at one terminal -/

/-- The law of two independent edges at the terminal `i`: the edge `{i, j}` of probability `a` and
the edge `{i, k}` of probability `b`. -/
noncomputable def pathLaw (i j k : Fin 3) (a b : ℝ) : Setoid (Fin 3) → ℝ :=
  lawJoin (hyperedgeLaw {i, j} a) (hyperedgeLaw {i, k} b)

/-- Unfolding of `pathLaw`. -/
theorem pathLaw_def (i j k : Fin 3) (a b : ℝ) :
    pathLaw i j k a b = lawJoin (hyperedgeLaw {i, j} a) (hyperedgeLaw {i, k} b) :=
  rfl

/-- The law of two edges at one terminal has total mass one. -/
theorem sum_pathLaw (i j k : Fin 3) (a b : ℝ) : ∑ π, pathLaw i j k a b π = 1 := by
  rw [pathLaw, sum_lawJoin, sum_hyperedgeLaw, sum_hyperedgeLaw, one_mul]

/-- The law of two edges at one terminal is the law of a bond network without hidden vertices and
with two edges. -/
theorem pathLaw_mem_boundedBondLaws (i j k : Fin 3) {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : pathLaw i j k a b ∈ boundedBondLaws (Fin 3) 0 2 :=
  lawJoin_mem_boundedBondLaws (hyperedgeLaw_mem_boundedBondLaws _ ha card_le_two)
    (hyperedgeLaw_mem_boundedBondLaws _ hb card_le_two)

/-- The law of two edges at one terminal is the law of a bond network. -/
theorem pathLaw_mem_bondLaws (i j k : Fin 3) {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : pathLaw i j k a b ∈ bondLaws (Fin 3) :=
  boundedBondLaws_subset_bondLaws _ _ (pathLaw_mem_boundedBondLaws i j k ha hb)

section Masses

variable {i j k : Fin 3}

/-- Both edges are closed with probability `(1 - a) (1 - b)`. -/
theorem pathLaw_bot (hij : i ≠ j) (hik : i ≠ k) (a b : ℝ) :
    pathLaw i j k a b ⊥ = (1 - a) * (1 - b) := by
  rw [pathLaw, lawJoin_apply_bot, hyperedgeLaw_bot (by rw [card_pair hij]; norm_num),
    hyperedgeLaw_bot (by rw [card_pair hik]; norm_num)]

/-- Two edges at the terminal `i` never leave only `i` alone. -/
theorem pathLaw_alone_self (hij : i ≠ j) (hik : i ≠ k) (a b : ℝ) :
    pathLaw i j k a b (alone i) = 0 := by
  have h := isolProb_lawJoin (hyperedgeLaw {i, j} a) (hyperedgeLaw {i, k} b) i
  rw [← pathLaw, isolProb_fin_three, pathLaw_bot hij hik,
    isolProb_hyperedgeLaw_of_mem (by rw [card_pair hij]; norm_num) (mem_insert_self i _),
    isolProb_hyperedgeLaw_of_mem (by rw [card_pair hik]; norm_num) (mem_insert_self i _)] at h
  linarith

/-- Only the second edge is open with probability `(1 - a) b`. -/
theorem pathLaw_alone_left (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ) :
    pathLaw i j k a b (alone j) = (1 - a) * b := by
  have h := isolProb_lawJoin (hyperedgeLaw {i, j} a) (hyperedgeLaw {i, k} b) j
  rw [← pathLaw, isolProb_fin_three, pathLaw_bot hij hik,
    isolProb_hyperedgeLaw_of_mem (by rw [card_pair hij]; norm_num) (by simp),
    isolProb_hyperedgeLaw_of_notMem (by simp [hij.symm, hjk])] at h
  linarith

/-- Only the first edge is open with probability `a (1 - b)`. -/
theorem pathLaw_alone_right (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ) :
    pathLaw i j k a b (alone k) = a * (1 - b) := by
  rw [pathLaw, lawJoin_comm, ← pathLaw, pathLaw_alone_left hik hij hjk.symm, mul_comm]

/-- Both edges are open with probability `a b`. -/
theorem pathLaw_top (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ) :
    pathLaw i j k a b ⊤ = a * b := by
  have h := sum_pathLaw i j k a b
  rw [sum_setoid_fin_three_of_ne _ hij hik hjk, pathLaw_bot hij hik, pathLaw_alone_self hij hik,
    pathLaw_alone_left hij hik hjk, pathLaw_alone_right hij hik hjk] at h
  linarith

/-- The terminals of the first edge are joined with probability `a`. -/
theorem connProb_pathLaw_left (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ) :
    connProb (pathLaw i j k a b) i j = a := by
  rw [connProb_fin_three _ hij hik hjk, pathLaw_top hij hik hjk, pathLaw_alone_right hij hik hjk]
  ring

/-- The terminals of the second edge are joined with probability `b`. -/
theorem connProb_pathLaw_right (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : ℝ) :
    connProb (pathLaw i j k a b) i k = b := by
  rw [connProb_fin_three _ hik hij hjk.symm, pathLaw_top hij hik hjk,
    pathLaw_alone_left hij hik hjk]
  ring

/-- **Two edges at a terminal.** A law of total mass one in which the terminal `i` is never alone
and whose root covariance at `i` vanishes is the law of the edges `{i, j}` and `{i, k}`. -/
theorem eq_pathLaw_of_alone_eq_zero {μ : Setoid (Fin 3) → ℝ} (hsum : ∑ π, μ π = 1) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : μ (alone i) = 0) (hv : rootCov μ i j k = 0) :
    μ = pathLaw i j k (connProb μ i j) (connProb μ i k) := by
  rw [sum_setoid_fin_three_of_ne _ hij hik hjk, hi] at hsum
  have hβ := connProb_fin_three μ hij hik hjk
  have hγ := connProb_fin_three μ hik hij hjk.symm
  rw [rootCov_def, hβ, hγ] at hv
  refine eq_of_masses ?_ ?_ fun l => ?_
  · rw [pathLaw_bot hij hik, hβ, hγ]
    linear_combination hv + hsum
  · rw [pathLaw_top hij hik hjk, hβ, hγ]
    linear_combination hv
  · rcases Fin.eq_or_eq_or_eq_of_ne hij hik hjk l with rfl | rfl | rfl
    · rw [pathLaw_alone_self hij hik, hi]
    · rw [pathLaw_alone_left hij hik hjk, hβ, hγ]
      linear_combination -hv
    · rw [pathLaw_alone_right hij hik hjk, hβ, hγ]
      linear_combination -hv

end Masses

end Percolation
