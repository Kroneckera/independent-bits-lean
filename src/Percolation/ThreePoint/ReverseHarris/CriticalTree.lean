/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.TransformClasses

/-!
# One level of the critical tree

Outline: `GUIDE.md` §7.3. Source: the critical recursive graphs of the reverse Harris lower bound.

Fix a root terminal `x`. One level of the critical tree takes two independent copies of a network,
moves the root of each to the end of a new edge of probability `q`, and glues the copies along all
terminals. On laws this is `treeStep x q μ = lawJoin (lawThin x q μ) (lawThin x q μ)`; no graph is
needed.

* Since the distribution function `π ↦ lawProb μ (Set.Iic π)` is multiplicative under joins, the
  step acts on the mass `o = μ ⊥` of the finest partition, on the masses `λⱼ = μ (block {x, j})` of
  the partitions that join `x` to one other terminal `j` only, and on the probability `I` that `x`
  is isolated by closed formulas (`treeStep_apply_bot`, `treeStep_apply_block`,
  `isolProb_treeStep`).
* **Far terminals separated.** When no two terminals other than `x` are joined, the partition is
  `⊥` or `block {x, j}` (`detach_eq_bot_iff`). Hence the event `U` that the far terminals are
  pairwise separated has the probability `o + ∑ λⱼ`, and `U` together with `x` joined to a far
  terminal has the probability `∑ λⱼ` (`lawProb_farSeparated`, `lawProb_farSeparated_joined`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*}

/-! ### The step -/

section Step

variable [Finite T]

/-- **One level of the critical tree** with the root `x`: two independent copies of the law, in each
of which the root has been moved to the end of a new edge of probability `q`, glued along the
terminals. -/
noncomputable def treeStep (x : T) (q : ℝ) (μ : Setoid T → ℝ) : Setoid T → ℝ :=
  lawJoin (lawThin x q μ) (lawThin x q μ)

/-- Unfolding of `treeStep`. -/
theorem treeStep_def (x : T) (q : ℝ) (μ : Setoid T → ℝ) :
    treeStep x q μ = lawJoin (lawThin x q μ) (lawThin x q μ) :=
  rfl

/-- One level of the critical tree keeps the laws of bond networks. -/
theorem treeStep_mem_bondLaws (x : T) {q : ℝ} (hq : q ∈ Set.Icc 0 1) {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondLaws T) : treeStep x q μ ∈ bondLaws T :=
  lawJoin_mem_bondLaws (lawThin_mem_bondLaws x hq hμ) (lawThin_mem_bondLaws x hq hμ)

/-- The total mass is squared. -/
theorem sum_treeStep (x : T) (q : ℝ) (μ : Setoid T → ℝ) :
    ∑ π, treeStep x q μ π = (∑ π, μ π) ^ 2 := by
  rw [treeStep, sum_lawJoin, sum_lawThin, sq]

/-- **Isolation of the root**: the root is isolated when it is isolated in both copies. -/
theorem isolProb_treeStep (x : T) (q : ℝ) (μ : Setoid T → ℝ) :
    isolProb (treeStep x q μ) x = (q * isolProb μ x + (1 - q) * ∑ π, μ π) ^ 2 := by
  rw [treeStep, isolProb_lawJoin, isolProb_lawThin_self, sq]

end Step

/-! ### Partitions that join the root to one other terminal -/

section Pair

variable [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
/-- The distribution function at `block {x, j}`. -/
theorem lawProb_Iic_block_pair [Finite T] {x j : T} (hxj : x ≠ j) (μ : Setoid T → ℝ) :
    lawProb μ (Set.Iic (Setoid.block {x, j})) = μ ⊥ + μ (Setoid.block {x, j}) := by
  have hne : (⊥ : Setoid T) ≠ Setoid.block {x, j} := fun h => by
    have hr : Setoid.block ({x, j} : Set T) x j := .inr ⟨.inl rfl, .inr rfl⟩
    rw [← h] at hr
    exact hxj hr
  have hset : Set.Iic (Setoid.block {x, j}) =
      ↑({⊥, Setoid.block {x, j}} : Finset (Setoid T)) := by
    ext σ
    simp [Setoid.le_block_pair_iff]
  rw [hset, lawProb_coe_finset, sum_pair hne]

/-- **The finest partition after one level.** -/
theorem treeStep_apply_bot (x : T) (q : ℝ) (μ : Setoid T → ℝ) :
    treeStep x q μ ⊥ = (μ ⊥ + (1 - q) * ∑ j ∈ univ.erase x, μ (Setoid.block {x, j})) ^ 2 := by
  rw [treeStep, lawJoin_apply_bot, lawThin_apply_bot, sq]

/-- **The root joined to `j` only, after one level.** -/
theorem treeStep_apply_block {x j : T} (hxj : x ≠ j) (q : ℝ) (μ : Setoid T → ℝ) :
    treeStep x q μ (Setoid.block {x, j}) =
      (μ ⊥ + (1 - q) * ∑ l ∈ univ.erase x, μ (Setoid.block {x, l}) +
          q * μ (Setoid.block {x, j})) ^ 2 -
        (μ ⊥ + (1 - q) * ∑ l ∈ univ.erase x, μ (Setoid.block {x, l})) ^ 2 := by
  have h := lawProb_Iic_lawJoin (lawThin x q μ) (lawThin x q μ) (Setoid.block {x, j})
  have hrel : Setoid.block ({x, j} : Set T) x j := .inr ⟨.inl rfl, .inr rfl⟩
  rw [lawProb_Iic_block_pair hxj, lawProb_Iic_block_pair hxj, lawJoin_apply_bot, ← treeStep_def,
    lawThin_apply_bot, lawThin_apply_of_rel hxj.symm hrel] at h
  linear_combination h

/-! ### Far terminals separated -/

omit [Fintype T] [DecidableEq T] in
/-- The far terminals are pairwise separated exactly when cutting off the root leaves the finest
partition. -/
theorem farSeparated_iff_detach_eq_bot (x : T) (π : Setoid T) :
    (∀ j k, j ≠ x → k ≠ x → π j k → j = k) ↔ detach x π = ⊥ := by
  refine ⟨fun h => le_antisymm (fun a b hab => ?_) bot_le, fun h j k hj hk hjk => ?_⟩
  · obtain ⟨hab, rfl | ⟨ha, hb⟩⟩ := detach_rel.1 hab
    · rfl
    · exact h a b ha hb hab
  · have h' : detach x π j k := detach_rel.2 ⟨hjk, .inr ⟨hj, hk⟩⟩
    rw [h] at h'
    exact h'

/-- **Far terminals separated**: the probability that the terminals other than `x` are pairwise
separated is `o + ∑ λⱼ`. -/
theorem lawProb_farSeparated (x : T) (μ : Setoid T → ℝ) :
    lawProb μ {π | ∀ j k, j ≠ x → k ≠ x → π j k → j = k} =
      μ ⊥ + ∑ j ∈ univ.erase x, μ (Setoid.block {x, j}) := by
  have h := lawProb_lawThin x 0 μ {⊥}
  rw [lawProb_singleton, lawThin_apply_bot] at h
  rw [show {π : Setoid T | ∀ j k, j ≠ x → k ≠ x → π j k → j = k} = detach x ⁻¹' {⊥} from
    Set.ext fun π => farSeparated_iff_detach_eq_bot x π]
  linarith

/-- **The root joined, the far terminals separated**: this event has the probability `∑ λⱼ`. -/
theorem lawProb_farSeparated_joined (x : T) (μ : Setoid T → ℝ) :
    lawProb μ {π | (∃ j ≠ x, π x j) ∧ ∀ j k, j ≠ x → k ≠ x → π j k → j = k} =
      ∑ j ∈ univ.erase x, μ (Setoid.block {x, j}) := by
  set A := {π : Setoid T | ∀ j k, j ≠ x → k ≠ x → π j k → j = k}
  have hA : A = {π | (∃ j ≠ x, π x j) ∧ ∀ j k, j ≠ x → k ≠ x → π j k → j = k} ∪ {⊥} := by
    ext π
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, A]
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hj : ∃ j ≠ x, π x j
      · exact .inl ⟨hj, h⟩
      · rcases detach_eq_bot_iff.1 ((farSeparated_iff_detach_eq_bot x π).1 h) with
          h' | ⟨j, hjx, rfl⟩
        · exact .inr h'
        · exact absurd ⟨j, hjx, .inr ⟨.inl rfl, .inr rfl⟩⟩ hj
    · rintro (⟨-, h⟩ | rfl)
      · exact h
      · exact fun j k _ _ h => h
  have hdisj : Disjoint {π : Setoid T | (∃ j ≠ x, π x j) ∧
      ∀ j k, j ≠ x → k ≠ x → π j k → j = k} {⊥} := by
    refine Set.disjoint_singleton_right.2 fun hπ => ?_
    obtain ⟨⟨j, hjx, h⟩, _⟩ := hπ
    exact hjx (h : x = j).symm
  have h : lawProb μ A = _ := lawProb_farSeparated x μ
  rw [hA, lawProb_union μ hdisj, lawProb_singleton] at h
  linarith

end Pair

end Percolation
