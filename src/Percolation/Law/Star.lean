/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Probability

/-!
# The law of a star

Outline: `GUIDE.md` §3.5; used in §7.7 (three terminals) and §10.4 (hub networks).

A star is one hidden vertex joined to each terminal `i` by an edge of probability `q i`. Its open
arms form a random set `S`, each terminal independently, and its terminal partition is
`Setoid.block S`.

* `starLaw q`: the law of the star; `starLaw_apply` unfolds it as a sum over the sets of open arms.
* `starLaw_block`: a block `S` with at least two points has the mass
  `∏_{i ∈ S} q i ∏_{i ∉ S} (1 - q i)`; partitions other than `⊥` and the blocks have mass `0`
  (`starLaw_eq_zero`).
* `lawProb_starLaw`: the probability of a set of partitions is the mass of the sets of open arms
  whose block lies in it. The arms contain a given set `J` with probability `∏_J q`
  (`sum_ite_subset_prod_mul_prod_compl`), so the total mass is one (`sum_starLaw`), two terminals
  are joined with probability `q i q j` (`connProb_starLaw`), and all terminals are joined with
  probability `∏ q` (`starLaw_top`).

On three terminals the star is the path `1 – 0 – 2` with the terminal `0` moved to the end of a
new edge (`ThreePoint.SiteLaws`, `starLaw_eq_lawThin`).
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The arms of a star contain the set `J` with probability `∏_J q`: the sum over the supersets
`S` of `J` of `∏_{i ∈ S} q i ∏_{i ∉ S} (1 - q i)`. -/
theorem sum_ite_subset_prod_mul_prod_compl (q : T → ℝ) (J : Finset T) :
    ∑ S : Finset T, (if J ⊆ S then (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) else 0) =
      ∏ i ∈ J, q i := by
  have h := Finset.prod_add q (fun k => if k ∈ J then 0 else 1 - q k) univ
  have e1 : ∀ i, (q i + if i ∈ J then 0 else 1 - q i) = if i ∈ J then q i else 1 := fun i => by
    split_ifs <;> ring
  have e2 : ∀ i, (if i ∈ J then (0 : ℝ) else 1 - q i) = if i ∉ J then 1 - q i else 0 :=
    fun i => (ite_not _ _ _).symm
  rw [powerset_univ, prod_congr rfl fun i _ => e1 i, prod_ite_mem, univ_inter] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  have hJ : (∀ i ∈ Sᶜ, i ∉ J) ↔ J ⊆ S :=
    ⟨fun h i hi => not_not.1 fun hS => h i (mem_compl.2 hS) hi, fun h i hS hi =>
      mem_compl.1 hS (h hi)⟩
  rw [← compl_eq_univ_sdiff, prod_congr rfl fun i _ => e2 i, prod_ite_zero]
  simp only [hJ, mul_ite, mul_zero]

open scoped Classical in
/-- The law of one star with the arm probabilities `q`: the open arms form a set `S`, and the
terminal partition is `Setoid.block S`. -/
noncomputable def starLaw (q : T → ℝ) (π : Setoid T) : ℝ :=
  ∑ S : Finset T, if Setoid.block (S : Set T) = π then
    (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) else 0

variable (q : T → ℝ)

open scoped Classical in
/-- Unfolding of `starLaw`. -/
theorem starLaw_apply (π : Setoid T) :
    starLaw q π = ∑ S : Finset T, if Setoid.block (S : Set T) = π then
      (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) else 0 :=
  rfl

/-- **The mass of a block** under the law of one star: all arms of `S` are open and the others
closed. -/
theorem starLaw_block {S : Finset T} (hS : 2 ≤ S.card) :
    starLaw q (Setoid.block (S : Set T)) = (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) := by
  rw [starLaw_apply, Finset.sum_eq_single_of_mem S (Finset.mem_univ S)]
  · simp
  · intro S' _ hne
    have hne' : Setoid.block (S' : Set T) ≠ Setoid.block (S : Set T) := fun h =>
      hne (Finset.coe_injective ((Setoid.block_eq_block_iff
        (Finset.one_lt_card_iff_nontrivial.1 hS)).1 h))
    simp [hne']

/-- The law of one star vanishes outside `⊥` and the blocks. -/
theorem starLaw_eq_zero {π : Setoid T} (h : ∀ S : Finset T, π ≠ Setoid.block S) :
    starLaw q π = 0 :=
  Finset.sum_eq_zero fun S _ => ite_eq_right_iff.2 fun hS => (h S hS.symm).elim

open scoped Classical in
/-- The probability of a set of partitions under the law of a star: the mass of the sets of open
arms whose block lies in it. -/
theorem lawProb_starLaw (A : Set (Setoid T)) :
    lawProb (starLaw q) A = ∑ S : Finset T, if Setoid.block (S : Set T) ∈ A then
      (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) else 0 := by
  rw [lawProb_def]
  simp only [starLaw, Set.indicator_apply]
  have e : ∀ π : Setoid T, (if π ∈ A then ∑ S : Finset T, (if Setoid.block (S : Set T) = π then
      (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) else 0) else 0) =
      ∑ S : Finset T, if Setoid.block (S : Set T) = π then (if Setoid.block (S : Set T) ∈ A then
        (∏ i ∈ S, q i) * ∏ i ∈ Sᶜ, (1 - q i) else 0) else 0 := fun π => by
    split_ifs with hπ
    · exact sum_congr rfl fun S _ => by split_ifs with h1 h2 <;> simp_all
    · exact (sum_eq_zero fun S _ => by split_ifs with h1 h2 <;> simp_all).symm
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [sum_ite_eq]; simp

/-- The law of a star has total mass one. -/
theorem sum_starLaw : ∑ π, starLaw q π = 1 := by
  have h := lawProb_starLaw q Set.univ
  rw [lawProb_def, Set.indicator_univ] at h
  rw [h]
  simpa using sum_ite_subset_prod_mul_prod_compl q ∅

/-- In a star two terminals are joined when their two arms are open. -/
theorem connProb_starLaw {i j : T} (hij : i ≠ j) : connProb (starLaw q) i j = q i * q j := by
  rw [connProb_def, lawProb_starLaw, ← prod_pair hij, ← sum_ite_subset_prod_mul_prod_compl]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  simp only [Set.mem_ofPred_eq, Setoid.block_rel, hij, false_or, mem_coe, insert_subset_iff,
    singleton_subset_iff]

/-- In a star on at least two terminals all terminals are joined when all arms are open. -/
theorem starLaw_top (hT : 1 < Fintype.card T) : starLaw q ⊤ = ∏ i, q i := by
  classical
  have h := lawProb_starLaw q {⊤}
  rw [lawProb_def, sum_eq_single ⊤ (fun b _ hb => by simp [hb]) (by simp),
    Set.indicator_of_mem rfl] at h
  rw [h, ← sum_ite_subset_prod_mul_prod_compl]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  simp only [Set.mem_singleton_iff, univ_subset_iff, eq_iff_iff]
  refine ⟨fun h => eq_univ_of_forall fun x => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hT x
    have hyx : Setoid.block (S : Set T) y x := by rw [h]; trivial
    exact mem_coe.1 ((Setoid.block_rel.1 hyx).resolve_left hy).2
  · ext x y
    simp [h, Setoid.block_rel]

end Percolation
