/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.PartitionSum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Partitions of the blocks of a partition

Mathlib-only tool. To divide a finite set `S` into blocks and then each block into smaller blocks is
the same as to choose the partition `σ` of `S` into the small blocks and then a partition of the set
of the blocks of `σ`:

* `Finpartition.weightedSum_sum_finpartition`: if the factor of a block `B` is itself a sum
  `∑ σ, g σ` over the partitions `σ` of `B`, then the weighted sum over the partitions of `S` is the
  sum over the partitions `σ` of `S` of the weighted sums of `g` over the partitions of the set of
  the blocks of `σ`. This is the composition of exponential generating functions.
* `Finpartition.sum_powerset_sum_finpartition`: the same for two blocks, which may be empty.
* `Finpartition.sum_ite_card_parts_eq_one`: there is one partition with one block.
* `Finpartition.weightedSum_mul_prod`: factors that belong to the elements of a block can be taken
  out of a weighted sum.
* `Finpartition.weightedSum_insert_of_forall_affine`: insertion of an element that has `c |B| - d`
  places in every block `B`.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {ι : Type*} [DecidableEq ι]

/-- The blocks of a partition of `T` and of a partition of `S \ T` form a partition of `S`. -/
def disjUnion {S T : Finset ι} (hT : T ⊆ S) (ρ : Finpartition T) (τ : Finpartition (S \ T)) :
    Finpartition S where
  parts := ρ.parts ∪ τ.parts
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint, coe_union]
    refine Set.PairwiseDisjoint.union ρ.disjoint τ.disjoint fun B hB C hC _ => ?_
    exact disjoint_sdiff.mono (ρ.le hB) (τ.le hC)
  sup_parts := by
    rw [sup_union, ρ.sup_parts, τ.sup_parts]
    exact union_sdiff_of_subset hT
  bot_notMem h := (mem_union.1 h).elim ρ.bot_notMem τ.bot_notMem

/-- **A set of blocks of a partition**: a partition of `S` with a set of its blocks is a subset `T`
of `S` with a partition of `T` and a partition of `S \ T`. -/
theorem sum_powerset_sum_finpartition {M : Type*} [AddCommMonoid M] (S : Finset ι)
    (F : Finset (Finset ι) → Finset (Finset ι) → M) :
    ∑ T ∈ S.powerset, ∑ ρ : Finpartition T, ∑ τ : Finpartition (S \ T), F ρ.parts τ.parts =
      ∑ σ : Finpartition S, ∑ P ∈ σ.parts.powerset, F P (σ.parts \ P) := by
  simp only [← Fintype.sum_prod_type' fun (ρ : Finpartition _) (τ : Finpartition _) =>
    F ρ.parts τ.parts]
  rw [sum_sigma', sum_sigma']
  have hd : ∀ {T : Finset ι} (ρ : Finpartition T) (τ : Finpartition (S \ T)),
      Disjoint ρ.parts τ.parts := fun ρ τ => disjoint_left.2 fun B hB hB' => by
    obtain ⟨x, hx⟩ := ρ.nonempty_of_mem_parts hB
    exact (mem_sdiff.1 (τ.subset hB' hx)).2 (ρ.subset hB hx)
  refine sum_bij (fun x hx => ⟨disjUnion (mem_powerset.1 (mem_sigma.1 hx).1) x.2.1 x.2.2,
    x.2.1.parts⟩) (fun x hx => ?_) ?_ ?_ ?_
  · exact mem_sigma.2 ⟨mem_univ _, mem_powerset.2 subset_union_left⟩
  · rintro ⟨T, ρ, τ⟩ hx ⟨T', ρ', τ'⟩ hx' h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    have h2 : ρ.parts = ρ'.parts := eq_of_heq h2
    obtain rfl : T = T' := by rw [← ρ.sup_parts, h2, ρ'.sup_parts]
    have h3 : ρ.parts ∪ τ.parts = ρ'.parts ∪ τ'.parts := congrArg Finpartition.parts h1
    have h4 : τ.parts = τ'.parts := by
      rw [← union_sdiff_cancel_left (hd ρ τ), h3, h2, union_sdiff_cancel_left (hd ρ' τ')]
    rw [Finpartition.ext h2, Finpartition.ext h4]
  · rintro ⟨σ, P⟩ h
    have hP : P ⊆ σ.parts := mem_powerset.1 (mem_sigma.1 h).2
    have hPS : P.sup id ⊆ S := (sup_mono hP).trans σ.sup_parts.le
    have hrest : (σ.parts \ P).sup id = S \ P.sup id := by
      ext x
      simp only [mem_sup, mem_sdiff, id]
      constructor
      · rintro ⟨B, ⟨hB, hBP⟩, hx⟩
        exact ⟨σ.subset hB hx, fun ⟨C, hC, hxC⟩ => hBP (σ.eq_of_mem_parts hB (hP hC) hx hxC ▸ hC)⟩
      · rintro ⟨hxS, hx⟩
        obtain ⟨B, hB, hxB⟩ := σ.exists_mem hxS
        exact ⟨B, ⟨hB, fun hBP => hx ⟨B, hBP, hxB⟩⟩, hxB⟩
    refine ⟨⟨P.sup id, σ.ofSubset hP rfl, σ.ofSubset sdiff_subset hrest⟩,
      mem_sigma.2 ⟨mem_powerset.2 hPS, mem_univ _⟩, ?_⟩
    exact Sigma.ext (Finpartition.ext (union_sdiff_of_subset hP)) HEq.rfl
  · rintro ⟨T, ρ, τ⟩ hx
    change F ρ.parts τ.parts = F ρ.parts ((ρ.parts ∪ τ.parts) \ ρ.parts)
    rw [union_sdiff_cancel_left (hd ρ τ)]

/-- **Partitions of partitions.** If the factor of every block `B` is a sum `∑ σ, g σ` over the
partitions `σ` of `B`, then the weighted sum over the partitions of `S` is the sum over the
partitions `σ` of `S` of the weighted sums of `g` over the partitions of the set of the blocks of
`σ`. -/
theorem weightedSum_sum_finpartition {R : Type*} [CommSemiring R] (g : Finset (Finset ι) → R)
    (S : Finset ι) : ∀ w : ℕ → R, weightedSum w (fun B => ∑ σ : Finpartition B, g σ.parts) S =
      ∑ σ : Finpartition S, weightedSum w g σ.parts := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro w
    obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · rw [weightedSum_empty, sum_univ_empty fun P => weightedSum w g P, weightedSum_empty]
    -- the two sides are sums over a set `T` that contains `i`, and over a set of blocks one of
    -- which contains `i`
    have h := sum_powerset_sum_finpartition S fun P Q =>
      if i ∈ P.sup id then g P * weightedSum (fun k => w (k + 1)) g Q else 0
    rw [weightedSum_eq_sum_block hi, sum_filter]
    refine (sum_congr rfl fun T hT => ?_).trans (h.trans (sum_congr rfl fun σ _ => ?_))
    · simp only [sup_parts]
      split_ifs with hiT
      · rw [ih _ (sdiff_ssubset (mem_powerset.1 hT) ⟨i, hiT⟩), sum_mul_sum]
      · simp
    · obtain ⟨D, hD, hiD⟩ := σ.exists_mem hi
      rw [weightedSum_eq_sum_block hD, sum_filter]
      refine sum_congr rfl fun P hP => ?_
      have : i ∈ P.sup id ↔ D ∈ P := by
        rw [mem_sup]
        exact ⟨fun ⟨B, hB, hiB⟩ => σ.eq_of_mem_parts (mem_powerset.1 hP hB) hD hiB hiD ▸ hB,
          fun h => ⟨D, h, hiD⟩⟩
      simp only [this]

/-- A nonempty set has one partition with one block. -/
theorem sum_ite_card_parts_eq_one {M : Type*} [AddCommMonoid M] {S : Finset ι} (hS : S.Nonempty)
    (F : Finset (Finset ι) → M) :
    ∑ σ : Finpartition S, (if #σ.parts = 1 then F σ.parts else 0) = F {S} := by
  rw [Fintype.sum_eq_single (Finpartition.indiscrete hS.ne_empty) fun σ hσ => ?_]
  · exact ite_eq_left (card_singleton S)
  · refine ite_eq_right fun h => hσ (Finpartition.ext ?_)
    obtain ⟨B, hB⟩ := card_eq_one.1 h
    have : B = S := by simpa [hB] using σ.sup_parts
    rw [hB, this, indiscrete_parts]

/-- Factors that belong to the elements of a block can be taken out of a weighted sum. -/
theorem weightedSum_mul_prod {R : Type*} [CommSemiring R] (w : ℕ → R) (u : Finset ι → R)
    (e : ι → R) (S : Finset ι) :
    weightedSum w (fun T => u T * ∏ i ∈ T, e i) S = weightedSum w u S * ∏ i ∈ S, e i := by
  rw [weightedSum, weightedSum, sum_mul]
  refine sum_congr rfl fun π _ => ?_
  have h : ∏ B ∈ π.parts, ∏ i ∈ B, e i = ∏ i ∈ S, e i :=
    (prod_biUnion π.disjoint).symm.trans (congrArg (fun s => ∏ i ∈ s, e i) π.biUnion_parts)
  rw [prod_mul_distrib, h, mul_assoc]

/-- **Insertion of one element that has `c |B| - d` places in every block `B`**: together there are
`c |S| - k d` places in the `k` blocks. -/
theorem weightedSum_insert_of_forall_affine {R : Type*} [CommRing R] {S : Finset ι} {x : ι}
    (hx : x ∉ S) (w : ℕ → R) {a : Finset ι → R} {c d : R}
    (h : ∀ B ⊆ S, B.Nonempty → a (insert x B) = (c * #B - d) * a B) :
    weightedSum w a (insert x S) =
      weightedSum (fun k => a {x} * w (k + 1) + (c * #S - k * d) * w k) a S := by
  rw [weightedSum_insert hx, weightedSum]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_congr rfl fun B hB => show _ = (c * #B - d) * ∏ B ∈ π.parts, a B by
      rw [h B (π.subset hB) (π.nonempty_of_mem_parts hB), mul_assoc, mul_prod_erase _ _ hB],
    ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum,
    π.sum_card_parts]
  ring

end Finpartition
