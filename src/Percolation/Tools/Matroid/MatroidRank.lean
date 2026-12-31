/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Percolation.Tools.Matroid.RankTail

/-!
# Random elements of matroids and random vectors

Mathlib-only tool. Outline: `GUIDE.md` §1.6.

The rank of a Mathlib `Matroid` and the dimension of the span of a finite set of vectors are rank
functions in the sense of `RankFunction`. So the rank of independent random elements of a matroid,
and the rank of a random matrix with independent columns over any field, have log-concave tails.

* `RankFunction.ofMatroid`, `RankFunction.ofSpan`: the two rank functions.
* `eRk_tail_mul_tail_le_sq`: log-concavity for matroids.
* `finrank_span_tail_mul_tail_le_sq`: log-concavity for the span of random vectors.
-/

@[expose] public section

open Finset MeasureTheory Module Submodule

namespace Percolation

/-! ### Two rank functions -/

/-- The rank of a finite set in a matroid is finite. -/
theorem natCast_toNat_eRk_coe {α : Type*} (M : Matroid α) (A : Finset α) :
    ((M.eRk A).toNat : ℕ∞) = M.eRk A :=
  ENat.natCast_toNat (Matroid.eRk_ne_top_iff.2 (M.isRkFinite_of_finite A.finite_toSet))

/-- The rank function of a matroid, on finite sets. -/
noncomputable def RankFunction.ofMatroid {α : Type*} [DecidableEq α] (M : Matroid α) :
    RankFunction α where
  rk A := (M.eRk A).toNat
  rk_empty := by simp
  mono A B h := by
    rw [← Nat.cast_le (α := ℕ∞), natCast_toNat_eRk_coe, natCast_toNat_eRk_coe]
    exact M.eRk_mono (coe_subset.2 h)
  rk_insert_le e A := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, natCast_toNat_eRk_coe, natCast_toNat_eRk_coe,
      coe_insert, Nat.cast_one]
    exact M.eRk_insert_le_add_one e A
  submodular A B := by
    rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_add]
    simp only [natCast_toNat_eRk_coe]
    rw [coe_union, coe_inter, add_comm]
    exact M.eRk_inter_add_eRk_union_le A B

/-- `RankFunction.ofMatroid M` is the rank `Matroid.eRk` on finite sets. -/
@[simp]
theorem RankFunction.natCast_ofMatroid_rk {α : Type*} [DecidableEq α] (M : Matroid α)
    (A : Finset α) : ((RankFunction.ofMatroid M).rk A : ℕ∞) = M.eRk A :=
  natCast_toNat_eRk_coe M A

/-- The dimension of the span of a finite set of vectors, as a rank function. -/
noncomputable def RankFunction.ofSpan (K : Type*) [Field K] (W : Type*) [AddCommGroup W]
    [Module K W] [DecidableEq W] : RankFunction W where
  rk A := finrank K (span K (A : Set W))
  rk_empty := by simp
  mono A B h := finrank_mono (span_mono (coe_subset.2 h))
  rk_insert_le e A := by
    have h1 : finrank K (span K {e}) ≤ 1 := by
      rw [← coe_singleton]
      exact finrank_span_finset_le_card {e}
    have h2 := finrank_add_le_finrank_add_finrank (span K {e}) (span K (A : Set W))
    rw [coe_insert, span_insert]
    omega
  submodular A B := by
    have h1 := finrank_sup_add_finrank_inf_eq (span K (A : Set W)) (span K (B : Set W))
    have h2 : finrank K (span K ((A ∩ B : Finset W) : Set W)) ≤
        finrank K ↥(span K (A : Set W) ⊓ span K (B : Set W)) :=
      finrank_mono (le_inf (span_mono (coe_subset.2 inter_subset_left))
        (span_mono (coe_subset.2 inter_subset_right)))
    rw [coe_union, span_union]
    omega

/-- `RankFunction.ofSpan K W` is the dimension of the span. -/
theorem RankFunction.ofSpan_rk (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    [DecidableEq W] (A : Finset W) :
    (RankFunction.ofSpan K W).rk A = finrank K (span K (A : Set W)) :=
  rfl

/-! ### Log-concave tails -/

section Tail

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, MeasurableSpace (Ω i)]
  [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Log-concavity of the rank of independent random elements** of a matroid `M`: the tail
`k ↦ P(k ≤ rk {X i | i})` is log-concave when the `X i` are independent and take finitely many
values. -/
theorem eRk_tail_mul_tail_le_sq {α : Type*} (M : Matroid α) (X : ∀ i, Ω i → α) (k : ℕ) :
    (Measure.pi μ).real {ω | (k : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i))} *
        (Measure.pi μ).real {ω | ((k + 2 : ℕ) : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i))} ≤
      (Measure.pi μ).real {ω | ((k + 1 : ℕ) : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i))} ^ 2 := by
  classical
  have key : ∀ (j : ℕ) (ω : ∀ i, Ω i), (j : ℕ∞) ≤ M.eRk (Set.range fun i => X i (ω i)) ↔
      j ≤ (RankFunction.ofMatroid M).rk (univ.image fun i => X i (ω i)) := fun j ω => by
    rw [← Nat.cast_le (α := ℕ∞), RankFunction.natCast_ofMatroid_rk, coe_image, coe_univ,
      Set.image_univ]
  simp only [key]
  exact (RankFunction.ofMatroid M).tail_mul_tail_le_sq μ X k

/-- **Log-concavity of the rank of a random matrix with independent columns** that take finitely
many values, over any field: the dimension of the span of the vectors `X i` has a log-concave
tail. -/
theorem finrank_span_tail_mul_tail_le_sq (K : Type*) [Field K] {W : Type*} [AddCommGroup W]
    [Module K W] (X : ∀ i, Ω i → W) (k : ℕ) :
    (Measure.pi μ).real {ω | k ≤ finrank K (span K (Set.range fun i => X i (ω i)))} *
        (Measure.pi μ).real {ω | k + 2 ≤ finrank K (span K (Set.range fun i => X i (ω i)))} ≤
      (Measure.pi μ).real {ω | k + 1 ≤ finrank K (span K (Set.range fun i => X i (ω i)))} ^ 2 := by
  classical
  have key : ∀ ω : ∀ i, Ω i, finrank K (span K (Set.range fun i => X i (ω i))) =
      (RankFunction.ofSpan K W).rk (univ.image fun i => X i (ω i)) := fun ω => by
    rw [RankFunction.ofSpan_rk, coe_image, coe_univ, Set.image_univ]
  simp only [key]
  exact (RankFunction.ofSpan K W).tail_mul_tail_le_sq μ X k

end Tail

end Percolation
