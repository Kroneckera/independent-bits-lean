/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Rat.Arith
public import PosetLaws.Syntax.PolyList
public import PosetLaws.Undecidability.Compactness.CodedPosets
public import PosetLaws.Undecidability.Compactness.RationalTest
public import Mathlib.Combinatorics.Colex
public import Percolation.Undecidability.Defs

/-!
# Codes of partitions and exact values at rational vectors

Outline: `GUIDE.md` §10.1. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3.

* `partitionCode_injective`: different partitions of `Fin n` have different codes. The code of
  `π` is `∑ 2 ^ (n i + j)` over the pairs `i ∼ j`; different pairs have different exponents, and
  a sum of distinct powers of two determines its exponents (`Nat.bitIndices`).
* `RatVec.toFun_comap_partitionCode`: a rational vector `q` on `ℕ`, read on the partitions of
  `Fin n` through their codes (`PosetLaws`'s `RatVec.comap`, primitive recursive in `q` by
  `primrec_ratVec_comap`), has the values `q.onPartitions n`.
* The value of a polynomial at a rational vector is exact (`PolyList.cast_eval_toRatFun`) and
  primitive recursive in the polynomial and the vector (`PolyList.primrec₂_eval_toRatFun`).
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-! ### Codes of partitions are injective -/

section PartitionCode

variable {n : ℕ}

/-- Different pairs `(i, j)` of `Fin n` have different exponents `n * i + j`. -/
theorem injective_pairExponent (n : ℕ) :
    Function.Injective fun x : Fin n × Fin n => n * (x.1 : ℕ) + x.2 := fun _ _ h =>
  finProdFinEquiv.injective <| Fin.ext <| (add_comm _ _).trans <| h.trans (add_comm _ _)

open scoped Classical in
/-- The exponents of the code of a partition: `n * i + j` for the pairs `i ∼ j`. -/
noncomputable def partitionExponents (π : Setoid (Fin n)) : Finset ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter fun x => π x.1 x.2).image
    fun x => n * (x.1 : ℕ) + x.2

/-- The exponent of a pair belongs to the exponents of a partition iff the pair is related. -/
theorem mem_partitionExponents {π : Setoid (Fin n)} {i j : Fin n} :
    n * (i : ℕ) + j ∈ partitionExponents π ↔ π i j := by
  unfold partitionExponents
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    have h : ((a, b) : Fin n × Fin n) = (i, j) := injective_pairExponent n he
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hab
  · intro h
    exact ⟨(i, j), h, rfl⟩

/-- The code of a partition is the sum of `2 ^ s` over its exponents. -/
theorem partitionCode_eq_sum (π : Setoid (Fin n)) :
    partitionCode π = ∑ s ∈ partitionExponents π, 2 ^ s := by
  unfold partitionCode partitionExponents
  rw [Finset.sum_image fun x _ y _ h => injective_pairExponent n h, Finset.sum_filter,
    Fintype.sum_prod_type]

/-- **Different partitions have different codes.** -/
theorem partitionCode_injective (n : ℕ) : Function.Injective (partitionCode (n := n)) := by
  intro π π' h
  have hS : partitionExponents π = partitionExponents π' := by
    rw [← Finset.toFinset_bitIndices_sum_two_pow (partitionExponents π),
      ← partitionCode_eq_sum, h, partitionCode_eq_sum, Finset.toFinset_bitIndices_sum_two_pow]
  ext i j
  rw [← mem_partitionExponents, hS, mem_partitionExponents]

/-- Two partitions have the same code iff they are equal. -/
theorem partitionCode_inj {π π' : Setoid (Fin n)} : partitionCode π = partitionCode π' ↔ π = π' :=
  (partitionCode_injective n).eq_iff

end PartitionCode

/-! ### Reading rational vectors on partitions -/

/-- A rational vector on `ℕ` read on the partitions of `Fin n` through their codes
(`PosetLaws.Undecidability.RatVec.comap`) has the values `RatVec.onPartitions`. -/
theorem _root_.PosetLaws.Undecidability.RatVec.toFun_comap_partitionCode (n : ℕ)
    (q : RatVec ℕ) :
    (q.comap (partitionCode (n := n))).toFun = q.onPartitions n :=
  funext fun π => RatVec.toFun_comap _ q π

/-! ### Exact values at rational vectors -/

section Exact

variable {P : Type*} [DecidableEq P]

/-- The rational value of a polynomial at a rational vector is its real value. -/
@[simp]
theorem _root_.PosetLaws.PolyList.cast_eval_toRatFun (Q : PolyList P) (q : RatVec P) :
    ((Q.eval q.toRatFun : ℚ) : ℝ) = Q.eval q.toFun := by
  simp only [← PolyList.eval_ratCast, RatVec.cast_toRatFun]

/-- The rational value of a polynomial at a rational vector is primitive recursive. -/
theorem _root_.PosetLaws.PolyList.primrec₂_eval_toRatFun [Primcodable P] :
    Primrec₂ fun (Q : PolyList P) (q : RatVec P) => Q.eval q.toRatFun := by
  have h : Primrec fun y : (PolyList P × RatVec P) × P => y.1.2.toRatFun y.2 :=
    RatVec.primrec₂_toRatFun.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  change Primrec fun x : PolyList P × RatVec P =>
    (x.1.map fun m => (m.1 : ℚ) * (m.2.map x.2.toRatFun).prod).sum
  have h' : Primrec fun y : (PolyList P × RatVec P) × (ℤ × List P) =>
      (y.2.2.map y.1.2.toRatFun).prod :=
    Primrec.rat_list_prod.comp (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (h.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂)
  primrec

end Exact

end Percolation
