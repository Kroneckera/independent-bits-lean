/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.PartitionSum
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs

/-!
# Sums over the ordered partitions of a finite set

Mathlib-only tool. `Finpartition.orderedSum a k S` is the sum of `a B₁ ⋯ a B_k` over all partitions
of `S` into `k` nonempty blocks `B₁, …, B_k` in all orders. As functions of `S` these sums are the
powers of `a` for the product `(f * g) S = ∑ T ⊆ S, f T * g (S \ T)`:

* `orderedSum_one`, `orderedSum_succ`, `orderedSum_add`: the powers of `a`;
* `weightedSum_eq_sum_orderedSum`: a weighted sum over the partitions is a combination of them;
* `Finset.sum_powerset_powerset`, `Finset.sum_powerset_sdiff_comm`: two ways to rearrange a sum over
  the ordered partitions of `S` into three sets, which may be empty.
-/

@[expose] public section

open Finset Nat

namespace Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]

/-- Associativity: a pair `U ⊆ T ⊆ S` is the same as a pair of disjoint subsets `U`, `V = T \ U`
of `S`. -/
theorem sum_powerset_powerset (S : Finset ι) (F : Finset ι → Finset ι → Finset ι → M) :
    ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, F U (T \ U) (S \ T) =
      ∑ U ∈ S.powerset, ∑ V ∈ (S \ U).powerset, F U V ((S \ U) \ V) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨U, V⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨U, V⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_cancel_left (disjoint_sdiff.mono_right h.2)]
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp only [sdiff_sdiff_left, union_sdiff_of_subset h.2]

/-- The two members of a pair of disjoint subsets can be chosen in any order. -/
theorem sum_powerset_sdiff_comm (S : Finset ι) (F : Finset ι → Finset ι → M) :
    ∑ U ∈ S.powerset, ∑ V ∈ (S \ U).powerset, F U V =
      ∑ V ∈ S.powerset, ∑ U ∈ (S \ V).powerset, F U V := by
  refine sum_comm' fun U V => ?_
  simp only [mem_powerset, subset_sdiff]
  exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩

end Finset

namespace Finpartition

variable {ι R : Type*} [DecidableEq ι]

section Semiring

variable [CommSemiring R] {a : Finset ι → R} {S : Finset ι}

/-- The sum of `a B₁ ⋯ a B_k` over the partitions of `S` into `k` nonempty blocks, in all orders. -/
def orderedSum (a : Finset ι → R) (k : ℕ) (S : Finset ι) : R :=
  weightedSum (fun j => if j = k then (k ! : R) else 0) a S

/-- There is no partition into more than `|S|` blocks. -/
theorem orderedSum_of_card_lt (a : Finset ι → R) {k : ℕ} (h : #S < k) : orderedSum a k S = 0 :=
  sum_eq_zero fun π _ => mul_eq_zero_of_left (ite_eq_right (π.card_parts_le_card.trans_lt h).ne) _

theorem orderedSum_zero (a : Finset ι → R) (S : Finset ι) :
    orderedSum a 0 S = if S = ∅ then 1 else 0 := by
  split_ifs with h
  · simp [orderedSum, h]
  · exact sum_eq_zero fun π _ =>
      mul_eq_zero_of_left (ite_eq_right (card_ne_zero.2 (π.parts_nonempty h))) _

/-- The first block of an ordered partition. -/
theorem orderedSum_succ (h0 : a ∅ = 0) (k : ℕ) (S : Finset ι) :
    orderedSum a (k + 1) S = ∑ T ∈ S.powerset, a T * orderedSum a k (S \ T) := by
  rw [← sum_filter_of_ne (p := Finset.Nonempty) fun T _ h => ?_]
  · simp only [orderedSum]
    rw [sum_powerset_mul_weightedSum]
    refine weightedSum_congr_weight _ fun j _ _ => ?_
    obtain _ | j := j
    · simp
    · simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
      split_ifs with hj
      · rw [hj, factorial_succ, cast_mul]
      · rw [mul_zero]
  · by_contra hT
    rw [not_nonempty_iff_eq_empty.1 hT, h0, zero_mul] at h
    exact h rfl

/-- One block. -/
theorem orderedSum_one (h0 : a ∅ = 0) (S : Finset ι) : orderedSum a 1 S = a S := by
  rw [orderedSum_succ h0, sum_eq_single_of_mem S (mem_powerset_self S)]
  · simp [orderedSum_zero]
  · intro T hT hTS
    rw [orderedSum_zero, ite_eq_right, mul_zero]
    exact fun h => hTS ((mem_powerset.1 hT).antisymm (sdiff_eq_empty_iff_subset.1 h))

/-- An ordered partition into `j + k` blocks consists of one into `j` blocks and one into `k`
blocks. -/
theorem orderedSum_add (h0 : a ∅ = 0) (j k : ℕ) (S : Finset ι) :
    orderedSum a (j + k) S = ∑ T ∈ S.powerset, orderedSum a j T * orderedSum a k (S \ T) := by
  induction j generalizing S with
  | zero =>
    rw [sum_eq_single_of_mem ∅ (empty_mem_powerset S) fun T _ hT => by
      rw [orderedSum_zero, ite_eq_right hT, zero_mul]]
    simp [orderedSum_zero]
  | succ j ih =>
    rw [Nat.add_right_comm, orderedSum_succ h0]
    simp only [orderedSum_succ h0 j, ih, sum_mul, mul_sum]
    rw [sum_powerset_powerset S fun U V W => a U * orderedSum a j V * orderedSum a k W]
    simp only [mul_assoc]

/-- Insertion of an element `x` that has `|B| - q` places in every block `B`, and that is a block of
its own with the factor one. -/
theorem orderedSum_insert {R : Type*} [CommRing R] {a : Finset ι → R} {x : ι} (hx : x ∉ S) {q : R}
    (h1 : a {x} = 1) (h : ∀ B ⊆ S, B.Nonempty → a (insert x B) = (#B - q) * a B) (k : ℕ) :
    orderedSum a (k + 1) (insert x S) =
      (k + 1) * orderedSum a k S + (#S - (k + 1) * q) * orderedSum a (k + 1) S := by
  simp only [orderedSum]
  rw [weightedSum_insert_of_forall hx _ h, mul_weightedSum, mul_weightedSum, ← weightedSum_add]
  refine weightedSum_congr_weight _ fun j _ _ => ?_
  simp only [h1, Nat.add_right_cancel_iff]
  split_ifs with h2 h3 h3
  · omega
  · simp [factorial_succ]
  · simp [h3]
  · simp

end Semiring

/-- A weighted sum over the partitions as a combination of the sums over the ordered partitions into
`k` blocks. -/
theorem weightedSum_eq_sum_orderedSum [Field R] [CharZero R] (w : ℕ → R) (a : Finset ι → R)
    (S : Finset ι) :
    weightedSum w a S = ∑ k ∈ range (#S + 1), w k / k ! * orderedSum a k S := by
  simp only [orderedSum, weightedSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul, sum_eq_single_of_mem #π.parts
    (mem_range.2 (Nat.lt_succ_of_le π.card_parts_le_card)) fun k _ hk => by
      rw [ite_eq_right hk.symm, mul_zero], ite_eq_left rfl,
    div_mul_cancel₀ _ (by exact_mod_cast factorial_ne_zero _)]

end Finpartition
