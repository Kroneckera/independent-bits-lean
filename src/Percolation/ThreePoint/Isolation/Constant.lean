/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.TransformClasses
public import Percolation.ThreePoint.Isolation.Exponent

/-!
# The best isolation exponent

For a law `μ` of the partition of the terminals `T` let `o = μ ⊥` be the probability that no two
terminals are joined, and `Iᵢ` the probability that the terminal `i` is joined to no other one.

* `bestIsolationExponent T` is the smallest number `κ` with `o ^ κ ≤ ∏ i, Iᵢ` for all laws in
  `bondClosure T`, the laws of bond networks and their limits (`isLeast_bestIsolationExponent`).
  It lies between `2` and `isolationExponent (card T)` (`two_le_bestIsolationExponent`,
  `bestIsolationExponent_le`).
* `exists_isolProb_lt_rpow_of_lt`: a smaller exponent fails for some law with `0 < o < 1`.

The value of this number is not known, already for three terminals. The mathematics is in *Monotone
Functions of Independent Bits*, the chapters on one edge and on the body of road laws.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*} [Fintype T]

/-- **The best isolation exponent**: the smallest number `κ` with `μ ⊥ ^ κ ≤ ∏ i, isolProb μ i` for
all laws of bond networks with the terminals `T` and for their limits. -/
noncomputable def bestIsolationExponent (T : Type*) [Fintype T] : ℝ :=
  sInf {κ | ∀ μ ∈ bondClosure T, μ ⊥ ^ κ ≤ ∏ i, isolProb μ i}

/-- One edge between two terminals shows that no exponent below `2` is possible. -/
private theorem two_le_of_forall_rpow_le [Nontrivial T] {κ : ℝ}
    (h : ∀ μ ∈ bondClosure T, μ ⊥ ^ κ ≤ ∏ i, isolProb μ i) : 2 ≤ κ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have hc : 1 < ({a, b} : Finset T).card := by rw [card_pair hab]; norm_num
  have h1 := h _ (bondLaws_subset_bondClosure _ (hyperedgeLaw_mem_bondLaws ({a, b} : Finset T)
    (q := 1 / 2) ⟨by norm_num, by norm_num⟩ (card_pair hab).le))
  have h2 : ∏ i, isolProb (hyperedgeLaw ({a, b} : Finset T) (1 / 2)) i = (1 / 2 : ℝ) ^ (2 : ℝ) := by
    rw [← prod_subset (subset_univ {a, b}) fun i _ hi => isolProb_hyperedgeLaw_of_notMem hi _,
      prod_congr rfl fun i hi => isolProb_hyperedgeLaw_of_mem hc hi _, prod_const, card_pair hab,
      ← Real.rpow_natCast]
    norm_num
  rw [hyperedgeLaw_bot hc, h2, sub_self_div_two] at h1
  exact (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).1 h1

/-- **The best isolation exponent is attained**: it is itself an exponent for which the isolation
inequality holds, and the smallest one. -/
theorem isLeast_bestIsolationExponent (T : Type*) [Fintype T] [Nontrivial T] :
    IsLeast {κ | ∀ μ ∈ bondClosure T, μ ⊥ ^ κ ≤ ∏ i, isolProb μ i} (bestIsolationExponent T) := by
  have hne : {κ : ℝ | ∀ μ ∈ bondClosure T, μ ⊥ ^ κ ≤ ∏ i, isolProb μ i}.Nonempty :=
    ⟨isolationExponent (Fintype.card T), fun μ hμ => isolProb_isolationExponent hμ⟩
  have hbdd : BddBelow {κ : ℝ | ∀ μ ∈ bondClosure T, μ ⊥ ^ κ ≤ ∏ i, isolProb μ i} :=
    ⟨2, fun κ hκ => two_le_of_forall_rpow_le hκ⟩
  have h2 : 2 ≤ bestIsolationExponent T := le_csInf hne fun κ hκ => two_le_of_forall_rpow_le hκ
  refine ⟨fun μ hμ => ?_, fun κ hκ => csInf_le hbdd hκ⟩
  have hnn := nonneg_of_mem_bondClosure hμ
  rcases (hnn ⊥).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith)]
    exact prod_nonneg fun i _ => lawProb_nonneg hnn _
  · -- the exponents for one law form a closed set
    have hcl : IsClosed {κ : ℝ | μ ⊥ ^ κ ≤ ∏ i, isolProb μ i} :=
      isClosed_le (Real.continuous_const_rpow h0.ne') continuous_const
    have hsub : {κ : ℝ | ∀ μ ∈ bondClosure T, μ ⊥ ^ κ ≤ ∏ i, isolProb μ i} ⊆
        {κ : ℝ | μ ⊥ ^ κ ≤ ∏ i, isolProb μ i} := fun κ hκ => hκ μ hμ
    exact closure_minimal hsub hcl (csInf_mem_closure hne hbdd)

/-- **The isolation inequality with the best exponent.** -/
theorem rpow_bestIsolationExponent_le [Nontrivial T] {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) :
    μ ⊥ ^ bestIsolationExponent T ≤ ∏ i, isolProb μ i :=
  (isLeast_bestIsolationExponent T).1 μ hμ

/-- The best isolation exponent is at least `2`. -/
theorem two_le_bestIsolationExponent (T : Type*) [Fintype T] [Nontrivial T] :
    2 ≤ bestIsolationExponent T :=
  two_le_of_forall_rpow_le (isLeast_bestIsolationExponent T).1

/-- The best isolation exponent is at most the exponent `isolationExponent` for the number of the
terminals. -/
theorem bestIsolationExponent_le (T : Type*) [Fintype T] [Nontrivial T] :
    bestIsolationExponent T ≤ isolationExponent (Fintype.card T) :=
  (isLeast_bestIsolationExponent T).2 fun _ hμ => isolProb_isolationExponent hμ

/-- If `0 < κ` is smaller than the best isolation exponent, some law of a bond network or limit of
such laws has `∏ i, Iᵢ < o ^ κ`, with `0 < o < 1`. -/
theorem exists_isolProb_lt_rpow_of_lt [Nontrivial T] {κ : ℝ} (h0 : 0 < κ)
    (hκ : κ < bestIsolationExponent T) :
    ∃ μ ∈ bondClosure T, 0 < μ ⊥ ∧ μ ⊥ < 1 ∧ ∏ i, isolProb μ i < μ ⊥ ^ κ := by
  obtain ⟨μ, hμ, hlt⟩ : ∃ μ ∈ bondClosure T, ∏ i, isolProb μ i < μ ⊥ ^ κ := by
    by_contra! h
    exact ((isLeast_bestIsolationExponent T).2 h).not_gt hκ
  have hnn := nonneg_of_mem_bondClosure hμ
  have hle : ∀ i, μ ⊥ ≤ isolProb μ i := fun i => by
    rw [← lawProb_singleton μ ⊥]
    refine lawProb_mono hnn fun π hπ => ?_
    rw [Set.mem_singleton_iff.1 hπ]
    exact fun j hj => hj.symm
  have hpos : 0 < μ ⊥ := (hnn ⊥).lt_of_ne fun h => by
    rw [← h, Real.zero_rpow h0.ne'] at hlt
    exact hlt.not_ge (prod_nonneg fun i _ => lawProb_nonneg hnn _)
  refine ⟨μ, hμ, hpos, not_le.1 fun h1 => ?_, hlt⟩
  have h2 : μ ⊥ ≤ 1 := by
    rw [← sum_eq_one_of_mem_bondClosure hμ]
    exact single_le_sum (fun π _ => hnn π) (mem_univ ⊥)
  rw [h2.antisymm h1, Real.one_rpow] at hlt
  exact hlt.not_ge (one_le_prod₀ fun i _ => h1.trans (hle i))

end Percolation
