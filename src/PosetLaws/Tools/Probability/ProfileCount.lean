/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic

/-!
# Freezing the counts

Statement in words (`sum_prod_bernWeight_le_of_card_profile_le`): consider tuples of `N` points of
the cube. The *profile* of a tuple says for every bit in how many of the points it is on. Let `S`
and `T` be two sets of tuples, and suppose that of every profile there are at most as many tuples
in `S` as in `T`. Then, for `N` independent copies of the random point with any biases in `[0, 1]`,
the tuple of the copies lies in `S` with at most the probability with which it lies in `T`.

A bit that is on in exactly `j` of the points contributes `pʲ (1 - p)^(N - j)` to the probability of
the tuple, so all tuples of one profile have the same probability (`prod_bernWeight_eq_profile`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube

variable {κ ι : Type*} [Fintype κ]

/-- The profile of a tuple of points: in how many of the points the bit `i` is on. -/
def tupleProfile (x : κ → ι → Bool) (i : ι) : ℕ := #{j | x j i = true}

/-- The probability of a tuple depends only on its profile. -/
theorem prod_bernWeight_eq_profile [Fintype ι] (p : ι → ℝ) (x : κ → ι → Bool) :
    ∏ j, bernWeight p (x j) =
      ∏ i, p i ^ tupleProfile x i * (1 - p i) ^ (Fintype.card κ - tupleProfile x i) := by
  classical
  simp only [bernWeight]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_ite, prod_const, prod_const, filter_not, card_sdiff_of_subset (filter_subset _ _),
    card_univ]
  rfl

/-- **Freezing the counts**: if of every profile there are at most as many tuples in `S` as in `T`,
then `S` has at most the probability of `T` for independent copies of the random point, for all
biases in `[0, 1]`. -/
theorem sum_prod_bernWeight_le_of_card_profile_le [Fintype ι] {p : ι → ℝ}
    (hp : IsBias p) {S T : Finset (κ → ι → Bool)}
    (h : ∀ γ : ι → ℕ, #{x ∈ S | tupleProfile x = γ} ≤ #{x ∈ T | tupleProfile x = γ}) :
    ∑ x ∈ S, ∏ j, bernWeight p (x j) ≤ ∑ x ∈ T, ∏ j, bernWeight p (x j) := by
  classical
  -- the probability of one tuple of the profile `γ`
  let c : (ι → ℕ) → ℝ := fun γ => ∏ i, p i ^ γ i * (1 - p i) ^ (Fintype.card κ - γ i)
  have hc : ∀ γ, 0 ≤ c γ := fun γ => prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (hp i).1 _) (pow_nonneg (sub_nonneg.2 (hp i).2) _)
  have key : ∀ R : Finset (κ → ι → Bool), R ⊆ S ∪ T → ∑ x ∈ R, ∏ j, bernWeight p (x j) =
      ∑ γ ∈ (S ∪ T).image tupleProfile, #{x ∈ R | tupleProfile x = γ} * c γ := fun R hR => by
    rw [← sum_fiberwise_of_maps_to fun x hx => mem_image_of_mem tupleProfile (hR hx)]
    refine sum_congr rfl fun γ _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [prod_bernWeight_eq_profile, (mem_filter.1 hx).2]
  rw [key S subset_union_left, key T subset_union_right]
  exact sum_le_sum fun γ _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h γ)) (hc γ)

end PosetLaws.Tools
