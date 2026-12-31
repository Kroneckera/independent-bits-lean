/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Reading

/-!
# The covariance of two sets

For a mass vector `ν` on `P` and finite sets `A`, `B` let `ν(A) = ∑_{v ∈ A} ν v` and
`setCov ν A B = ν(A ∩ B) - ν(A) ν(B)`.

* Inclusion–exclusion (`setCov_inter_add_setCov_union`), and the form
  `ν(A ∩ B) ν(neither A nor B) - ν(A \ B) ν(B \ A)` for total mass one (`setCov_eq_mul_sub_mul`).
* The covariance under a push-forward is the covariance of the preimages (`setCov_pushMass`), and
  under the law of a map `f` of independent bits it is the covariance of the events `f(x) ∈ A` and
  `f(x) ∈ B` (`setCov_readingLaw`).
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

variable {P Q : Type*} [DecidableEq P] {ν : P → ℝ}

/-- The covariance `ν(A ∩ B) - ν(A) ν(B)` of the indicators of two sets under `ν`. -/
noncomputable def setCov (ν : P → ℝ) (A B : Finset P) : ℝ :=
  ∑ v ∈ A ∩ B, ν v - (∑ v ∈ A, ν v) * ∑ v ∈ B, ν v

theorem setCov_comm (ν : P → ℝ) (A B : Finset P) : setCov ν A B = setCov ν B A := by
  rw [setCov, setCov, inter_comm, mul_comm]

/-- Inclusion–exclusion: `1_{B ∩ C} + 1_{B ∪ C} = 1_B + 1_C`. -/
theorem setCov_inter_add_setCov_union (ν : P → ℝ) (A B C : Finset P) :
    setCov ν A (B ∩ C) + setCov ν A (B ∪ C) = setCov ν A B + setCov ν A C := by
  have h1 := sum_union_inter (s₁ := A ∩ B) (s₂ := A ∩ C) (f := ν)
  have h2 := sum_union_inter (s₁ := B) (s₂ := C) (f := ν)
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left] at h1
  unfold setCov
  linear_combination h1 - (∑ v ∈ A, ν v) * h2

/-- For a vector of total mass one the covariance with the whole space vanishes. -/
theorem setCov_univ [Fintype P] (h1 : ∑ v, ν v = 1) (A : Finset P) : setCov ν A univ = 0 := by
  simp [setCov, h1]

/-- For a vector of total mass one the covariance of two sets is
`ν(U ∩ V) ν(neither U nor V) - ν(U \ V) ν(V \ U)`. -/
theorem setCov_eq_mul_sub_mul [Fintype P] (h1 : ∑ v, ν v = 1) (U V : Finset P) :
    setCov ν U V = (∑ v ∈ U ∩ V, ν v) * ∑ v ∈ (U ∪ V)ᶜ, ν v -
      (∑ v ∈ U \ V, ν v) * ∑ v ∈ V \ U, ν v := by
  have hU := sum_inter_add_sum_sdiff U V ν
  have hV := sum_inter_add_sum_sdiff V U ν
  have hc := sum_add_sum_compl (U ∪ V) ν
  have hu := sum_union_inter (s₁ := U) (s₂ := V) (f := ν)
  rw [inter_comm V U] at hV
  have h2 : ∑ v ∈ (U ∪ V)ᶜ, ν v = 1 - (∑ v ∈ U ∩ V, ν v + ∑ v ∈ U \ V, ν v +
      ∑ v ∈ V \ U, ν v) := by linarith
  rw [setCov, ← hU, ← hV, h2]
  ring

/-- For a law nested sets are nonnegatively correlated. -/
theorem setCov_nonneg_of_subset [Fintype P] (hν : ν ∈ simplex P) {U V : Finset P}
    (h : U ⊆ V) : 0 ≤ setCov ν U V := by
  rw [setCov, inter_eq_left.2 h, sub_nonneg]
  exact mul_le_of_le_one_right (sum_nonneg fun v _ => hν.1 v)
    (hν.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ V) fun v _ _ => hν.1 v)

/-- The covariance of two fixed sets is continuous in the mass vector. -/
theorem continuous_setCov (A B : Finset P) : Continuous fun ν : P → ℝ => setCov ν A B := by
  unfold setCov
  fun_prop

/-! ### Change of the space -/

/-- The covariance of two sets under a push-forward is the covariance of their preimages. -/
theorem setCov_pushMass [Fintype Q] [DecidableEq Q] (φ : Q → P) (κ : Q → ℝ) (U V : Finset P) :
    setCov (pushMass φ κ) U V =
      setCov κ (univ.filter fun a => φ a ∈ U) (univ.filter fun a => φ a ∈ V) := by
  simp only [setCov, sum_mem_pushMass, mem_inter, filter_and]

/-- The mass of an event of the first coordinate is its mass under the first marginal. -/
theorem sum_product_univ {R : Type*} [Fintype P] [Fintype R] {μ : P × R → ℝ}
    (h : pushMass Prod.fst μ = ν) (C : Finset P) :
    ∑ r ∈ C ×ˢ (univ : Finset R), μ r = ∑ v ∈ C, ν v := by
  rw [← h, sum_mem_pushMass]
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp

/-- The covariance of two events of the first coordinate is their covariance under the first
marginal. -/
theorem setCov_product_univ {R : Type*} [Fintype P] [Fintype R] [DecidableEq R]
    {μ : P × R → ℝ} (h : pushMass Prod.fst μ = ν) (C D : Finset P) :
    setCov μ (C ×ˢ (univ : Finset R)) (D ×ˢ univ) = setCov ν C D := by
  rw [setCov, setCov, product_inter_product, inter_self, sum_product_univ h, sum_product_univ h,
    sum_product_univ h]

/-- The covariance of two sets under the law of `f(x)` is the covariance of the events
`f(x) ∈ A` and `f(x) ∈ B`. -/
theorem setCov_readingLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (f : (ι → Bool) → P) (A B : Finset P) :
    setCov (readingLaw p f) A B =
      bernCov p ((f ⁻¹' A).indicator 1) ((f ⁻¹' B).indicator 1) := by
  rw [bernCov_indicator_one, setCov, sum_readingLaw_mem, sum_readingLaw_mem, sum_readingLaw_mem,
    coe_inter, Set.preimage_inter]

end PosetLaws.Laws
