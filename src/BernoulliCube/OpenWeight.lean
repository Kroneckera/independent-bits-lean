/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event

/-!
# Generating functions of events

Outline: `GUIDE.md` §13.

For weights `l : ι → ℝ` the generating function of an event `A` on the Boolean cube is the sum over
the points `x` of `A` of the products `∏ i with x i, l i`: every open coordinate contributes its
weight and every closed one the factor `1`. For `l = 1` it is the number of points of `A`. With the
odds `l i = p i / (1 - p i)` it is the probability of `A` under the Bernoulli product with the
biases `p`, divided by the probability `∏ i, (1 - p i)` that all coordinates are closed
(`bernProb_eq_mul_openWeight`).

A configuration is its set of open coordinates (`openSetEquiv`); its weight is
`∏_X p ∏_{Xᶜ} (1 - p)` over its open set `X` (`bernWeight_eq_prod_filter`), and by Möbius
inversion the alternating sum `∑_{V ⊇ X} (-1) ^ |V \ X| ∏_V p` (`bernWeight_eq_sum_superset`).
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Configurations as sets of open coordinates -/

variable (ι) in
/-- A configuration of the cube is its set of open coordinates. -/
def openSetEquiv : (ι → Bool) ≃ Finset ι where
  toFun x := univ.filter fun i => x i = true
  invFun := onesPoint
  left_inv x := funext fun i => by cases hx : x i <;> simp [hx]
  right_inv S := by ext; simp

/-- The open set of a configuration. -/
@[simp]
theorem openSetEquiv_apply (x : ι → Bool) :
    openSetEquiv ι x = univ.filter fun i => x i = true :=
  rfl

/-- The configuration of an open set. -/
@[simp]
theorem openSetEquiv_symm_apply (S : Finset ι) : (openSetEquiv ι).symm S = onesPoint S :=
  rfl

/-- The open set of the word with the set `S` of ones is `S`. -/
theorem openSetEquiv_onesPoint (S : Finset ι) : openSetEquiv ι (onesPoint S) = S :=
  (openSetEquiv ι).apply_symm_apply S

/-- The weight of a configuration is the product of the biases over its open set and of the
failure probabilities over the complement. -/
theorem bernWeight_eq_prod_filter (p : ι → ℝ) (x : ι → Bool) :
    bernWeight p x = (∏ i ∈ univ.filter (fun i => x i = true), p i) *
      ∏ i ∈ (univ.filter fun i => x i = true)ᶜ, (1 - p i) := by
  rw [bernWeight, prod_ite, compl_filter]

/-- **Möbius expansion of a weight**: the weight `∏_X p ∏_{Xᶜ} (1 - p)` of the configuration with
the open set `X` is the alternating sum `∑_{V ⊇ X} (-1) ^ |V \ X| ∏_V p`. -/
theorem bernWeight_eq_sum_superset (p : ι → ℝ) (x : ι → Bool) :
    bernWeight p x = ∑ V with openSetEquiv ι x ⊆ V,
      (-1 : ℝ) ^ #(V \ openSetEquiv ι x) * ∏ i ∈ V, p i := by
  rw [bernWeight_eq_prod_filter, ← openSetEquiv_apply]
  set X := openSetEquiv ι x
  have hexp : ∏ i ∈ Xᶜ, (1 - p i) = ∑ Y ∈ Xᶜ.powerset, (-1 : ℝ) ^ #Y * ∏ i ∈ Y, p i := by
    simpa using prod_sub (fun _ => (1 : ℝ)) p Xᶜ
  have hd {Y : Finset ι} (hY : Y ∈ Xᶜ.powerset) : Disjoint X Y :=
    disjoint_left.2 fun i hiX hiY => mem_compl.1 (mem_powerset.1 hY hiY) hiX
  rw [hexp, mul_sum]
  refine sum_nbij' (X ∪ ·) (· \ X) (fun Y _ => by simp) (fun V _ => by simp [subset_iff])
    (fun Y hY => union_sdiff_cancel_left (hd hY))
    (fun V hV => union_sdiff_of_subset (mem_filter.1 hV).2) fun Y hY => ?_
  rw [union_sdiff_cancel_left (hd hY), prod_union (hd hY)]
  ring

/-! ### Generating functions -/

/-- The generating function of an event on the Boolean cube: the sum over its points of the product
of the weights of the open coordinates. -/
noncomputable def openWeight (l : ι → ℝ) (A : Set (ι → Bool)) : ℝ :=
  ∑ x, A.indicator (fun x => ∏ i, if x i then l i else 1) x

/-- Unfolding of `openWeight`. -/
theorem openWeight_apply (l : ι → ℝ) (A : Set (ι → Bool)) :
    openWeight l A = ∑ x, A.indicator (fun x => ∏ i, if x i then l i else 1) x :=
  rfl

open Classical in
/-- The generating function as a sum over the sets of open coordinates. -/
theorem openWeight_eq_sum_finset (l : ι → ℝ) (A : Set (ι → Bool)) :
    openWeight l A = ∑ U : Finset ι with onesPoint U ∈ A, ∏ i ∈ U, l i := by
  rw [openWeight_apply, sum_filter, ← (openSetEquiv ι).symm.sum_comp]
  exact sum_congr rfl fun U _ => by simp [Set.indicator_apply, prod_ite_mem]

/-- The generating function of an event is nonnegative for nonnegative weights. -/
theorem openWeight_nonneg {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (A : Set (ι → Bool)) :
    0 ≤ openWeight l A :=
  sum_nonneg fun x _ => Set.indicator_nonneg
    (fun x _ => prod_nonneg fun i _ => by split_ifs <;> simp [hl i]) x

/-- The generating function grows with the event, for nonnegative weights. -/
theorem openWeight_mono {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) {A B : Set (ι → Bool)} (h : A ⊆ B) :
    openWeight l A ≤ openWeight l B :=
  sum_le_sum fun x _ => Set.indicator_le_indicator_of_subset h
    (fun x => prod_nonneg fun i _ => by split_ifs <;> simp [hl i]) x

/-- The generating function of the sure event is at least one, for nonnegative weights. -/
theorem one_le_openWeight_univ {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) :
    1 ≤ openWeight l Set.univ := by
  rw [openWeight_eq_sum_finset]
  refine le_of_eq_of_le (prod_empty (f := l)).symm ?_
  exact single_le_sum (f := fun U : Finset ι => ∏ i ∈ U, l i)
    (fun U _ => prod_nonneg fun i _ => hl i) (by simp)

/-- The Bernoulli probability of an event in terms of its generating function at the odds
`p i / (1 - p i)`, when no bias is `1`. -/
theorem bernProb_eq_mul_openWeight {p : ι → ℝ} (hp : ∀ i, p i ≠ 1) (A : Set (ι → Bool)) :
    bernProb p A = (∏ i, (1 - p i)) * openWeight (fun i => p i / (1 - p i)) A := by
  rw [bernProb_def, bernExp, openWeight_apply, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one, bernWeight,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hp i).symm)]
    · rw [mul_one]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, mul_zero]

end BernoulliCube
