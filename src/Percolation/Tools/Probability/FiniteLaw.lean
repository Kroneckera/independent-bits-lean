/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Probabilities under a law on a finite type

Outline: `GUIDE.md` §1.9.

A law on a finite type `Ω` is given by its masses `μ : Ω → ℝ`, and `lawProb μ A` is the probability
of the event `A`, the sum of the masses of its points. No condition on `μ` is part of the
definition: the sign and the total mass are hypotheses where they are needed.

* Probabilities are additive in the event and linear in the law (`lawProb_union`, `lawProb_add`,
  `lawProb_smul`), and continuous in the law (`continuous_lawProb`).
* A point mass gives probability `0` or `1` (`lawProb_single`). For nonnegative masses the
  probability is nonnegative and monotone in the event (`lawProb_nonneg`, `lawProb_mono`), and it is
  `0` exactly for the events on which `μ` vanishes (`lawProb_eq_zero_iff`).
* `lawProb_eq_sum_mul` writes a probability as the mean of an indicator; for the weights of a
  Bernoulli product it is `bernProb` (`lawProb_bernWeight`).
* `coinLaw t x y` is the law of one random bit with the values `x` and `y`: it has the mass `1 - t`
  at `x` and the mass `t` at `y` (`sum_coinLaw_mul`, `lawProb_coinLaw`).
-/

@[expose] public section

open Finset

namespace Percolation

/-! ### Probabilities of events -/

section LawProb

variable {Ω : Type*} [Fintype Ω]

/-- The probability of the event `A` under the law with the masses `μ`. -/
noncomputable def lawProb (μ : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∑ ω, A.indicator μ ω

/-- Unfolding of `lawProb`. -/
theorem lawProb_def (μ : Ω → ℝ) (A : Set Ω) : lawProb μ A = ∑ ω, A.indicator μ ω :=
  rfl

/-- The probability of an event is the mean of its indicator. -/
theorem lawProb_eq_sum_mul (μ : Ω → ℝ) (A : Set Ω) :
    lawProb μ A = ∑ ω, μ ω * A.indicator 1 ω :=
  sum_congr rfl fun ω _ => by by_cases h : ω ∈ A <;> simp [h]

/-- The probability of an event under the weights of a Bernoulli product. -/
theorem lawProb_bernWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (A : Set (ι → Bool)) : lawProb (BernoulliCube.bernWeight p) A = BernoulliCube.bernProb p A :=
  lawProb_eq_sum_mul _ A

/-- The probability of an event is continuous in the law. -/
theorem continuous_lawProb (A : Set Ω) : Continuous fun μ : Ω → ℝ => lawProb μ A := by
  simp only [lawProb_eq_sum_mul]
  fun_prop

/-- Probabilities under a nonnegative law are nonnegative. -/
theorem lawProb_nonneg {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Set Ω) : 0 ≤ lawProb μ A :=
  sum_nonneg fun ω _ => Set.indicator_nonneg (fun _ _ => hμ _) ω

/-- The probability of an event is monotone in the event. -/
theorem lawProb_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {A B : Set Ω} (h : A ⊆ B) :
    lawProb μ A ≤ lawProb μ B :=
  sum_le_sum fun ω _ => Set.indicator_le_indicator_of_subset h (fun _ => hμ _) ω

/-- The impossible event has probability zero. -/
@[simp]
theorem lawProb_empty (μ : Ω → ℝ) : lawProb μ ∅ = 0 := by
  simp [lawProb]

/-- The sure event has the total mass of the law. -/
@[simp]
theorem lawProb_univ (μ : Ω → ℝ) : lawProb μ Set.univ = ∑ ω, μ ω := by
  simp [lawProb]

/-- Probabilities under a nonnegative law of total mass one are at most one. -/
theorem lawProb_le_one {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1) (A : Set Ω) :
    lawProb μ A ≤ 1 :=
  (lawProb_mono hμ (Set.subset_univ A)).trans_eq ((lawProb_univ μ).trans hsum)

/-- A single point has its own mass. -/
@[simp]
theorem lawProb_singleton (μ : Ω → ℝ) (ω : Ω) : lawProb μ {ω} = μ ω := by
  classical
  simp [lawProb, Set.indicator_apply]

/-- The probability of an event under a point mass. -/
theorem lawProb_single [DecidableEq Ω] (ω : Ω) (A : Set Ω) :
    lawProb (Pi.single ω 1) A = A.indicator 1 ω := by
  rw [lawProb_def, sum_eq_single_of_mem ω (mem_univ ω) fun σ _ hσ => by simp [hσ]]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- A nonnegative law gives probability `0` to an event iff it vanishes on it. -/
theorem lawProb_eq_zero_iff {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {A : Set Ω} :
    lawProb μ A = 0 ↔ ∀ ω ∈ A, μ ω = 0 := by
  rw [lawProb_def, sum_eq_zero_iff_of_nonneg fun ω _ => Set.indicator_nonneg (fun σ _ => hμ σ) ω]
  simp [Set.indicator_apply_eq_zero]

/-- The probability of a finite set of points. -/
theorem lawProb_coe_finset (μ : Ω → ℝ) (s : Finset Ω) : lawProb μ ↑s = ∑ ω ∈ s, μ ω :=
  sum_indicator_subset μ (subset_univ s)

/-- Probabilities of disjoint events add up. -/
theorem lawProb_union (μ : Ω → ℝ) {A B : Set Ω} (h : Disjoint A B) :
    lawProb μ (A ∪ B) = lawProb μ A + lawProb μ B := by
  simp only [lawProb, Set.indicator_union_of_disjoint h, sum_add_distrib]

/-- The probability of an event under a sum of laws. -/
theorem lawProb_add (μ ν : Ω → ℝ) (A : Set Ω) :
    lawProb (μ + ν) A = lawProb μ A + lawProb ν A := by
  simp only [lawProb, Set.indicator_add', Pi.add_apply, sum_add_distrib]

/-- The probability of an event under a multiple of a law. -/
theorem lawProb_smul (c : ℝ) (μ : Ω → ℝ) (A : Set Ω) :
    lawProb (c • μ) A = c * lawProb μ A := by
  simp only [lawProb_eq_sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

/-- Subadditivity for two events under a nonnegative law. -/
theorem lawProb_union_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A B : Set Ω) :
    lawProb μ (A ∪ B) ≤ lawProb μ A + lawProb μ B := by
  rw [lawProb_def, lawProb_def, lawProb_def, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : ω ∈ A
  · rw [Set.indicator_of_mem (Set.mem_union_left _ h), Set.indicator_of_mem h]
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun σ _ => hμ σ) ω)
  · by_cases hB : ω ∈ B
    · rw [Set.indicator_of_mem (Set.mem_union_right _ hB), Set.indicator_of_mem hB,
        Set.indicator_of_notMem h, zero_add]
    · rw [Set.indicator_of_notMem (show ω ∉ A ∪ B by simp [h, hB]),
        Set.indicator_of_notMem h, Set.indicator_of_notMem hB, zero_add]

/-- The union bound for a finite family of events. -/
theorem lawProb_iUnion_le {ι : Type*} [Fintype ι] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (A : ι → Set Ω) : lawProb μ (⋃ i, A i) ≤ ∑ i, lawProb μ (A i) := by
  simp only [lawProb_def]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hnn : ∀ i, 0 ≤ (A i).indicator μ ω := fun i =>
    Set.indicator_nonneg (fun σ _ => hμ σ) ω
  by_cases hω : ω ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
    rw [Set.indicator_of_mem hω]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (A j).indicator μ ω)
      (fun j _ => hnn j) (Finset.mem_univ i))
    exact le_of_eq (Set.indicator_of_mem hi μ).symm
  · rw [Set.indicator_of_notMem hω]
    exact sum_nonneg fun i _ => hnn i

/-- Expectation under a finite weight vector, as a linear functional on observables. -/
noncomputable def lawExp (μ : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ ω, μ ω * f ω
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    mul_sum]

/-- The expectation is the sum of the weighted values. -/
theorem lawExp_apply (μ f : Ω → ℝ) : lawExp μ f = ∑ ω, μ ω * f ω := rfl

/-- An indicator has expectation equal to the mass of its event. -/
@[simp] theorem lawExp_indicator_one (μ : Ω → ℝ) (A : Set Ω) :
    lawExp μ (A.indicator 1) = lawProb μ A := (lawProb_eq_sum_mul μ A).symm

/-- Expectation under nonnegative weights preserves inequalities. -/
theorem lawExp_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) : Monotone (lawExp μ) := by
  intro f g hfg
  rw [lawExp_apply, lawExp_apply]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hμ ω)

/-- Absolute expectation is bounded by the expectation of the absolute value. -/
theorem abs_lawExp_le {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → ℝ) :
    |lawExp μ f| ≤ lawExp μ (fun ω => |f ω|) := by
  rw [lawExp_apply, lawExp_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
  rw [abs_mul, abs_of_nonneg (hμ ω)]

end LawProb

/-! ### Laws with two values -/

section CoinLaw

variable {Ω : Type*} [DecidableEq Ω]

/-- The law with the mass `1 - t` at `x` and the mass `t` at `y`. -/
noncomputable def coinLaw (t : ℝ) (x y : Ω) : Ω → ℝ :=
  (1 - t) • Pi.single x 1 + t • Pi.single y 1

/-- Unfolding of `coinLaw`. -/
theorem coinLaw_def (t : ℝ) (x y : Ω) :
    coinLaw t x y = (1 - t) • Pi.single x 1 + t • Pi.single y 1 :=
  rfl

/-- The two values may be exchanged together with the two probabilities. -/
theorem coinLaw_comm (t : ℝ) (x y : Ω) : coinLaw t x y = coinLaw (1 - t) y x := by
  rw [coinLaw, coinLaw, sub_sub_cancel, add_comm]

/-- The masses of a law with two values are nonnegative when `t` is a probability. -/
theorem coinLaw_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) (x y ω : Ω) : 0 ≤ coinLaw t x y ω := by
  have h := sub_nonneg.2 ht.2
  simp only [coinLaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp [ht.1, h]

variable [Fintype Ω]

/-- The mean of `φ` under a law with two values. -/
theorem sum_coinLaw_mul (t : ℝ) (x y : Ω) (φ : Ω → ℝ) :
    ∑ ω, coinLaw t x y ω * φ ω = (1 - t) * φ x + t * φ y := by
  simp [coinLaw, Pi.single_apply, add_mul, sum_add_distrib]

/-- A law with two values has total mass one. -/
theorem sum_coinLaw (t : ℝ) (x y : Ω) : ∑ ω, coinLaw t x y ω = 1 := by
  simpa using sum_coinLaw_mul t x y 1

open scoped Classical in
/-- The probability of an event under a law with two values. -/
theorem lawProb_coinLaw (t : ℝ) (x y : Ω) (A : Set Ω) :
    lawProb (coinLaw t x y) A = (if x ∈ A then 1 - t else 0) + if y ∈ A then t else 0 := by
  rw [lawProb_eq_sum_mul, sum_coinLaw_mul]
  simp [Set.indicator_apply]

end CoinLaw

end Percolation
