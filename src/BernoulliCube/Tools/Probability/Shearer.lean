/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Probability.Entropy

/-!
# Shearer's inequality

Mathlib-only tool.

Let `X i`, `i ∈ ι`, be finitely many random variables with finitely many values, and for `A ⊆ ι` let
`H(X_A)` be the entropy of the family `(X i)_{i ∈ A}`.

* `mul_entropy_le_sum_entropy`: **Shearer's inequality**. If every index lies in at least `k` of the
  sets `F j`, then `k H(X) ≤ ∑ j, H(X_{F j})`.
* `card_sub_one_mul_entropy_le_sum_entropy`: the case of the complements of the single indices,
  `(m - 1) H(X₁, …, Xₘ) ≤ ∑ l, H((Xᵢ)_{i ≠ l})` (Han's inequality).

The proof uses two properties of `A ↦ H(X_A)` only: it increases, and adding an index to a larger
set adds less (`entropy_insert_sub_le`).
-/

@[expose] public section

open Finset MeasureTheory

namespace BernoulliCube

variable {Ω ι J : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSingletonClass (S i)] {X : ∀ i, Ω → S i}

omit [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)] in
/-- The entropy `H(X_A)` of the family `(X i)_{i ∈ A}`. -/
noncomputable def jointEntropy (μ : Measure Ω) (X : ∀ i, Ω → S i) (A : Finset ι) : ℝ :=
  entropy μ fun ω (i : A) => X i ω

omit [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, MeasurableSingletonClass (S i)] in
/-- The family of the variables with index in `A` is measurable. -/
private theorem measurable_family (hX : ∀ i, Measurable (X i)) (A : Finset ι) :
    Measurable fun ω (i : A) => X i ω :=
  .of_eval fun i => hX i

/-- The family over `insert a A` has the entropy of the family over `A` together with `X a`. -/
private theorem entropy_insert (hX : ∀ i, Measurable (X i)) (a : ι) (A : Finset ι) :
    jointEntropy μ X (insert a A) =
      jointEntropy μ X A + condEntropy μ (X a) fun ω (i : A) => X i ω := by
  rw [jointEntropy, jointEntropy, ← entropy_prodMk (measurable_family hX A) (hX a)]
  refine entropy_congr_of_factorsThrough ((measurable_family hX A).prodMk (hX a))
    (measurable_family hX _) (fun ω ω' h => ?_) fun ω ω' h => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine funext fun ⟨i, hi⟩ => ?_
    rcases mem_insert.1 hi with rfl | hi
    · exact h₂
    · exact congrFun h₁ ⟨i, hi⟩
  · exact Prod.ext (funext fun i => congrFun h ⟨i, mem_insert_of_mem i.property⟩)
      (congrFun h ⟨a, mem_insert_self a A⟩)

/-- **Diminishing returns**: if `B ⊆ A`, then adding the variable `X a` raises the entropy of the
family over `A` by at most as much as the entropy of the family over `B`. -/
theorem entropy_insert_sub_le (hX : ∀ i, Measurable (X i)) (a : ι) {A B : Finset ι} (h : B ⊆ A) :
    jointEntropy μ X (insert a A) - jointEntropy μ X A ≤
      jointEntropy μ X (insert a B) - jointEntropy μ X B := by
  rw [entropy_insert hX, entropy_insert hX, add_sub_cancel_left, add_sub_cancel_left]
  exact condEntropy_anti (measurable_family hX A) (measurable_family hX B) (hX a)
    fun ω ω' hω => funext fun i => congrFun hω ⟨i, h i.property⟩

variable [Fintype ι] [Fintype J]

/-- **Shearer's inequality.** If every index lies in at least `k` of the sets `F j`, then
`k H(X) ≤ ∑ j, H(X_{F j})`. -/
theorem mul_entropy_le_sum_entropy (hX : ∀ i, Measurable (X i)) (F : J → Finset ι) {k : ℕ}
    (hF : ∀ i, k ≤ #{j | i ∈ F j}) :
    k * entropy μ (fun ω i => X i ω) ≤ ∑ j, jointEntropy μ X (F j) := by
  -- the inequality for the traces of the sets on `A`, by adding one index after the other
  have key (A : Finset ι) : k * jointEntropy μ X A ≤ ∑ j, jointEntropy μ X (F j ∩ A) := by
    induction A using Finset.induction_on with
    | empty =>
      refine le_trans (le_of_eq ?_) (sum_nonneg fun j _ => entropy_nonneg _)
      have : jointEntropy μ X ∅ = 0 := by
        simp [jointEntropy, entropy_def, Set.preimage,
          Subsingleton.elim _ (default : (i : (∅ : Finset ι)) → S i)]
      rw [this, mul_zero]
    | insert a A ha ih =>
      set g := jointEntropy μ X (insert a A) - jointEntropy μ X A
      have hg : 0 ≤ g := by
        rw [show g = _ from congrArg (· - _) (entropy_insert hX a A), add_sub_cancel_left]
        exact condEntropy_nonneg _ _ _
      have hstep (j : J) : (if a ∈ F j then g else 0) ≤
          jointEntropy μ X (F j ∩ insert a A) - jointEntropy μ X (F j ∩ A) := by
        by_cases haj : a ∈ F j
        · rw [ite_eq_left haj, inter_insert_of_mem haj]
          exact entropy_insert_sub_le hX a inter_subset_right
        · rw [ite_eq_right haj, inter_insert_of_notMem haj, sub_self]
      have hsum := sum_le_sum fun j (_ : j ∈ univ) => hstep j
      rw [← sum_filter, sum_const, nsmul_eq_mul, sum_sub_distrib] at hsum
      have hk : (k : ℝ) * g ≤ #{j | a ∈ F j} * g := by
        gcongr
        exact hF a
      linarith [mul_sub (k : ℝ) (jointEntropy μ X (insert a A)) (jointEntropy μ X A)]
  have huniv : entropy μ (fun ω i => X i ω) = jointEntropy μ X univ :=
    entropy_congr_of_factorsThrough (measurable_family hX univ) (.of_eval hX)
      (fun ω ω' h => funext fun i => congrFun h ⟨i, mem_univ i⟩)
      fun ω ω' h => funext fun i => congrFun h i
  rw [huniv]
  refine (key univ).trans_eq (sum_congr rfl fun j _ => ?_)
  rw [inter_univ]

/-- **Shearer's inequality** for the families that leave out one variable:
`(m - 1) H(X₁, …, Xₘ) ≤ ∑ l, H((Xᵢ)_{i ≠ l})`. -/
theorem card_sub_one_mul_entropy_le_sum_entropy (hX : ∀ i, Measurable (X i)) :
    (Fintype.card ι - 1) * entropy μ (fun ω i => X i ω) ≤
      ∑ l, entropy μ fun ω (i : {i // i ≠ l}) => X i.val ω := by
  have h := mul_entropy_le_sum_entropy (μ := μ) hX (fun l : ι => univ.erase l)
    (k := Fintype.card ι - 1) fun i => by simp [filter_ne, card_erase_of_mem]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : entropy μ (fun ω i => X i ω) = 0 := by
      simp [entropy_def, Set.preimage, Subsingleton.elim _ (default : (i : ι) → S i)]
    simp [this]
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h
  refine h.trans_eq (sum_congr rfl fun l _ => ?_)
  exact entropy_congr_of_factorsThrough (.of_eval fun i => hX i) (measurable_family hX _)
    (fun ω ω' h => funext fun ⟨i, hi⟩ => congrFun h ⟨i, ne_of_mem_erase hi⟩)
    fun ω ω' h => funext fun ⟨i, hi⟩ => congrFun h ⟨i, mem_erase.2 ⟨hi, mem_univ i⟩⟩

end BernoulliCube
