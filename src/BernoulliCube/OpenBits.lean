/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Words with many ones

Bounds for the probability that all bits of some set are on, or off.

* `bernProb_Ici`: the word is at least `z` with probability `∏ p i` over the ones of `z`. These
  probabilities are modular (`bernProb_Ici_mul_bernProb_Ici`); so two words with a common one at the
  bit `i` have to pay for this bit only once (`bernProb_Ici_mul_bernProb_Ici_le`).
* `exp_neg_one_le_bernProb_forall_false`, `bernProb_forall_false_mul_card_le`: for bits with the
  bias `1 - e ^ (-1 / T)`, the probability `e ^ (-y / T)` that a set of `y` bits is off is at least
  `1 / e` for `y ≤ T`, and at most `T / (e y)`.
* `bernProb_exists_forall_le`: if all bits have the bias `p`, then all bits of one of `N` given sets
  with `c` elements are on with probability at most `N p ^ c`. In particular at least `m` bits are
  on with probability at most `(#ι choose m) p ^ m` (`bernProb_le_card_le`).
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The ones of a word -/

/-- The probability that all ones of the word `z` are on. -/
theorem bernProb_Ici (p : ι → ℝ) (z : ι → Bool) :
    bernProb p (Set.Ici z) = ∏ i with z i = true, p i := by
  rw [← bernProb_forall_mem]
  congr 1
  ext x
  simp [Pi.le_def, Bool.le_iff_imp]

/-- The probabilities that all ones of a word are on are modular. -/
theorem bernProb_Ici_mul_bernProb_Ici (p : ι → ℝ) (z z' : ι → Bool) :
    bernProb p (Set.Ici z) * bernProb p (Set.Ici z') =
      bernProb p (Set.Ici (z ⊓ z')) * bernProb p (Set.Ici (z ⊔ z')) := by
  have h₁ : ({i | (z ⊔ z') i = true} : Finset ι) =
      ({i | z i = true} : Finset ι) ∪ ({i | z' i = true} : Finset ι) := by ext; simp
  have h₂ : ({i | (z ⊓ z') i = true} : Finset ι) =
      ({i | z i = true} : Finset ι) ∩ ({i | z' i = true} : Finset ι) := by ext; simp
  rw [bernProb_Ici, bernProb_Ici, bernProb_Ici, bernProb_Ici, h₁, h₂, ← prod_union_inter, mul_comm]

/-- All ones of `z` are on with probability at most `p i`, for every bit `i` with `z i = 1`. -/
theorem bernProb_Ici_le {p : ι → ℝ} (hp : IsBias p) {z : ι → Bool} {i : ι} (hz : z i = true) :
    bernProb p (Set.Ici z) ≤ p i := by
  rw [bernProb_Ici, ← mul_prod_erase _ _ (mem_filter.2 ⟨mem_univ i, hz⟩)]
  exact mul_le_of_le_one_right (hp i).1 (prod_le_one₀ (fun i _ => (hp i).1) fun i _ => (hp i).2)

/-- If two words have a common one at the bit `i`, then this bit has to be paid for only once. -/
theorem bernProb_Ici_mul_bernProb_Ici_le {p : ι → ℝ} (hp : IsBias p) {z z' : ι → Bool} {i : ι}
    (hz : z i = true) (hz' : z' i = true) :
    bernProb p (Set.Ici z) * bernProb p (Set.Ici z') ≤ p i * bernProb p (Set.Ici (z ⊔ z')) := by
  rw [bernProb_Ici_mul_bernProb_Ici]
  exact mul_le_mul_of_nonneg_right (bernProb_Ici_le hp (by simp [hz, hz'])) (bernProb_nonneg hp _)

/-! ### Closed bits -/

/-- If every bit is on with probability `1 - e ^ (-1 / T)`, then all bits of a set with at most `T`
elements are off with probability at least `e ^ (-1)`. -/
theorem exp_neg_one_le_bernProb_forall_false {T : ℝ} (hT : 0 < T) {A : Finset ι}
    (hA : (#A : ℝ) ≤ T) :
    Real.exp (-1) ≤ bernProb (fun _ => 1 - Real.exp (-T⁻¹)) {x | ∀ i ∈ A, x i = false} := by
  rw [bernProb_forall_mem_false]
  simp only [sub_sub_cancel, Finset.prod_const]
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.2
  have hdiv : (#A : ℝ) * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hT]
    exact hA
  linarith

/-- If every bit is on with probability `1 - e ^ (-1 / T)`, then a set of `y` bits is off with a
probability at most `T / (e y)`, since `y e ^ (-y / T) ≤ T / e`. -/
theorem bernProb_forall_false_mul_card_le {T : ℝ} (hT : 0 < T) (A : Finset ι) :
    bernProb (fun _ => 1 - Real.exp (-T⁻¹)) {x | ∀ i ∈ A, x i = false} * #A ≤
      T / Real.exp 1 := by
  rw [bernProb_forall_mem_false]
  simp only [sub_sub_cancel, Finset.prod_const]
  rw [← Real.exp_natCast_mul]
  have h1 : (#A : ℝ) * T⁻¹ ≤ Real.exp ((#A : ℝ) * T⁻¹ - 1) := by
    linarith [Real.add_one_le_exp ((#A : ℝ) * T⁻¹ - 1)]
  calc Real.exp ((#A : ℝ) * -T⁻¹) * (#A : ℝ)
      = T * (Real.exp ((#A : ℝ) * -T⁻¹) * ((#A : ℝ) * T⁻¹)) := by field_simp
    _ ≤ T * (Real.exp ((#A : ℝ) * -T⁻¹) * Real.exp ((#A : ℝ) * T⁻¹ - 1)) := by gcongr
    _ = T / Real.exp 1 := by
        rw [← Real.exp_add, show (#A : ℝ) * -T⁻¹ + ((#A : ℝ) * T⁻¹ - 1) = -1 by ring, Real.exp_neg,
          div_eq_mul_inv]

/-! ### Union bounds -/

/-- **Union bound for sets of bits**: if all bits have the bias `p`, then the probability that all
bits of one of the sets `J k` with `c` elements are on is at most the number of these sets times
`p ^ c`. -/
theorem bernProb_exists_forall_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {κ : Type*} (s : Finset κ)
    (J : κ → Finset ι) {c : ℕ} (hJ : ∀ k ∈ s, #(J k) = c) :
    bernProb (fun _ : ι => p) {x | ∃ k ∈ s, ∀ i ∈ J k, x i = true} ≤ #s * p ^ c := by
  have h : {x : ι → Bool | ∃ k ∈ s, ∀ i ∈ J k, x i = true} =
      ⋃ k ∈ s, {x | ∀ i ∈ J k, x i = true} := by ext; simp
  rw [h]
  refine (bernProb_biUnion_le (fun _ => hp) s _).trans (le_of_eq ?_)
  rw [sum_congr rfl fun k hk => by rw [bernProb_forall_mem, prod_const, hJ k hk], sum_const,
    nsmul_eq_mul]

/-- If all bits have the bias `p`, then at least `m` bits are on with probability at most
`(#ι choose m) p ^ m`. -/
theorem bernProb_le_card_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) :
    bernProb (fun _ : ι => p) {x | m ≤ #{i | x i = true}} ≤ (Fintype.card ι).choose m * p ^ m := by
  rw [← card_univ, ← card_powersetCard]
  refine le_trans (bernProb_mono (fun _ => hp) fun x hx => ?_)
    (bernProb_exists_forall_le hp (powersetCard m univ) id fun J hJ => (mem_powersetCard.1 hJ).2)
  obtain ⟨J, hJ, hJm⟩ := exists_subset_card_eq (Set.mem_ofPred_eq ▸ hx)
  exact ⟨J, mem_powersetCard.2 ⟨subset_univ J, hJm⟩, fun i hi => (mem_filter.1 (hJ hi)).2⟩

end BernoulliCube
