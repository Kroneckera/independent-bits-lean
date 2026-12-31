/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Sahi.Covered

/-!
# Sahi's inequality if one of the eight patterns does not occur

Statement in words (`sahiThree_indicator_nonneg_of_pattern`): let `A₀, A₁, A₂` be increasing events
of independent bits, any biases in `[0, 1]`. If one of the eight patterns "which of the three
events occur" has probability zero, then `E₃(A₀, A₁, A₂) ≥ 0`. So in a counterexample to Sahi's
inequality all eight patterns have positive probability.

For biases in `(0, 1)` a pattern of probability zero is empty. If no point lies outside of all three
events, one of them is everything; if no point lies in all three, one of them is empty; if no point
lies in exactly two events `Aⱼ, Aₖ`, then `Aⱼ ∩ Aₖ` is the intersection of all three, and
`sahiThree_indicator_nonneg_of_inter` applies; if no point lies in exactly one event `Aᵢ`, then `Aᵢ`
is covered by the other two, and this is the main case,
`sahiThree_indicator_nonneg_of_subset_union`.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {A B C : Set (ι → Bool)}

/-- If the intersection of two of three increasing events lies in the third one, then Sahi's
inequality holds. -/
theorem sahiThree_indicator_nonneg_of_inter_subset (hp : IsBias p) (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hC : IsUpperSet C) (h : A ∩ B ⊆ C) :
    0 ≤ sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  refine sahiThree_indicator_nonneg_of_inter (isAssociated_bernWeight hp) (bernWeight_nonneg hp)
    (sum_bernWeight p) hA hB hC ?_
  change bernProb p (A ∩ B) * bernProb p (A ∩ C) * bernProb p (B ∩ C) ≤
    bernProb p (A ∩ B ∩ C) ^ 2
  have h1 := bernProb_mul_le_bernProb_inter hp (hA.inter hC) (hB.inter hC)
  have h2 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by rw [← Set.inter_inter_distrib_right]
  rw [h2] at h1
  rw [Set.inter_eq_left.2 h] at h1 ⊢
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left h1 (bernProb_nonneg hp _)

/-- The case of an empty pattern. -/
private theorem sahiThree_indicator_nonneg_of_empty (hp : IsBias p) (hA : IsUpperSet A)
    (hB : IsUpperSet B) (hC : IsUpperSet C) (s₀ s₁ s₂ : Bool)
    (h : ∀ x, ¬ ((x ∈ A ↔ s₀ = true) ∧ (x ∈ B ↔ s₁ = true) ∧ (x ∈ C ↔ s₂ = true))) :
    0 ≤ sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  have hsub : ∀ {A B C : Set (ι → Bool)}, IsUpperSet A → IsUpperSet B → IsUpperSet C → A ⊆ B →
      0 ≤ sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) :=
    fun hA hB hC h => sahiThree_indicator_nonneg_of_subset (isAssociated_bernWeight hp)
      (bernWeight_nonneg hp) (sum_bernWeight p) hA hB hC h
  cases s₀ <;> cases s₁ <;> cases s₂ <;>
    simp only [iff_true, iff_false, Bool.false_eq_true, not_and, not_not] at h
  · -- one event contains the word of zeros, so it is everything
    by_cases h0 : ⊥ ∈ A
    · rw [sahiThree_swap_left]
      exact hsub hB hA hC fun x _ => hA bot_le h0
    by_cases h1 : ⊥ ∈ B
    · exact hsub hA hB hC fun x _ => hB bot_le h1
    · rw [sahiThree_swap_right]
      exact hsub hA hC hB fun x _ => hC bot_le (h ⊥ h0 h1)
  · -- only `C` occurs
    rw [sahiThree_swap_right, sahiThree_swap_left]
    refine sahiThree_indicator_nonneg_of_subset_union hp hC hA hB fun x hx => ?_
    by_contra hx'
    exact h x (fun h0 => hx' (.inl h0)) (fun h1 => hx' (.inr h1)) hx
  · -- only `B` occurs
    rw [sahiThree_swap_left]
    refine sahiThree_indicator_nonneg_of_subset_union hp hB hA hC fun x hx => ?_
    by_contra hx'
    exact hx' (.inr (h x (fun h0 => hx' (.inl h0)) hx))
  · -- only `B` and `C` occur
    rw [sahiThree_swap_left, sahiThree_swap_right]
    refine sahiThree_indicator_nonneg_of_inter_subset hp hB hC hA fun x hx => ?_
    by_contra hx'
    exact h x hx' hx.1 hx.2
  · -- only `A` occurs
    refine sahiThree_indicator_nonneg_of_subset_union hp hA hB hC fun x hx => ?_
    by_contra hx'
    exact hx' (.inr (h x hx fun h1 => hx' (.inl h1)))
  · -- only `A` and `C` occur
    rw [sahiThree_swap_right]
    refine sahiThree_indicator_nonneg_of_inter_subset hp hA hC hB fun x hx => ?_
    by_contra hx'
    exact h x hx.1 hx' hx.2
  · -- only `A` and `B` occur
    exact sahiThree_indicator_nonneg_of_inter_subset hp hA hB hC fun x hx => h x hx.1 hx.2
  · -- one event does not contain the word of ones, so it is empty
    by_cases h0 : ⊤ ∈ A
    · by_cases h1 : ⊤ ∈ B
      · rw [sahiThree_swap_right, sahiThree_swap_left]
        exact hsub hC hA hB fun x hx => absurd (hC le_top hx) (h ⊤ h0 h1)
      · rw [sahiThree_swap_left]
        exact hsub hB hA hC fun x hx => absurd (hB le_top hx) h1
    · exact hsub hA hB hC fun x hx => absurd (hA le_top hx) h0

/-- **One of the eight patterns does not occur**: let `A 0, A 1, A 2` be increasing events of
independent bits, and let `s` be one of the eight patterns. If the probability that exactly the
events `A i` with `s i = true` occur is zero, then `E₃(A 0, A 1, A 2) ≥ 0`. -/
theorem sahiThree_indicator_nonneg_of_pattern (hp : IsBias p) {A : Fin 3 → Set (ι → Bool)}
    (hA : ∀ i, IsUpperSet (A i)) (s : Fin 3 → Bool)
    (h : bernProb p {x | ∀ i, x ∈ A i ↔ s i = true} = 0) :
    0 ≤ sahiThree (bernWeight p) ((A 0).indicator 1) ((A 1).indicator 1)
      ((A 2).indicator 1) := by
  -- pass to biases in `(0, 1)`, where the pattern is empty
  obtain ⟨q, hq, π, hπ⟩ := exists_fullSupport_isCubeExt hp
  have hind : ∀ S : Set (ι → Bool), S.indicator (1 : (ι → Bool) → ℝ) ∘ π =
      (π ⁻¹' S).indicator 1 := fun _ => rfl
  rw [← sahiThree_comp_of_isCubeExt hπ, hind, hind, hind]
  refine sahiThree_indicator_nonneg_of_empty hq.isBias ((hA 0).preimage hπ.1)
    ((hA 1).preimage hπ.1) ((hA 2).preimage hπ.1) (s 0) (s 1) (s 2) fun x hx => ?_
  have hmem : π x ∈ {x | ∀ i, x ∈ A i ↔ s i = true} := Fin.forall_fin_succ.2
    ⟨hx.1, Fin.forall_fin_two.2 hx.2⟩
  have h1 := eq_zero_of_bernExp_eq_zero hq
    (f := fun x => {x | ∀ i, x ∈ A i ↔ s i = true}.indicator 1 (π x))
    (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _) ((hπ.2 _).trans h) x
  rw [Set.indicator_of_mem hmem] at h1
  exact one_ne_zero h1

end PosetLaws.Sahi
