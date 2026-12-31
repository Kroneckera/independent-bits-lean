/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import PosetLaws.Laws.Reading
public import PosetLaws.M3.Main
public import PosetLaws.Mk.Dual

/-!
# Three increasing events of independent bits

Statement in words (`bernProb_inter_mul_le_sq`): let `A₁, A₂, A₃` be increasing events of
independent bits. If it is at least as likely that all three occur as that at most one occurs,
then `P(A₁ ∩ A₂) P(A₁ ∩ A₃) P(A₂ ∩ A₃) ≤ P(A₁ ∩ A₂ ∩ A₃)²`. The same holds for three decreasing
events (`bernProb_inter_mul_le_sq_of_isLowerSet`). For independent events there is equality.

The proof is the theorem on five values for the map to the star `M₃` that takes the value `⊥` if
at most one event occurs, `⊤` if all occur, and color `r` if exactly the two events other than
`r` occur (`pairMap`): the hypothesis says that the top is the heavier pole.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on five values.
-/

@[expose] public section

namespace PosetLaws.M3

open Finset BernoulliCube PosetLaws.Laws

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {A₁ A₂ A₃ : Set (ι → Bool)}

open Classical in
/-- The map to `M₃` that records which two of three events occur: `⊥` if at most one occurs, `⊤`
if all three do, and the color of the missing event if exactly two do. -/
noncomputable def pairMap (A₁ A₂ A₃ : Set (ι → Bool)) (x : ι → Bool) : Mk 3 :=
  if x ∈ A₁ ∩ A₂ ∩ A₃ then .top
  else if x ∈ A₂ ∩ A₃ then .atom 0
  else if x ∈ A₁ ∩ A₃ then .atom 1
  else if x ∈ A₁ ∩ A₂ then .atom 2
  else .bot

omit [Fintype ι] [DecidableEq ι] in
/-- For increasing events the map is increasing. -/
theorem monotone_pairMap (h₁ : IsUpperSet A₁) (h₂ : IsUpperSet A₂) (h₃ : IsUpperSet A₃) :
    Monotone (pairMap A₁ A₂ A₃) := fun x y hxy => by
  have h₁ := @h₁ x y hxy
  have h₂ := @h₂ x y hxy
  have h₃ := @h₃ x y hxy
  by_cases hx₁ : x ∈ A₁ <;> by_cases hx₂ : x ∈ A₂ <;> by_cases hx₃ : x ∈ A₃ <;>
    by_cases hy₁ : y ∈ A₁ <;> by_cases hy₂ : y ∈ A₂ <;> by_cases hy₃ : y ∈ A₃ <;>
    simp_all [pairMap, Mk.le_def]

/-- The masses of the law of `pairMap`. -/
theorem readingLaw_pairMap (p : ι → ℝ) (A₁ A₂ A₃ : Set (ι → Bool)) :
    readingLaw p (pairMap A₁ A₂ A₃) .top = bernProb p (A₁ ∩ A₂ ∩ A₃) ∧
    readingLaw p (pairMap A₁ A₂ A₃) .bot = bernProb p (A₁ ∩ A₂ ∪ A₁ ∩ A₃ ∪ A₂ ∩ A₃)ᶜ ∧
    readingLaw p (pairMap A₁ A₂ A₃) .top + readingLaw p (pairMap A₁ A₂ A₃) (.atom 0) =
      bernProb p (A₂ ∩ A₃) ∧
    readingLaw p (pairMap A₁ A₂ A₃) .top + readingLaw p (pairMap A₁ A₂ A₃) (.atom 1) =
      bernProb p (A₁ ∩ A₃) ∧
    readingLaw p (pairMap A₁ A₂ A₃) .top + readingLaw p (pairMap A₁ A₂ A₃) (.atom 2) =
      bernProb p (A₁ ∩ A₂) := by
  simp only [readingLaw, bernProb_def, ← bernExp_add]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine bernExp_congr p fun x => ?_ <;>
    by_cases h₁ : x ∈ A₁ <;> by_cases h₂ : x ∈ A₂ <;> by_cases h₃ : x ∈ A₃ <;>
    simp [pairMap, h₁, h₂, h₃]

/-- **Three increasing events.** If it is at least as likely that all three occur as that at most
one occurs, then `P(A₁ ∩ A₂) P(A₁ ∩ A₃) P(A₂ ∩ A₃) ≤ P(A₁ ∩ A₂ ∩ A₃)²`. -/
theorem bernProb_inter_mul_le_sq (hp : IsBias p) (h₁ : IsUpperSet A₁) (h₂ : IsUpperSet A₂)
    (h₃ : IsUpperSet A₃)
    (h : bernProb p (A₁ ∩ A₂ ∪ A₁ ∩ A₃ ∪ A₂ ∩ A₃)ᶜ ≤ bernProb p (A₁ ∩ A₂ ∩ A₃)) :
    bernProb p (A₁ ∩ A₂) * bernProb p (A₁ ∩ A₃) * bernProb p (A₂ ∩ A₃) ≤
      bernProb p (A₁ ∩ A₂ ∩ A₃) ^ 2 := by
  obtain ⟨ht, hb, h0, h1, h2⟩ := readingLaw_pairMap p A₁ A₂ A₃
  have key := (finiteImageLaws_three_subset
    (readingLaw_mem_finiteImageLaws hp (monotone_pairMap h₁ h₂ h₃))).2.2
  rw [max_eq_right (by rwa [ht, hb]), Fin.prod_univ_three, h0, h1, h2, ht,
    show 3 - 1 = 2 from rfl] at key
  linarith

/-- **Three decreasing events**: the same inequality, by exchanging heads and tails. -/
theorem bernProb_inter_mul_le_sq_of_isLowerSet (hp : IsBias p) (h₁ : IsLowerSet A₁)
    (h₂ : IsLowerSet A₂) (h₃ : IsLowerSet A₃)
    (h : bernProb p (A₁ ∩ A₂ ∪ A₁ ∩ A₃ ∪ A₂ ∩ A₃)ᶜ ≤ bernProb p (A₁ ∩ A₂ ∩ A₃)) :
    bernProb p (A₁ ∩ A₂) * bernProb p (A₁ ∩ A₃) * bernProb p (A₂ ∩ A₃) ≤
      bernProb p (A₁ ∩ A₂ ∩ A₃) ^ 2 := by
  -- `A* = {x | 1 - x ∈ A}` is increasing and has the same probability under the biases `1 - p`
  have hn : ∀ {A : Set (ι → Bool)}, IsLowerSet A →
      IsUpperSet {x : ι → Bool | (fun i => !x i) ∈ A} :=
    fun hA _ _ hxy hx => hA (fun i => compl_le_compl (hxy i)) hx
  have hE : ∀ A : Set (ι → Bool),
      bernProb (fun i => 1 - p i) {x | (fun i => !x i) ∈ A} = bernProb p A := fun A =>
    bernExp_one_sub_comp_not p (A.indicator 1)
  have := bernProb_inter_mul_le_sq (p := fun i => 1 - p i)
    hp.one_sub (hn h₁) (hn h₂) (hn h₃)
  simp only [← Set.ofPred_and, ← Set.ofPred_or, ← Set.mem_inter_iff, ← Set.mem_union, hE,
    Set.compl_ofPred, ← Set.mem_compl_iff] at this
  exact this h

end PosetLaws.M3
