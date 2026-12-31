/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.PinPattern.Basic

/-!
# Branches of a random restriction

Let `π` be a pin pattern, and let a rule `g` sort the coordinates into groups; it reads only the
lower word of the restriction (`PinPattern/Basic`). In the branch `j` the erased free coordinates of
the group `j` stay free, and all others are pinned to their fair values (`branchChild`).

* `bernExp_mul_bernExp_branchChild`: given a child, the fair word has its law.
* `sum_bernExp_branchChild`: summed over the branches, the laws of the children in which a given
  coordinate stays free are `τ` times the law of `π`.
* `bernExp_card_freeCoords_branchChild_le`: every branch keeps at most `τ m` free coordinates on
  average, where `m` is their number in `π`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : Type*} [DecidableEq β]

/-- The **child** of `π` in the branch `j`: the erased free coordinates that the rule `g` puts in
the group `j` at the lower word stay free, and every other coordinate is pinned to its fair
value. -/
def branchChild (π : ι → Option Bool) (g : (ι → Bool) → ι → β) (j : β) (r : ι ⊕ ι → Bool) :
    ι → Option Bool :=
  pinOff {e ∈ freeCoords π | r (.inl e) = true ∧ g (lowerWord π r) e = j} (fairWord π r)

/-- The free coordinates of a child. -/
theorem branchChild_eq_none_iff {π : ι → Option Bool} {g : (ι → Bool) → ι → β} {j : β}
    {r : ι ⊕ ι → Bool} {e : ι} :
    branchChild π g j r e = none ↔ π e = none ∧ r (.inl e) = true ∧ g (lowerWord π r) e = j := by
  simp [branchChild]

/-- The children refine `π`. -/
theorem refines_branchChild (π : ι → Option Bool) (g : (ι → Bool) → ι → β) (j : β)
    (r : ι ⊕ ι → Bool) : Refines (branchChild π g j r) π := fun e b h => by
  simp [branchChild, pinOff, fairWord, h]

/-- **Given a child, the fair word has its law**: for every function `Φ` of the child and of the
erased coordinates, `E[Φ E_{child} f] = E[Φ f(fair word)]`. -/
theorem bernExp_mul_bernExp_branchChild (π : ι → Option Bool) (τ : ℝ) (g : (ι → Bool) → ι → β)
    (j : β) {Φ : (ι ⊕ ι → Bool) → ℝ}
    (hΦ : ∀ r r', (∀ e, r (.inl e) = r' (.inl e)) → branchChild π g j r' = branchChild π g j r →
      Φ r' = Φ r) (f : (ι → Bool) → ℝ) :
    bernExp (eraseBias τ) (fun r => Φ r * bernExp (pinBias (branchChild π g j r)) f) =
      bernExp (eraseBias τ) fun r => Φ r * f (fairWord π r) := by
  refine bernExp_mul_bernExp_pinOff τ (fun r e he => ?_) (fun r r' hl hr => ?_) f
  · exact fillPins_of_eq_none (mem_freeCoords.1 (mem_filter.1 he).1) _
  · -- an erased coordinate is closed in the lower word, whatever its value
    have hlow : lowerWord π r' = lowerWord π r := funext fun e => by
      rcases hπ : π e with _ | b
      · by_cases he : r (.inl e) = true
        · simp [lowerWord, fillPins, hπ, he, ← hl]
        · have hr' := hr e fun h => he (mem_filter.1 h).2.1
          simp [lowerWord, fillPins, hπ, ← hl, hr']
      · simp [lowerWord, fillPins, hπ]
    have hK : ({e ∈ freeCoords π | r' (.inl e) = true ∧ g (lowerWord π r') e = j} : Finset ι) =
        {e ∈ freeCoords π | r (.inl e) = true ∧ g (lowerWord π r) e = j} := by
      simp only [hlow, hl]
    have hw : ∀ e ∉ ({e ∈ freeCoords π | r (.inl e) = true ∧ g (lowerWord π r) e = j} : Finset ι),
        fairWord π r' e = fairWord π r e := fun e he => by
      simp only [fairWord, fillPins, hr e he]
    refine ⟨hK, hw, hΦ r r' hl (funext fun e => ?_)⟩
    simp only [branchChild, pinOff, hK]
    split_ifs with he
    · rfl
    · rw [hw e he]

/-- **The mass of a branch**: if the group of `i` does not read `i`, then
`E[1{i free in the child j} f(fair word)] = τ E[1{g l i = j} f(l ⊔ y)]` in the monotone coupling of
the levels `u = (1 - τ) / 2` and `1/2`. -/
theorem bernExp_ite_branchChild (π : ι → Option Bool) {τ u : ℝ} (hτ : τ = 1 - 2 * u) (hu : u < 1)
    {g : (ι → Bool) → ι → β} {i : ι} (hi : π i = none)
    (hg : DependsOn (fun l => g l i) ({i}ᶜ : Set ι)) (f : (ι → Bool) → ℝ) (j : β) :
    bernExp (eraseBias τ) (fun r => (if branchChild π g j r i = none then 1 else 0) *
        f (fairWord π r)) =
      τ * bernExp (lowerBias π u) fun l => bernExp (thinBias π u) fun y =>
        (if g l i = j then 1 else 0) * f (l ⊔ y) := by
  rw [← bernExp_lowerWord_fairWord π hτ hu fun l ω => (if g l i = j then 1 else 0) * f ω,
    ← bernExp_ite_erased_mul τ i]
  · refine bernExp_congr _ fun r => ?_
    simp only [branchChild_eq_none_iff, hi, true_and, ite_and, ite_mul, one_mul, zero_mul]
  · intro r r' h
    have hne : ∀ e ∈ ({i}ᶜ : Set ι), r (.inl e) = r' (.inl e) := fun e he =>
      h _ (by simpa using he)
    have hl := hg (x := lowerWord π r) (y := lowerWord π r') fun e he => by
      simp only [lowerWord, fillPins, hne e he, h (.inr e) (by simp)]
    have hω : fairWord π r = fairWord π r' := funext fun e => by
      simp only [fairWord, fillPins, h (.inr e) (by simp)]
    simp only at hl
    simp only [hl, hω]

/-- **The children of all branches share the law of `π`**: for a free
coordinate `i` of `π` and every function `f`,
`∑ⱼ E[1{i free in the child j} E_{child j} f] = τ E_π f`. -/
theorem sum_bernExp_branchChild [Fintype β] (π : ι → Option Bool) (τ : ℝ) (g : (ι → Bool) → ι → β)
    {i : ι} (hi : π i = none) (f : (ι → Bool) → ℝ) :
    ∑ j, bernExp (eraseBias τ) (fun r => if branchChild π g j r i = none then
        bernExp (pinBias (branchChild π g j r)) f else 0) = τ * bernExp (pinBias π) f := by
  have h : ∀ j, bernExp (eraseBias τ) (fun r => if branchChild π g j r i = none then
      bernExp (pinBias (branchChild π g j r)) f else 0) =
        bernExp (eraseBias τ) fun r => (if branchChild π g j r i = none then 1 else 0) *
          f (fairWord π r) := fun j => by
    rw [← bernExp_mul_bernExp_branchChild π τ g j
      (Φ := fun r => if branchChild π g j r i = none then 1 else 0) (fun r r' _ h => by rw [h]) f]
    simp only [ite_mul, one_mul, zero_mul]
  simp only [h, ← bernExp_finset_sum]
  rw [← bernExp_fairWord π τ f, ← bernExp_ite_erased_mul τ i fun r r' h => by
    refine congrArg f (funext fun e => ?_)
    simp only [fairWord, fillPins, h (.inr e) (by simp)]]
  refine bernExp_congr _ fun r => ?_
  simp only [branchChild_eq_none_iff, hi, true_and, ← sum_mul, ite_and]
  split_ifs <;> simp

/-- **The free coordinates of a branch**: a coordinate stays free in the branch `j` with `τ` times
the probability that the rule puts it into the group `j` at the lower word. -/
theorem bernExp_card_freeCoords_branchChild (π : ι → Option Bool) {τ u : ℝ} (hτ : τ = 1 - 2 * u)
    (hu : u < 1) {g : (ι → Bool) → ι → β}
    (hg : ∀ i ∈ freeCoords π, DependsOn (fun l => g l i) ({i}ᶜ : Set ι)) (j : β) :
    bernExp (eraseBias τ) (fun r => (#(freeCoords (branchChild π g j r)) : ℝ)) =
      τ * ∑ i ∈ freeCoords π, bernProb (lowerBias π u) {l | g l i = j} := by
  have hcard : ∀ r, (#(freeCoords (branchChild π g j r)) : ℝ) =
      ∑ i ∈ freeCoords π, (if branchChild π g j r i = none then 1 else 0) * 1 := fun r => by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (refines_branchChild π g j r).sum_freeCoords fun _ => (1 : ℝ)
  simp only [hcard, bernExp_finset_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [bernExp_ite_branchChild π hτ hu (mem_freeCoords.1 hi) (hg i hi) (fun _ => 1) j]
  simp only [mul_one, bernExp_const, bernExp_ite_one]

/-- Every branch keeps at most `τ m` free coordinates on average. -/
theorem bernExp_card_freeCoords_branchChild_le (π : ι → Option Bool) {τ u : ℝ} (hτ : τ = 1 - 2 * u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) {g : (ι → Bool) → ι → β}
    (hg : ∀ i ∈ freeCoords π, DependsOn (fun l => g l i) ({i}ᶜ : Set ι)) (j : β) :
    bernExp (eraseBias τ) (fun r => (#(freeCoords (branchChild π g j r)) : ℝ)) ≤
      τ * #(freeCoords π) := by
  rw [bernExp_card_freeCoords_branchChild π hτ (by linarith) hg]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc ∑ i ∈ freeCoords π, bernProb (lowerBias π u) {l | g l i = j}
      ≤ ∑ _i ∈ freeCoords π, (1 : ℝ) :=
        sum_le_sum fun i _ => bernProb_le_one (isBias_lowerBias π hu0 (by linarith)) _
    _ = #(freeCoords π) := by simp

end BernoulliCube
