/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Probability.PushForward
public import PosetLaws.Mk.Basic
public import PosetLaws.Tools.Algebra.Sums

/-!
# Gladkov's quantity along an ordered mixture

The slack `H ν = ν(⊥) ν(⊤) - e₂(ν)` of a mass vector on the star `Mₖ` is a quadratic form
(`Mk.H_mixture`). Let `X ≤ X'` be two random points of the star, defined together, with the joint
law `μ` and the laws `ν`, `ν'`. The mass moves only upward: `bᵢ` from the bottom to the color `i`,
`tᵢ` from the color `i` to the top, `d` from the bottom to the top. Then
`H((1 - p) ν + p ν') = (1 - p) H(ν) + p H(ν') + p (1 - p) Q` with
`Q = d² + d ∑ (bᵢ + tᵢ) + ∑ bᵢ tᵢ + ∑_{i < h} (bᵢ bₕ + tᵢ tₕ)` (`Mk.H_mixture_eq_add_moveGain`).
All terms of `Q` are nonnegative (`Mk.moveGain_nonneg`), and `Q = 0` exactly if there is no direct
move from the bottom to the top, at most one color is reached from the bottom, at most one color
moves to the top, and these two colors are different (`Mk.moveGain_eq_zero_iff`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

open Finset BernoulliCube

namespace PosetLaws.Mk

variable {k : ℕ}

/-- Twice the second symmetric function of the masses of the colors. -/
theorem two_mul_e_two (ν : Mk k → ℝ) :
    2 * Mk.e 2 ν = (∑ i, ν (.atom i)) ^ 2 - ∑ i, ν (.atom i) ^ 2 := by
  rw [sq_sum_eq_add_two_mul_sum_powersetCard, Mk.e]
  ring

/-- The slack is a quadratic form: its values along a line form a quadratic polynomial. -/
theorem H_mixture (ν ν' : Mk k → ℝ) (p : ℝ) :
    Mk.H (fun v => (1 - p) * ν v + p * ν' v) =
      (1 - p) * Mk.H ν + p * Mk.H ν' -
        p * (1 - p) * Mk.H (fun v => ν' v - ν v) := by
  have h1 : ∑ i, ((1 - p) * ν (.atom i) + p * ν' (.atom i)) ^ 2 =
      (1 - p) * ∑ i, ν (.atom i) ^ 2 + p * ∑ i, ν' (.atom i) ^ 2 -
        p * (1 - p) * ∑ i, (ν' (.atom i) - ν (.atom i)) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, ((1 - p) * ν (.atom i) + p * ν' (.atom i)) =
      (1 - p) * ∑ i, ν (.atom i) + p * ∑ i, ν' (.atom i) := by
    simp only [mul_sum, ← sum_add_distrib]
  have e0 := two_mul_e_two fun v => (1 - p) * ν v + p * ν' v
  have e1 := two_mul_e_two ν
  have e2 := two_mul_e_two ν'
  have e3 := two_mul_e_two fun v => ν' v - ν v
  rw [h1, h2] at e0
  rw [sum_sub_distrib] at e3
  unfold Mk.H
  linear_combination (-1 / 2) * e0 + (1 - p) / 2 * e1 + p / 2 * e2 - p * (1 - p) / 2 * e3

/-! ### Upward moves -/

/-- The gain `Q = d² + d ∑ (bᵢ + tᵢ) + ∑ bᵢ tᵢ + ∑_{i < h} (bᵢ bₕ + tᵢ tₕ)` of the upward moves of a
joint law `μ` of two points of the star: `bᵢ = μ(⊥, i)`, `tᵢ = μ(i, ⊤)`, `d = μ(⊥, ⊤)`. -/
noncomputable def moveGain (μ : Mk k × Mk k → ℝ) : ℝ :=
  μ (.bot, .top) ^ 2 +
    μ (.bot, .top) * ∑ i, (μ (.bot, .atom i) + μ (.atom i, .top)) +
    ∑ i, μ (.bot, .atom i) * μ (.atom i, .top) +
    ∑ S ∈ (univ : Finset (Fin k)).powersetCard 2,
      (∏ i ∈ S, μ (.bot, .atom i) + ∏ i ∈ S, μ (.atom i, .top))

/-- The gain is nonnegative: all its terms are products of masses. -/
theorem moveGain_nonneg {μ : Mk k × Mk k → ℝ} (hμ : ∀ z, 0 ≤ μ z) :
    0 ≤ moveGain μ := by
  unfold moveGain
  have h1 : 0 ≤ ∑ i, (μ (.bot, .atom i) + μ (.atom i, .top)) :=
    sum_nonneg fun i _ => add_nonneg (hμ _) (hμ _)
  have h2 : 0 ≤ ∑ i, μ (.bot, .atom i) * μ (.atom i, .top) :=
    sum_nonneg fun i _ => mul_nonneg (hμ _) (hμ _)
  have h3 : 0 ≤ ∑ S ∈ (univ : Finset (Fin k)).powersetCard 2,
      (∏ i ∈ S, μ (.bot, .atom i) + ∏ i ∈ S, μ (.atom i, .top)) :=
    sum_nonneg fun S _ => add_nonneg (prod_nonneg fun _ _ => hμ _) (prod_nonneg fun _ _ => hμ _)
  have h4 := mul_nonneg (hμ (.bot, .top)) h1
  positivity

/-- The difference of the marginals of a joint law on ordered pairs, in terms of the moves. -/
theorem pushMass_snd_sub_fst {μ : Mk k × Mk k → ℝ}
    (hμ : ∀ x y, ¬x ≤ y → μ (x, y) = 0) :
    ∀ v, pushMass Prod.snd μ v - pushMass Prod.fst μ v =
      match v with
      | .bot => -(μ (.bot, .top) + ∑ i, μ (.bot, .atom i))
      | .atom i => μ (.bot, .atom i) - μ (.atom i, .top)
      | .top => μ (.bot, .top) + ∑ i, μ (.atom i, .top) := by
  have hf : ∀ v, pushMass Prod.fst μ v = ∑ y, μ (v, y) := fun v => by
    rw [pushMass_eq_sum_ite, Fintype.sum_prod_type, Fintype.sum_eq_single v]
    · simp
    · intro x hx
      simp [hx]
  have hs : ∀ v, pushMass Prod.snd μ v = ∑ x, μ (x, v) := fun v => by
    rw [pushMass_eq_sum_ite, Fintype.sum_prod_type]
    simp
  have h0 : ∀ i j : Fin k, i ≠ j → μ (.atom i, .atom j) = 0 := fun i j hij =>
    hμ _ _ fun h => hij ((Mk.atom_le_atom_iff i j).1 h)
  have h1 : ∀ i : Fin k, μ (.atom i, .bot) = 0 := fun i =>
    hμ _ _ fun h => by simp [le_bot_iff'] at h
  have h2 : ∀ i : Fin k, μ (.top, .atom i) = 0 := fun i =>
    hμ _ _ fun h => by simp [top_le_iff'] at h
  have h3 : μ (.top, .bot) = 0 := hμ _ _ fun h => by simp [le_bot_iff'] at h
  rintro (_ | i | _) <;> rw [hf, hs, sum_univ_mk, sum_univ_mk]
  · simp only [h1, h3, sum_const_zero]
    ring
  · rw [Fintype.sum_eq_single i fun j hj => h0 j i hj,
      Fintype.sum_eq_single i fun j hj => h0 i j hj.symm, h1, h2]
    ring
  · simp only [h2, h3, sum_const_zero]
    ring

/-- The slack of the difference of the marginals is minus the gain of the upward moves: the terms
`bᵢ tₕ` with `i ≠ h` cancel. -/
theorem H_snd_sub_fst {μ : Mk k × Mk k → ℝ} (hμ : ∀ x y, ¬x ≤ y → μ (x, y) = 0) :
    Mk.H (fun v => pushMass Prod.snd μ v - pushMass Prod.fst μ v) = -moveGain μ := by
  have h := pushMass_snd_sub_fst hμ
  have e1 := two_mul_e_two fun v => pushMass Prod.snd μ v - pushMass Prod.fst μ v
  have e2 := sq_sum_eq_add_two_mul_sum_powersetCard univ fun i => μ (.bot, .atom i)
  have e3 := sq_sum_eq_add_two_mul_sum_powersetCard univ fun i => μ (.atom i, .top)
  have e4 : ∑ i, (μ (.bot, .atom i) - μ (.atom i, .top)) ^ 2 = ∑ i, μ (.bot, .atom i) ^ 2 +
      ∑ i, μ (.atom i, .top) ^ 2 - 2 * ∑ i, μ (.bot, .atom i) * μ (.atom i, .top) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold Mk.H moveGain
  simp only [h, sum_sub_distrib, sum_add_distrib, e4] at e1 ⊢
  linear_combination (-1 / 2) * e1 - 1 / 2 * e2 - 1 / 2 * e3

/-- **Upward moves**: for two random points `X ≤ X'` of the star with the joint law `μ`,
`H((1 - p) ν + p ν') = (1 - p) H(ν) + p H(ν') + p (1 - p) Q`, where `ν`, `ν'` are the laws of `X`
and `X'` and `Q` is the gain of the upward moves. No sign and no normalization is needed. -/
theorem H_mixture_eq_add_moveGain {μ : Mk k × Mk k → ℝ}
    (hμ : ∀ x y, ¬x ≤ y → μ (x, y) = 0) (p : ℝ) :
    Mk.H (fun v => (1 - p) * pushMass Prod.fst μ v + p * pushMass Prod.snd μ v) =
      (1 - p) * Mk.H (pushMass Prod.fst μ) + p * Mk.H (pushMass Prod.snd μ) +
        p * (1 - p) * moveGain μ := by
  rw [H_mixture, H_snd_sub_fst hμ]
  ring

/-- The gain vanishes exactly if no mass moves directly from the bottom to the top, the bottom
moves to at most one color, at most one color moves to the top, and no color does both. -/
theorem moveGain_eq_zero_iff {μ : Mk k × Mk k → ℝ} (hμ : ∀ z, 0 ≤ μ z) :
    moveGain μ = 0 ↔ μ (.bot, .top) = 0 ∧
      (∀ i h, i ≠ h → μ (.bot, .atom i) = 0 ∨ μ (.bot, .atom h) = 0) ∧
      (∀ i h, i ≠ h → μ (.atom i, .top) = 0 ∨ μ (.atom h, .top) = 0) ∧
      ∀ i, μ (.bot, .atom i) = 0 ∨ μ (.atom i, .top) = 0 := by
  have h1 : 0 ≤ μ (.bot, .top) * ∑ i, (μ (.bot, .atom i) + μ (.atom i, .top)) :=
    mul_nonneg (hμ _) (sum_nonneg fun i _ => add_nonneg (hμ _) (hμ _))
  have h2 : ∀ i ∈ univ, 0 ≤ μ (.bot, .atom i) * μ (.atom i, .top) :=
    fun i _ => mul_nonneg (hμ _) (hμ _)
  have h3 : ∀ S ∈ (univ : Finset (Fin k)).powersetCard 2,
      0 ≤ ∏ i ∈ S, μ (.bot, .atom i) + ∏ i ∈ S, μ (.atom i, .top) :=
    fun S _ => add_nonneg (prod_nonneg fun _ _ => hμ _) (prod_nonneg fun _ _ => hμ _)
  have hs2 := sum_nonneg h2
  have hs3 := sum_nonneg h3
  constructor
  · intro h
    unfold moveGain at h
    have hd := sq_nonneg (μ (.bot, .top))
    have e2 := (sum_eq_zero_iff_of_nonneg h2).1 (by linarith)
    have e3 := (sum_eq_zero_iff_of_nonneg h3).1 (by linarith)
    have hpair : ∀ i h, i ≠ h → μ (.bot, .atom i) * μ (.bot, .atom h) +
        μ (.atom i, .top) * μ (.atom h, .top) = 0 := fun i h hih => by
      simpa only [prod_pair hih] using
        e3 {i, h} (mem_powersetCard.2 ⟨subset_univ _, card_pair hih⟩)
    refine ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), fun i h hih => mul_eq_zero.1 ?_,
      fun i h hih => mul_eq_zero.1 ?_, fun i => mul_eq_zero.1 (e2 i (mem_univ i))⟩ <;>
    linarith [hpair i h hih, mul_nonneg (hμ (.bot, .atom i)) (hμ (.bot, .atom h)),
      mul_nonneg (hμ (.atom i, .top)) (hμ (.atom h, .top))]
  · rintro ⟨hd, hb, ht, hbt⟩
    have e2 : ∑ i, μ (.bot, .atom i) * μ (.atom i, .top) = 0 :=
      sum_eq_zero fun i _ => mul_eq_zero.2 (hbt i)
    have e3 : ∑ S ∈ (univ : Finset (Fin k)).powersetCard 2,
        (∏ i ∈ S, μ (.bot, .atom i) + ∏ i ∈ S, μ (.atom i, .top)) = 0 :=
      sum_eq_zero fun S hS => by
        obtain ⟨i, h, hih, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
        rw [prod_pair hih, prod_pair hih, mul_eq_zero.2 (hb i h hih), mul_eq_zero.2 (ht i h hih),
          add_zero]
    rw [moveGain, hd, e2, e3]
    ring

end PosetLaws.Mk
