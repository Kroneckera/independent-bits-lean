/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Defs

/-!
# Weights and pointwise inequalities for the tie variance

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`reportWeight s a u` is the probability of two prescribed signs among three independent uniform
names: that of the two opponents of a port, and that of the port against the first of them. Its
values are polynomials in `s`.

The other statements are inequalities between real numbers, the values of the fields at one point.
`extreme_le_reports` splits the event that a port lies strictly below, or strictly above, both of
its opponents by the reports; `mul_max_sq_le` is the order of the averaged ranks.
-/

@[expose] public section

open PosetLaws.Tools (rankSign IsRanking orderWeight₃ orderWeight₃_of_card_one
  orderWeight₃_of_card_two orderWeight₃_of_card_three)
open Finset

namespace Percolation.SiteRegister

/-! ### Weights of the weak orders of three names -/

/-- The probability that the names `1`, `2` have the sign `a` and the names `0`, `1` the sign
`u`. -/
noncomputable def reportWeight (s : ℝ) (a u : Fin 3) : ℝ :=
  ∑ o ∈ univ.filter (fun o => IsRanking o ∧ rankSign (o 1) (o 2) = a ∧ rankSign (o 0) (o 1) = u),
    orderWeight₃ s o

/-- The two strict signs. -/
theorem eq_zero_or_eq_two : ∀ {ε : Fin 3}, ε ≠ 1 → ε = 0 ∨ ε = 2 := by decide

/-- Signs that determine the order. -/
private theorem reportWeight_eq {a u : Fin 3} (o : Fin 3 → Fin 3) (h : univ.filter (fun o =>
    IsRanking o ∧ rankSign (o 1) (o 2) = a ∧ rankSign (o 0) (o 1) = u) = {o}) (s : ℝ) :
    reportWeight s a u = orderWeight₃ s o := by
  rw [reportWeight, h, sum_singleton]

/-- All three names agree with probability `s ^ 2`. -/
theorem reportWeight_tie (s : ℝ) : reportWeight s 1 1 = s ^ 2 := by
  rw [reportWeight_eq ![0, 0, 0] (by decide), orderWeight₃_of_card_one (by decide)]

/-- The names `1`, `2` agree, and the name `0` is strictly lower or strictly higher. -/
theorem reportWeight_tie_strict (s : ℝ) {ε : Fin 3} (hε : ε ≠ 1) :
    reportWeight s 1 ε = s * (1 - s) / 2 := by
  obtain rfl | rfl := eq_zero_or_eq_two hε
  · rw [reportWeight_eq ![0, 1, 1] (by decide), orderWeight₃_of_card_two (by decide)]
  · rw [reportWeight_eq ![1, 0, 0] (by decide), orderWeight₃_of_card_two (by decide)]

/-- The names are strictly ordered, with the name `1` in the middle. -/
theorem reportWeight_strict (s : ℝ) {ε : Fin 3} (hε : ε ≠ 1) :
    reportWeight s ε ε = (1 - s) * (1 - 2 * s) / 6 := by
  obtain rfl | rfl := eq_zero_or_eq_two hε
  · rw [reportWeight_eq ![0, 1, 2] (by decide), orderWeight₃_of_card_three (by decide)]
  · rw [reportWeight_eq ![2, 1, 0] (by decide), orderWeight₃_of_card_three (by decide)]

/-! ### Pointwise inequalities -/

/-- A matching bit `m` against a collapsed group: `S` is the sum of the matching bits, `Φ` the
collapse of one of the two groups and `φ`, `φ'` the collapses of the groups. -/
theorem matching_mul_collapse_le {m S Φ φ φ' : ℝ} (hm : m ≤ S)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hφ' : φ' ∈ Set.Icc (0 : ℝ) 1) :
    m * φ ≤ |S - (1 - Φ)| + |Φ - (1 - (1 - φ) * (1 - φ'))| + φ * (1 - φ) := by
  have h₁ : m ≤ |S - (1 - Φ)| + |Φ - (1 - (1 - φ) * (1 - φ'))| + (1 - φ) := by
    linarith [le_abs_self (S - (1 - Φ)), neg_abs_le (Φ - (1 - (1 - φ) * (1 - φ'))),
      mul_nonneg (sub_nonneg.2 hφ.2) hφ'.1]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hφ.1
  have h₃ := mul_le_of_le_one_right (add_nonneg (abs_nonneg (S - (1 - Φ)))
    (abs_nonneg (Φ - (1 - (1 - φ) * (1 - φ'))))) hφ.2
  linarith

/-- One extreme of three names, split by the reports: `D` are the signs of the opponents, `U`, `V`
the averages against them, `ε` the strict sign of the extreme and `f` the other strict sign. -/
theorem extreme_le_reports {U V D : Fin 3 → ℝ} {ε f : Fin 3} {Φ : ℝ}
    (hsum : ∀ h : Fin 3 → ℝ, ∑ a, h a = h ε + h 1 + h f) (hU : ∀ a, U a ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ a, V a ∈ Set.Icc (0 : ℝ) 1) (hD : ∀ a, 0 ≤ D a) (hΦ : 0 ≤ Φ) :
    D ε * U ε + D 1 * U ε + D f * V ε - U ε * V ε ≤
      D ε * U ε * V 1 + D ε * U ε * V f + D f * U 1 * V ε + D f * U f * V ε + D 1 * U ε * V f +
        D 1 * U ε * V 1 + (|∑ a, D a - (1 - Φ)| + D ε * |∑ a, V a - 1| + D 1 * |∑ a, V a - 1| +
          D f * |∑ a, U a - 1|) := by
  have hUV := unitInterval.mul_mem (hU ε) (hV ε)
  have h₁ : U ε * V ε * (∑ a, D a - 1) ≤ |∑ a, D a - (1 - Φ)| :=
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∑ a, D a - (1 - Φ))]) hUV.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hUV.2)
  have h₂ : ∀ {d w S : ℝ}, 0 ≤ d → w ∈ Set.Icc (0 : ℝ) 1 → d * w * (1 - S) ≤ d * |S - 1| :=
    fun {d w S} hd hw => by
      rw [mul_assoc, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hw.1).trans
        (mul_le_of_le_one_left (abs_nonneg _) hw.2)) hd
  have h₃ := h₂ (S := ∑ a, V a) (hD ε) (hU ε)
  have h₄ := h₂ (S := ∑ a, V a) (hD 1) (hU ε)
  have h₅ := h₂ (S := ∑ a, U a) (hD f) (hV ε)
  have e₁ : D ε * U ε + D 1 * U ε + D f * V ε - U ε * V ε =
      D ε * U ε * V 1 + D ε * U ε * V f + D f * U 1 * V ε + D f * U f * V ε + D 1 * U ε * V f +
        D 1 * U ε * V 1 + (U ε * V ε * (∑ a, D a - 1) + D ε * U ε * (1 - ∑ a, V a) +
          D 1 * U ε * (1 - ∑ a, V a) + D f * V ε * (1 - ∑ a, U a)) := by
    simp only [hsum]
    ring
  linarith

/-- The order of the ranks at one point, with the positive part `P` of `X = u₀ + u₁ - v₀`: the
averages `u`, `v` are replaced by the bits `β`, `γ`. -/
theorem mul_max_sq_le {m u₀ u₁ v₀ γ₀ : ℝ} {β : Fin 3 → ℝ} (hm : 0 ≤ m) (hu₀ : u₀ ≤ 1)
    (hu₁ : u₁ ≤ 1) (hv₀ : 0 ≤ v₀) (hβ : ∀ a, β a ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ₀ ∈ Set.Icc (0 : ℝ) 1) :
    m * max (u₀ + u₁ - v₀) 0 ^ 2 ≤
      2 * (m * β 0 * (1 - γ₀) + m * β 1 * (1 - γ₀) + m * |∑ a, β a - 1|) -
        2 * ((β 0 - u₀) * (m * (max (u₀ + u₁ - v₀) 0 / 2)) +
          (β 1 - u₁) * (m * (max (u₀ + u₁ - v₀) 0 / 2)) -
          (γ₀ - v₀) * (m * (max (u₀ + u₁ - v₀) 0 / 2))) := by
  have hP0 : 0 ≤ max (u₀ + u₁ - v₀) 0 := le_max_right _ _
  have hP2 : max (u₀ + u₁ - v₀) 0 ≤ 2 := max_le (by linarith) zero_le_two
  have hPP : max (u₀ + u₁ - v₀) 0 ^ 2 = max (u₀ + u₁ - v₀) 0 * (u₀ + u₁ - v₀) := by
    rcases max_choice (u₀ + u₁ - v₀) 0 with h | h <;> rw [h] <;> ring
  rw [hPP]
  generalize max (u₀ + u₁ - v₀) 0 = P at *
  have hZ := abs_nonneg (∑ a, β a - 1)
  have h₁ : β 0 + β 1 - 1 ≤ |∑ a, β a - 1| := by
    refine le_trans ?_ (le_abs_self _)
    rw [Fin.sum_univ_three]
    linarith [(hβ 2).1]
  have h₂ : β 0 + β 1 - γ₀ ≤ (β 0 + β 1) * (1 - γ₀) + |∑ a, β a - 1| := by
    linarith [mul_le_mul_of_nonneg_left h₁ hγ.1, mul_le_of_le_one_left hZ hγ.2]
  have h₃ : 0 ≤ (β 0 + β 1) * (1 - γ₀) + |∑ a, β a - 1| :=
    add_nonneg (mul_nonneg (add_nonneg (hβ 0).1 (hβ 1).1) (sub_nonneg.2 hγ.2)) hZ
  linarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hm hP0),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 hm) h₃]

end Percolation.SiteRegister
