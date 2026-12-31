/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Analysis.NearInteger
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Rounding the number of classes

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The real steps at the end of the count of the classes. If the masses `c k` of the classes are close
to `0` or to `H` and add up to `H / s`, then `1 / s` is close to the number of classes with mass
(`exists_nat_abs_inv_sub_le`). The other lemmas collect the errors for an error `e ≤ q ^ 3` of the
fields and bins of a width of the order `q ≤ s / 24`: the relations hold up to `25000 q / s`
(`relation_error_le`), the sum of the masses up to `900 q / s ^ 2` (`sum_error_le`), and the number
of classes up to `10 ^ 7 q / s ^ 314`. For larger `q` the integer `1` is close enough
(`exists_pos_nat_of_exists_nat`).
-/

@[expose] public section

open Finset

namespace Percolation.SiteRegister

/-- **Rounding.** If nonnegative numbers `c k`, `k < M`, are each close to `0` or to `H`, in the
form `c k * |c k - H| ≤ η`, and add up to `H / s` up to `η'`, then `1 / s` is close to a natural
number, the number of the `c k` that are not close to `0`. -/
theorem exists_nat_abs_inv_sub_le {s H η η' : ℝ} {M : ℕ} (hH : 0 < H) {c : ℕ → ℝ}
    (hc : ∀ k < M, 0 ≤ c k) (hη : ∀ k < M, c k * |c k - H| ≤ η)
    (hsum : |∑ k ∈ range M, c k - H / s| ≤ η') :
    ∃ N : ℕ, |s⁻¹ - N| ≤ (M * (2 * η / H) + η') / H := by
  obtain ⟨N, hN⟩ := PosetLaws.Tools.exists_nat_abs_sum_sub_le (range M) (a := c) (s := H)
    (η := 2 * η / H) fun k hk => by
      have hk := mem_range.1 hk
      rw [abs_of_nonneg (hc k hk)]
      exact PosetLaws.Tools.le_or_abs_sub_le_of_mul_abs_sub_le hH (hc k hk) (hη k hk)
  rw [card_range] at hN
  refine ⟨N, (le_div_iff₀ hH).2 ?_⟩
  rw [← abs_of_pos hH, ← abs_mul, abs_of_pos hH, show (s⁻¹ - N) * H = H / s - N * H by ring]
  rw [abs_le] at hN hsum ⊢
  constructor <;> linarith

section Errors

variable {s q e δ ζ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : 0 < q) (hqs : q ≤ s / 24)
  (he : e ≤ q ^ 3) (hδ : q / 2 ≤ δ) (hζ : ζ ≤ 24 * (q / s))
include hs hs1 hq hqs he hδ hζ

/-- The mass at which the labels of a class disagree on the clique. -/
private theorem agreement_error_le : ζ + 4 * (e / s) + 4 * (e / δ) ≤ 25 * (q / s) := by
  have hδ0 : 0 < δ := (half_pos hq).trans_le hδ
  have h₁ : e / s ≤ q / s / 24 ^ 2 := by
    calc e / s ≤ q ^ 3 / s := by gcongr
      _ = q / s * q ^ 2 := by ring
      _ ≤ q / s * (1 / 24) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h₂ : e / δ ≤ q / s / 12 := by
    calc e / δ ≤ q ^ 3 / (q / 2) := by gcongr
      _ = q * (2 * q) := by field_simp
      _ ≤ q / s * (2 * (1 / 24)) := by
        gcongr
        · exact le_div_self hq.le hs hs1
        · linarith
      _ = _ := by ring
  linarith [div_nonneg hq.le hs.le]

/-- The errors of the relations between the masses of a class, for labels with the Lipschitz
constant `8 / δ`. -/
theorem relation_error_le :
    67 * ((13 + 8 / δ) ^ 2 * e) + 28 * (e / s) + 6 * e + 3600 * ((1 + 2 * (8 / δ)) * e) +
        (ζ + 4 * (e / s) + 4 * (e / δ)) ≤ 25000 * (q / s) := by
  have hδ0 : 0 < δ := (half_pos hq).trans_le hδ
  have hq1 : q ≤ 1 / 24 := by linarith
  have hqs' : q ≤ q / s := le_div_self hq.le hs hs1
  have hL : 8 / δ * q ≤ 16 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]
    linarith
  have h₁ : (13 + 8 / δ) ^ 2 * e ≤ 17 ^ 2 * q := by
    calc (13 + 8 / δ) ^ 2 * e ≤ (13 + 8 / δ) ^ 2 * q ^ 3 := by gcongr
      _ = (13 * q + 8 / δ * q) ^ 2 * q := by ring
      _ ≤ 17 ^ 2 * q := by gcongr; linarith
  have h₂ : (1 + 2 * (8 / δ)) * e ≤ 33 * (q / 24) := by
    calc (1 + 2 * (8 / δ)) * e ≤ (1 + 2 * (8 / δ)) * q ^ 3 := by gcongr
      _ = (q + 2 * (8 / δ * q)) * (q * q) := by ring
      _ ≤ 33 * (q * (1 / 24)) := by gcongr; linarith
      _ = _ := by ring
  have h₃ : e ≤ q := he.trans (pow_le_of_le_one hq.le (by linarith) three_ne_zero)
  have h₄ : e / s ≤ q / s := by gcongr
  linarith [agreement_error_le hs hs1 hq hqs he hδ hζ]

/-- The errors of the sum of the masses of the classes. -/
theorem sum_error_le :
    3601 * e + 4 * (e / s) + 32 / s * (ζ + 4 * (e / s) + 4 * (e / δ)) ≤ 900 * (q / s ^ 2) := by
  have h₁ : e ≤ q / s ^ 2 / 24 ^ 2 := by
    calc e ≤ q ^ 3 := he
      _ = q * q ^ 2 := by ring
      _ ≤ q / s ^ 2 * (1 / 24) ^ 2 := by
        gcongr
        · exact le_div_self hq.le (pow_pos hs 2) (pow_le_one₀ hs.le hs1)
        · linarith
      _ = _ := by ring
  have h₂ : e / s ≤ q / s ^ 2 := by
    calc e / s ≤ q * s / s ^ 2 := by
          rw [show q * s / s ^ 2 = q / s by field_simp]
          gcongr
          exact he.trans (pow_le_of_le_one hq.le (by linarith) three_ne_zero)
      _ ≤ q / s ^ 2 := by gcongr; exact mul_le_of_le_one_right hq.le hs1
  have h₃ := mul_le_mul_of_nonneg_left (agreement_error_le hs hs1 hq hqs he hδ hζ)
    (by positivity : 0 ≤ 32 / s)
  linarith [show 32 / s * (25 * (q / s)) = 800 * (q / s ^ 2) by ring,
    show 0 ≤ q / s ^ 2 by positivity]

end Errors

/-- The error of the rounding: the masses are of the order `s ^ 156`. -/
theorem rounding_error_le {s q m : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : 0 ≤ q) (hm : m ≤ 32 / s) :
    (m * (2 * (5 * (25000 * (q / s))) / s ^ 156) + 900 * (q / s ^ 2)) / s ^ 156 ≤
      10 ^ 7 * (q * s⁻¹ ^ 314) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u⁻¹ := ⟨s⁻¹, (inv_inv s).symm⟩
  have hu : 0 < u := inv_pos.1 hs
  have hu1 : 1 ≤ u := (inv_le_one₀ hu).1 hs1
  simp only [inv_pow, div_inv_eq_mul, inv_inv] at hm ⊢
  calc (m * (2 * (5 * (25000 * (q * u))) * u ^ 156) + 900 * (q * u ^ 2)) * u ^ 156
      ≤ (32 * u * (2 * (5 * (25000 * (q * u))) * u ^ 156) + 900 * (q * u ^ 158)) * u ^ 156 := by
        gcongr
        norm_num
    _ = 8000900 * (q * u ^ 314) := by ring
    _ ≤ 10 ^ 7 * (q * u ^ 314) := by gcongr; norm_num

/-- From a natural number to a positive one, for all `s` and `q`: if there is no class with mass,
or if `s` is smaller than `24 q`, then `1` is close enough to `1 / s`. -/
theorem exists_pos_nat_of_exists_nat {s q : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : 0 < q)
    (h : q ≤ s / 24 → ∃ N : ℕ, |s⁻¹ - N| ≤ 10 ^ 7 * (q * s⁻¹ ^ 314)) :
    ∃ k : ℕ, 0 < k ∧ |s⁻¹ - k| ≤ 10 ^ 7 * (q * s⁻¹ ^ 314) := by
  have hu : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  have hone : |s⁻¹ - (1 : ℕ)| ≤ s⁻¹ := by
    rw [Nat.cast_one, abs_of_nonneg (sub_nonneg.2 hu)]
    linarith
  by_cases hqs : q ≤ s / 24
  · obtain ⟨N, hN⟩ := h hqs
    rcases N.eq_zero_or_pos with rfl | hN0
    · rw [Nat.cast_zero, sub_zero, abs_of_pos (inv_pos.2 hs)] at hN
      exact ⟨1, one_pos, hone.trans hN⟩
    · exact ⟨N, hN0, hN⟩
  · refine ⟨1, one_pos, hone.trans ?_⟩
    have h₁ : 1 ≤ 24 * (q * s⁻¹) := by
      rw [← div_eq_mul_inv, ← mul_div_assoc, one_le_div hs]
      linarith [not_le.1 hqs]
    calc s⁻¹ ≤ 24 * (q * s⁻¹) * s⁻¹ := le_mul_of_one_le_left (inv_nonneg.2 hs.le) h₁
      _ = 24 * (q * s⁻¹ ^ 2) := by ring
      _ ≤ 10 ^ 7 * (q * s⁻¹ ^ 314) := by
        gcongr
        · norm_num
        · norm_num

end Percolation.SiteRegister
