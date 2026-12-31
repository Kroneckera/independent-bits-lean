/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.RoundingTests
public import PosetLaws.Tools.Analysis.NearInteger

/-!
# The pair-tie bound (11)

Outline: GUIDE.md §6.7.

Statement in words: for a setup with small `t` and distinct types `i, j`, the projected chance
`a = Uᵢⱼ⁼` that `i` ties `j` satisfies `E_H[(a - s)²] = O(t^(1/8)/s)` and
`E_H|a - s| = O(t^(1/16)/s)`, uniformly in `s`.

Route: with `k` the third type and `b = Uₖⱼ⁼`, the tie variance bound (10) at the opponents
`j, k`, with the unique-tie event replaced by the tie flag (cost `O(t)` off single reports) and
the test estimate (8) averaging `k` against `(a - s)² = a² - 2sa + s²` (tests `a²`, `a`, `1`),
gives `E_H[b (a - s)²] = O(t^(1/4))`; interchanging `i, k` gives `E_H[a (b - s)²]`. Then
`s a |a - s| ≤ a |b - s| + b |a - s|` and `2c|x| ≤ x² + c²` with `c = t^(1/8)` give
`E_H[a |a - s|] = O(t^(1/8)/s)`, and `E_H[(a - s)²] ≤ E_H[a |a - s|] - s (E_H a - s)` with
`E_H a = s + O(√t)` by (8) and the singleton chance of a tie.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest.Round

open Finset PosetLaws.Tools PosetLaws.Tools.SoftBins Filter

/-- The conditional chance of the tie flag is `s + O(t)`. -/
theorem abs_EH_B_tie_sub_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    |σ.EH (σ.B i j 1) - σ.s| ≤ 2112 * σ.t := by
  refine abs_EH_rd_sub_singleExp_le.mono fun σ h i j hij => ?_
  have h1 : |σ.EH (σ.B i j 1) - singleExp σ.s (flag i j 1)| ≤ 2112 * σ.t :=
    h (flag i j 1) (abs_flag_le i j 1)
  rwa [singleExp_flag_tie σ.s hij] at h1

/-- The projected tie chance has conditional mean `s + O(√t)`, by (8) against the test one. -/
theorem abs_EH_U_tie_sub_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    |σ.EH (σ.U i j 1) - σ.s| ≤ 9648 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_tie_sub_le, abs_EH_B_sub_U_mul_test_le, eventually_t_le_one]
    with σ h₁ h₂ ht1 i j hij
  have hJ := h₂ i j 1 hij _ (isTest_one σ i)
  simp only [mul_one, σ.EH_sub] at hJ
  have b₁ := Tie.le_rpow σ.t_pos ht1 (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have hb := abs_le.1 (h₁ i j hij)
  have hd := abs_le.1 hJ
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The unique-tie event and the tie flag agree off non-singleton reports. -/
theorem abs_EH_uniq_sub_B_mul_le : ∀ᶠ σ in smallT, ∀ j k : Fin 3, j ≠ k →
    ∀ J : (Fin σ.n → Bool) → ℝ, (∀ x, |J x| ≤ 1) →
      |σ.EH (fun x => (σ.rd (uniq j k 1) x - σ.B k j 1 x) * J x)| ≤ 2112 * σ.t := by
  filter_upwards [EH_notSingle_le, eventually_E_H_pos] with σ hK hH j k hjk J hJ
  refine (σ.abs_EH_le _).trans ((σ.EH_mono fun x => ?_).trans hK)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hJ x)).trans (abs_uniq_sub_flag_le hjk (σ.f x))

/-- (8) averaging `k` against `(Uᵢⱼ⁼ - s)² = (Uᵢⱼ⁼)² - 2s Uᵢⱼ⁼ + s²`. -/
theorem abs_EH_B_sub_U_mul_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → |σ.EH (fun x => (σ.B k j 1 x - σ.U k j 1 x) * (σ.U i j 1 x - σ.s) ^ 2)| ≤
      22608 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_sub_U_mul_test_le, isTest_U_sq, isTest_U]
    with σ hK hsq hU i j k hij hik hjk
  set A := σ.EH (fun x => (σ.B k j 1 x - σ.U k j 1 x) * σ.U i j 1 x ^ 2)
  set B := σ.EH (fun x => (σ.B k j 1 x - σ.U k j 1 x) * σ.U i j 1 x)
  set C := σ.EH (fun x => (σ.B k j 1 x - σ.U k j 1 x) * 1)
  have hA : |A| ≤ 7536 * σ.t ^ ((1 : ℝ) / 2) := hK k j 1 hjk.symm _ (hsq i j k hij hik hjk 1)
  have hB : |B| ≤ 7536 * σ.t ^ ((1 : ℝ) / 2) := hK k j 1 hjk.symm _ (hU i j k hij hik hjk 1)
  have hC : |C| ≤ 7536 * σ.t ^ ((1 : ℝ) / 2) := hK k j 1 hjk.symm _ (isTest_one σ k)
  have e : σ.EH (fun x => (σ.B k j 1 x - σ.U k j 1 x) * (σ.U i j 1 x - σ.s) ^ 2) =
      A + -(2 * σ.s) * B + σ.s ^ 2 * C := by
    rw [← σ.EH_const_mul, ← σ.EH_const_mul, ← σ.EH_add, ← σ.EH_add]
    exact σ.EH_congr fun x => by ring
  have hs := σ.s_pos
  have h2s : 2 * σ.s ≤ 1 := by linarith [σ.s_lt]
  have hs2 : σ.s ^ 2 ≤ 1 := pow_le_one₀ hs.le (by linarith [σ.s_lt])
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * σ.s),
    abs_of_pos (by positivity : 0 < σ.s ^ 2)]
  linarith [mul_le_of_le_one_left (abs_nonneg B) h2s, mul_le_of_le_one_left (abs_nonneg C) hs2]

/-- The tie variance bound (10) with the tie flag and the projected tie chance of the opponent:
`E_H[Uₖⱼ⁼ (Uᵢⱼ⁼ - s)²] = O(t^(1/4))`. -/
theorem EH_U_tie_mul_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → σ.EH (fun x => σ.U k j 1 x * (σ.U i j 1 x - σ.s) ^ 2) ≤
      2 ^ 37 * σ.t ^ ((1 : ℝ) / 4) := by
  filter_upwards [EH_uniq_mul_U_sub_sq_le, abs_EH_uniq_sub_B_mul_le, abs_EH_B_sub_U_mul_sq_le,
    eventually_t_le_one] with σ h₁ h₂ h₃ ht1 i j k hij hik hjk
  have hJ : ∀ x, |(σ.U i j 1 x - σ.s) ^ 2| ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := σ.U_mem_Icc ht1 i j 1 x
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [σ.s_pos, σ.s_lt]
  have e : σ.EH (fun x => σ.U k j 1 x * (σ.U i j 1 x - σ.s) ^ 2) =
      σ.EH (fun x => σ.rd (uniq j k 1) x * (σ.U i j 1 x - σ.s) ^ 2) -
        σ.EH (fun x => (σ.rd (uniq j k 1) x - σ.B k j 1 x) * (σ.U i j 1 x - σ.s) ^ 2) -
        σ.EH (fun x => (σ.B k j 1 x - σ.U k j 1 x) * (σ.U i j 1 x - σ.s) ^ 2) := by
    rw [← σ.EH_sub, ← σ.EH_sub]
    exact σ.EH_congr fun x => by ring
  have b₂ := Tie.le_rpow σ.t_pos ht1 (show (1 : ℝ) / 4 ≤ 1 by norm_num)
  have b₀ := Real.rpow_nonneg σ.t_pos.le ((1 : ℝ) / 4)
  rw [e]
  linarith [h₁ i j k hij hik hjk, (abs_le.1 (h₂ j k hjk _ hJ)).1,
    (abs_le.1 (h₃ i j k hij hik hjk)).1,
    Real.rpow_le_rpow_of_exponent_ge σ.t_pos ht1 (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)]

/-- `E_H[a |a - s|] = O(t^(1/8)/s)` for `a = Uᵢⱼ⁼`, from both orientations of the opponent pair. -/
theorem EH_U_tie_mul_abs_sub_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    σ.EH (fun x => σ.U i j 1 x * |σ.U i j 1 x - σ.s|) ≤
      2 ^ 38 * σ.t ^ ((1 : ℝ) / 8) / σ.s := by
  filter_upwards [EH_U_tie_mul_sq_le, eventually_E_H_pos, eventually_t_le_one]
    with σ hK hH ht1 i j hij
  have hs0 := σ.s_pos
  have hs1 : σ.s ≤ 1 := by linarith [σ.s_lt]
  set c := σ.t ^ ((1 : ℝ) / 8)
  have hc : 0 < c := Real.rpow_pos_of_pos σ.t_pos _
  have hq : σ.t ^ ((1 : ℝ) / 4) = c ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul σ.t_pos.le]
    norm_num
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num)
  have h1 := hK i j k hij hki.symm hkj.symm
  have h2 := hK k j i hkj hki hij.symm
  rw [hq] at h1 h2
  -- pointwise: `2 c s a |a - s| ≤ b (a - s)² + a (b - s)² + 2 c²`
  have hpt : ∀ x, 2 * c * σ.s * (σ.U i j 1 x * |σ.U i j 1 x - σ.s|) ≤
      σ.U k j 1 x * (σ.U i j 1 x - σ.s) ^ 2 + σ.U i j 1 x * (σ.U k j 1 x - σ.s) ^ 2 +
        2 * c ^ 2 := fun x => by
    obtain ⟨ha0, ha1⟩ := σ.U_mem_Icc ht1 i j 1 x
    obtain ⟨hb0, hb1⟩ := σ.U_mem_Icc ht1 k j 1 x
    have m2 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq c |σ.U k j 1 x - σ.s|) ha0
    have m3 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq c |σ.U i j 1 x - σ.s|) hb0
    rw [sq_abs] at m2 m3
    linarith [mul_le_mul_of_nonneg_left (mul_mul_abs_sub_le hs0.le hs1 ha0 ha1 hb0)
      (by positivity : (0 : ℝ) ≤ 2 * c), mul_le_of_le_one_left (sq_nonneg c) ha1,
      mul_le_of_le_one_left (sq_nonneg c) hb1]
  have hE := σ.EH_mono hpt
  rw [σ.EH_const_mul, σ.EH_add, σ.EH_add, σ.EH_const hH] at hE
  rw [le_div_iff₀ hs0]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * c)
  linarith [sq_nonneg c]

/-- (11) **The pair-tie bound.** -/
theorem EH_U_tie_sub_sq_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    σ.EH (fun x => (σ.U i j 1 x - σ.s) ^ 2) ≤ 2 ^ 39 * σ.t ^ ((1 : ℝ) / 8) / σ.s := by
  filter_upwards [EH_U_tie_mul_abs_sub_le, abs_EH_U_tie_sub_le, eventually_E_H_pos,
    eventually_t_le_one] with σ h₁ h₂ hH ht1 i j hij
  have hs0 := σ.s_pos
  have hs1 : σ.s ≤ 1 := by linarith [σ.s_lt]
  -- pointwise `(a - s)² ≤ a |a - s| - s (a - s)`
  have hE := σ.EH_mono (φ := fun x => (σ.U i j 1 x - σ.s) ^ 2)
    (ψ := fun x => σ.U i j 1 x * |σ.U i j 1 x - σ.s| - σ.s * (σ.U i j 1 x - σ.s)) fun x => by
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (σ.U i j 1 x - σ.s))
        (σ.U_mem_Icc ht1 i j 1 x).1]
  rw [σ.EH_sub, σ.EH_const_mul, σ.EH_sub, σ.EH_const hH] at hE
  have hM : -(9648 * σ.t ^ ((1 : ℝ) / 8)) ≤ σ.EH (fun x => σ.U i j 1 x) - σ.s :=
    (abs_le.1 ((h₂ i j hij).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
      σ.t_pos ht1 (show (1 : ℝ) / 8 ≤ 1 / 2 by norm_num)) (by norm_num)))).1
  have hτ := Real.rpow_nonneg σ.t_pos.le ((1 : ℝ) / 8)
  rw [le_div_iff₀ hs0]
  linarith [mul_le_mul_of_nonneg_right hE hs0.le, (le_div_iff₀ hs0).1 (h₁ i j hij),
    mul_le_mul_of_nonneg_left hM (mul_self_nonneg σ.s),
    mul_le_of_le_one_left hτ (by nlinarith : σ.s * σ.s ≤ 1)]

/-- The pair-tie bound in mean: `E_H|Uᵢⱼ⁼ - s| = O(t^(1/16)/s)`, by AM-GM at the scale
`t^(1/16)/s`. -/
theorem EH_abs_U_tie_sub_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    σ.EH (fun x => |σ.U i j 1 x - σ.s|) ≤ 2 ^ 40 * σ.t ^ ((1 : ℝ) / 16) / σ.s := by
  filter_upwards [EH_U_tie_sub_sq_le, eventually_E_H_pos] with σ hK hH i j hij
  have hs0 := σ.s_pos
  have ht := σ.t_pos
  have hc : 0 < σ.t ^ ((1 : ℝ) / 16) / σ.s := by positivity
  have hc2 : (σ.t ^ ((1 : ℝ) / 16) / σ.s) ^ 2 = σ.t ^ ((1 : ℝ) / 8) / σ.s ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have h := σ.EH_mul_le_of_EH_mul_sq_le hH (F := fun _ => 1)
    (X := fun x => |σ.U i j 1 x - σ.s|) (fun _ => ⟨zero_le_one, le_rfl⟩) hc (K := 2 ^ 39) (by
      simp only [one_mul, sq_abs]
      rw [hc2]
      refine (hK i j hij).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_of_le_one hs0.le (by linarith [σ.s_lt]) two_ne_zero)) (by positivity))
  simp only [one_mul] at h
  rw [mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hc.le)

end PosetLaws.Undecidability.IntegerTest.Round
