/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.RoundingTests

/-!
# The rank order bounds

Outline: GUIDE.md §6.7.

Statement in words: for a setup with small `t` and distinct types `i, j, k`, the projected
ranks `rᵢ = Uₖᵢ<`, `rⱼ = Uₖⱼ<` (averaging `k`) respect the order of `i, j`:
`E_H[1_{i<j} (rᵢ + Uₖᵢ⁼ - rⱼ)₊] = O(t^(1/4))` and `E_H[1_{i=j} |rᵢ - rⱼ|] = O(t^(1/4))`, with the
actual flags of the pair `i, j`.

Route: with `X = rᵢ + Uₖᵢ⁼ - rⱼ` and its flag version `X' = Bₖᵢ< + Bₖᵢ⁼ - Bₖⱼ<`, which is
nonpositive on `i < j` off non-singleton reports, `F X₊² = F X₊ (X - X') + F X₊ X'`; the
first term is three test estimates (8) against `F X₊ = 2 F max(rᵢ + Uₖᵢ⁼, rⱼ)/2 - F rⱼ`, a
difference of tests. So `E_H[F X₊²] = O(√t)`, and AM-GM at the scale `c = t^(1/4)`.
The tie is the same with `rᵢ - rⱼ` and the tests `F rᵢ`, `F rⱼ`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest.Round

open Finset PosetLaws.Tools PosetLaws.Tools.SoftBins Filter

/-- The pointwise strict rank bound: with `P = (ra + e - rb)₊` and `F (A + C - D) ≤ 2 ns`,
`F P² ≤ 4 ns - 2 F (max(ra + e, rb)/2) X + F rb X`, where `X = (A - ra) + (C - e) - (D - rb)`. -/
theorem rank_pointwise_sq {F ra e rb A C D ns : ℝ} (hra1 : ra ≤ 1) (he1 : e ≤ 1) (hrb0 : 0 ≤ rb)
    (hns : 0 ≤ ns) (hfl : F * (A + C - D) ≤ 2 * ns) :
    F * max 0 (ra + e - rb) ^ 2 ≤ 4 * ns
      + (-2) * ((A - ra) * (F * (max (ra + e) rb / 2)) + (C - e) * (F * (max (ra + e) rb / 2))
        - (D - rb) * (F * (max (ra + e) rb / 2)))
      + ((A - ra) * (F * rb) + (C - e) * (F * rb) - (D - rb) * (F * rb)) := by
  rcases le_total 0 (ra + e - rb) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : rb ≤ ra + e)]
    linarith [mul_le_mul_of_nonneg_left hfl h,
      mul_le_mul_of_nonneg_right (show ra + e - rb ≤ 2 by linarith) hns]
  · rw [max_eq_left h, max_eq_right (by linarith : ra + e ≤ rb)]
    linarith

/-- The strict rank order bound in square: `E_H[1_{i<j} (rᵢ + Uₖᵢ⁼ - rⱼ)₊²] = O(√t)`. -/
theorem EH_flag_lt_mul_pos_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → σ.EH (fun x => σ.B i j 0 x *
      max 0 (σ.U k i 0 x + σ.U k i 1 x - σ.U k j 0 x) ^ 2) ≤ 76272 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_sub_U_mul_test_le, isTest_flag_mul_max, isTest_flag_mul_U,
    EH_notSingle_le, eventually_E_H_pos, eventually_t_le_one]
    with σ h1 h2 h3 h4 hH ht i j k hij hik hjk
  have hT1 := h2 i j k hij hik hjk
  have hT2 := h3 i j k hij hik hjk 0 0 j hjk
  obtain ⟨a1l, a1u⟩ := abs_le.1 (h1 k i 0 hik.symm _ hT1)
  obtain ⟨a2l, a2u⟩ := abs_le.1 (h1 k i 1 hik.symm _ hT1)
  obtain ⟨a3l, a3u⟩ := abs_le.1 (h1 k j 0 hjk.symm _ hT1)
  obtain ⟨b1l, b1u⟩ := abs_le.1 (h1 k i 0 hik.symm _ hT2)
  obtain ⟨b2l, b2u⟩ := abs_le.1 (h1 k i 1 hik.symm _ hT2)
  obtain ⟨b3l, b3u⟩ := abs_le.1 (h1 k j 0 hjk.symm _ hT2)
  have hpt : ∀ x, σ.B i j 0 x * max 0 (σ.U k i 0 x + σ.U k i 1 x - σ.U k j 0 x) ^ 2 ≤
      4 * σ.rd notSingle x
      + (-2) * ((σ.B k i 0 x - σ.U k i 0 x) * (σ.B i j 0 x * (max (σ.U k i 0 x + σ.U k i 1 x)
          (σ.U k j 0 x) / 2)) + (σ.B k i 1 x - σ.U k i 1 x) * (σ.B i j 0 x *
          (max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2))
        - (σ.B k j 0 x - σ.U k j 0 x) * (σ.B i j 0 x *
          (max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2)))
      + ((σ.B k i 0 x - σ.U k i 0 x) * (σ.B i j 0 x * σ.U k j 0 x)
        + (σ.B k i 1 x - σ.U k i 1 x) * (σ.B i j 0 x * σ.U k j 0 x)
        - (σ.B k j 0 x - σ.U k j 0 x) * (σ.B i j 0 x * σ.U k j 0 x)) := fun x =>
    rank_pointwise_sq (σ.U_mem_Icc ht k i 0 x).2 (σ.U_mem_Icc ht k i 1 x).2
      (σ.U_mem_Icc ht k j 0 x).1 (notSingle_mem_Icc (σ.f x)).1 (flag_lt_mul_le hij hik hjk (σ.f x))
  have hE := σ.EH_mono hpt
  simp only [Setup.EH_add, Setup.EH_sub, Setup.EH_const_mul] at hE
  linarith [h4, Tie.le_rpow σ.t_pos ht (show (1 : ℝ) / 2 ≤ 1 by norm_num)]

/-- The tied rank order bound in square: `E_H[1_{i=j} (rᵢ - rⱼ)²] = O(√t)`. -/
theorem EH_flag_tie_mul_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → σ.EH (fun x => σ.B i j 1 x * (σ.U k i 0 x - σ.U k j 0 x) ^ 2) ≤
      32256 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [abs_EH_B_sub_U_mul_test_le, isTest_flag_mul_U, EH_notSingle_le,
    eventually_E_H_pos, eventually_t_le_one] with σ h1 h2 h4 hH ht i j k hij hik hjk
  have hT1 := h2 i j k hij hik hjk 1 0 i hik
  have hT2 := h2 i j k hij hik hjk 1 0 j hjk
  obtain ⟨a1l, a1u⟩ := abs_le.1 (h1 k i 0 hik.symm _ hT1)
  obtain ⟨a2l, a2u⟩ := abs_le.1 (h1 k j 0 hjk.symm _ hT1)
  obtain ⟨b1l, b1u⟩ := abs_le.1 (h1 k i 0 hik.symm _ hT2)
  obtain ⟨b2l, b2u⟩ := abs_le.1 (h1 k j 0 hjk.symm _ hT2)
  -- `F (u - v)² = (u - v) F (Bₖᵢ< - Bₖⱼ<) - F (u - v) ((Bₖᵢ< - u) - (Bₖⱼ< - v))`
  have hpt : ∀ x, σ.B i j 1 x * (σ.U k i 0 x - σ.U k j 0 x) ^ 2 ≤
      σ.rd notSingle x
      + ((σ.B k j 0 x - σ.U k j 0 x) * (σ.B i j 1 x * σ.U k i 0 x)
        - (σ.B k i 0 x - σ.U k i 0 x) * (σ.B i j 1 x * σ.U k i 0 x))
      + ((σ.B k i 0 x - σ.U k i 0 x) * (σ.B i j 1 x * σ.U k j 0 x)
        - (σ.B k j 0 x - σ.U k j 0 x) * (σ.B i j 1 x * σ.U k j 0 x)) := fun x => by
    have hY := abs_sub_le_of_nonneg_of_le (σ.U_mem_Icc ht k i 0 x).1 (σ.U_mem_Icc ht k i 0 x).2
      (σ.U_mem_Icc ht k j 0 x).1 (σ.U_mem_Icc ht k j 0 x).2
    have h1 : (σ.U k i 0 x - σ.U k j 0 x) * (σ.B i j 1 x * (σ.B k i 0 x - σ.B k j 0 x)) ≤
        σ.rd notSingle x := (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hY).trans
        (abs_flag_tie_mul_sub_le hij hik hjk (σ.f x)))
    linarith
  have hE := σ.EH_mono hpt
  simp only [Setup.EH_add, Setup.EH_sub] at hE
  linarith [h4, Tie.le_rpow σ.t_pos ht (show (1 : ℝ) / 2 ≤ 1 by norm_num)]

/-- The strict rank order bound. -/
theorem EH_flag_lt_mul_pos_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → σ.EH (fun x => σ.B i j 0 x * max 0 (σ.U k i 0 x + σ.U k i 1 x - σ.U k j 0 x)) ≤
      76273 * σ.t ^ ((1 : ℝ) / 4) := by
  filter_upwards [EH_flag_lt_mul_pos_sq_le, eventually_E_H_pos] with σ hK hH i j k hij hik hjk
  refine (σ.EH_mul_le_of_EH_mul_sq_le (K := 76272) hH (σ.B_mem_Icc i j 0)
    (Real.rpow_pos_of_pos σ.t_pos ((1 : ℝ) / 4))
    ((hK i j k hij hik hjk).trans_eq ?_)).trans_eq (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul σ.t_pos.le]
  norm_num

/-- The tied rank order bound. -/
theorem EH_flag_tie_mul_abs_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → σ.EH (fun x => σ.B i j 1 x * |σ.U k i 0 x - σ.U k j 0 x|) ≤
      32257 * σ.t ^ ((1 : ℝ) / 4) := by
  filter_upwards [EH_flag_tie_mul_sq_le, eventually_E_H_pos] with σ hK hH i j k hij hik hjk
  refine (σ.EH_mul_le_of_EH_mul_sq_le (K := 32256) hH (σ.B_mem_Icc i j 1)
    (Real.rpow_pos_of_pos σ.t_pos ((1 : ℝ) / 4)) ?_).trans_eq (by norm_num)
  simp only [sq_abs]
  refine (hK i j k hij hik hjk).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul σ.t_pos.le]
  norm_num

end PosetLaws.Undecidability.IntegerTest.Round
