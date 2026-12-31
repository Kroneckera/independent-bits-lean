/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.RoundingBins

/-!
# Rounding the projected ranks into bins

Outline: GUIDE.md §6.7.

Statement in words: for a setup with small `t` there are at most `4/s` bins and numbers
`aₘ, bₘ ∈ [0, 1]` with `∑ aₘ = 1` and `aₘ |bₘ - s| + bₘ |aₘ - s| ≤ C t^(1/16) / s³`, with `C = 2⁴⁸`,
uniform in `s` and in the setup.

Route: (11) the pair-tie chances satisfy `E_H[(Uᵢⱼ⁼ - s)²] = O(t^(1/8)/s)`, from the tie
variance bound, the test estimate and `s a |a - s| ≤ a |b - s| + b |a - s|`; the projected
ranks `rᵢ = Uₖᵢ<`, `rⱼ = Uₖⱼ<` respect the order of `i, j` up to `O(t^(1/4))`; bins of width
`s/3` with a shift chosen so that ties are rarely split and the ranks are rarely near a wall;
`aₘ, bₘ` are the conditional chances that `rᵢ`, `rⱼ` lie in the `m`-th bin, and their joint
chance is compared with `aₘ bₘ` (conditional factorization on ramps of slope `t^(-1/8)`) and
with `s bₘ`, `s aₘ` (the test estimate against the pair tie). If `s < 3 t^(1/16)`, one bin
with `a = b = 1` does.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset PosetLaws.Tools Filter

/-- The bin estimate from its five comparisons: `P` the joint bin chance, `Tᵤ`, `Tᵥ` the tie
chances in the bins of `u`, `v`. -/
theorem Round.scalar_bin {a b s P Tu Tv e₁ e₂ e₃ e₄ e₅ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : |P - a * b| ≤ e₁) (h₂ : |Tv - P| ≤ e₂) (h₃ : |Tu - P| ≤ e₃) (h₄ : |Tv - s * b| ≤ e₄)
    (h₅ : |Tu - s * a| ≤ e₅) : a * |b - s| + b * |a - s| ≤ 2 * e₁ + e₂ + e₃ + e₄ + e₅ := by
  obtain ⟨h1a, h1b⟩ := abs_le.1 h₁
  obtain ⟨h2a, h2b⟩ := abs_le.1 h₂
  obtain ⟨h3a, h3b⟩ := abs_le.1 h₃
  obtain ⟨h4a, h4b⟩ := abs_le.1 h₄
  obtain ⟨h5a, h5b⟩ := abs_le.1 h₅
  calc a * |b - s| + b * |a - s| = |a * (b - s)| + |b * (a - s)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (e₁ + e₃ + e₅) + (e₁ + e₂ + e₄) :=
        add_le_add (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    _ = 2 * e₁ + e₂ + e₃ + e₄ + e₅ := by ring

/-- **The bins**, for small `t`. -/
theorem exists_bins : ∀ᶠ σ in smallT, ∃ (M : ℕ) (a b : Fin M → ℝ),
    (M : ℝ) ≤ 4 / σ.s ∧ ∑ m, a m = 1 ∧ ∀ m, 0 ≤ a m ∧ a m ≤ 1 ∧ 0 ≤ b m ∧ b m ≤ 1 ∧
      a m * |b m - σ.s| + b m * |a m - σ.s| ≤ 2 ^ 48 * σ.t ^ ((1 : ℝ) / 16) / σ.s ^ 3 := by
  filter_upwards [Round.abs_EH_bump_mul_sub_le, Round.abs_EH_tie_mul_bump_sub_le,
    Round.abs_EH_tie_mul_bump_sub_EH_bump_mul_le, eventually_E_H_pos, eventually_t_le_one]
    with σ hF hT hM hH ht1
  have hs0 := σ.s_pos
  have hs1 : σ.s ≤ 1 := by linarith [σ.s_lt]
  have ht0 := σ.t_pos
  simp only [mul_div_assoc]
  -- the scale `E = t^(1/16)/s³` and the comparisons with it
  set E := σ.t ^ ((1 : ℝ) / 16) / σ.s ^ 3 with hE
  have hE0 : 0 ≤ E := by positivity
  have h816 : σ.t ^ ((1 : ℝ) / 8) ≤ σ.t ^ ((1 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
  have hTsE : σ.t ^ ((1 : ℝ) / 16) / σ.s ≤ E :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_of_le_one hs0.le hs1 (by norm_num))
  have nF : σ.t ^ ((1 : ℝ) / 4) ≤ E :=
    (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)).trans
      (le_div_self (by positivity) (by positivity) (pow_le_one₀ hs0.le hs1))
  have nT : 2 ^ 41 * σ.t ^ ((1 : ℝ) / 16) / σ.s ≤ 2 ^ 41 * E :=
    (mul_div_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hTsE (by norm_num))
  have nM : 2 ^ 46 * σ.t ^ ((1 : ℝ) / 8) / σ.s ^ 3 ≤ 2 ^ 46 * E :=
    (mul_div_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h816 (by positivity)) (by norm_num))
  by_cases hsmall : σ.s < 3 * σ.t ^ ((1 : ℝ) / 16)
  · -- small `s`: one bin with `a = b = 1`, as `2 ≤ 2/s² ≤ 6 E`
    have h2 : 2 ≤ 6 * E := by
      rw [hE, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith [pow_le_of_le_one hs0.le hs1 (show 3 ≠ 0 by norm_num)]
    refine ⟨1, fun _ => 1, fun _ => 1, ?_, by simp, fun _ => ⟨zero_le_one, le_rfl, zero_le_one,
      le_rfl, by rw [one_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - σ.s)]; linarith⟩⟩
    rw [Nat.cast_one, le_div_iff₀ hs0]
    linarith
  push Not at hsmall
  -- the grid of shifts
  set w := σ.s / 3 with hw_def
  have hw0 : 0 < w := by positivity
  have hw3 : 3 * w = σ.s := by rw [hw_def]; ring
  obtain ⟨N, hN1, hδlo, hδhi⟩ :=
    SoftBins.exists_grid (Real.rpow_pos_of_pos ht0 ((1 : ℝ) / 8)) (show _ ≤ w by linarith)
  set δ := w / N with hδ_def
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hδ0 : 0 < δ := div_pos hw0 hNpos
  have hwN : w = N * δ := by rw [hδ_def]; field_simp
  have hδw : δ ≤ w := div_le_self hw0.le (by exact_mod_cast hN1)
  have hδ1 : δ ≤ 1 := hδhi.trans (Real.rpow_le_one ht0.le ht1 (by norm_num))
  -- the total fuzziness `2/N = 6δ/s` is at most `6 E`
  have hN : 2 / (N : ℝ) ≤ 6 * E := by
    have e : 2 / (N : ℝ) = 6 * (δ / σ.s) := by
      have := hNpos.ne'
      have := hw0.ne'
      rw [hδ_def, ← hw3]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (hδhi.trans h816) hs0.le).trans
      hTsE) (by norm_num)
  -- the bins and the shift
  set M := ⌊3 / σ.s⌋₊ + 2 with hM_def
  have hcount := SoftBins.bins_count hs0 (by linarith [σ.s_lt])
  obtain ⟨q, hqN, hq⟩ := Round.exists_shift σ hH (σ.U 2 0 0) (σ.U 2 1 0) hδ0 hN1 hwN M
  set θ := (q : ℝ) * δ with hθ_def
  have hθ0 : 0 ≤ θ := by positivity
  have hθw : θ + δ ≤ w := by
    have hq1 : (q : ℝ) + 1 ≤ N := by exact_mod_cast hqN
    rw [hθ_def, hwN]
    linarith [mul_le_mul_of_nonneg_right hq1 hδ0.le]
  refine ⟨M, fun m => σ.EH (fun x => SoftBins.bump w δ θ m (σ.U 2 0 0 x)),
    fun m => σ.EH (fun x => SoftBins.bump w δ θ m (σ.U 2 1 0 x)), hcount.1, ?_, fun m => ?_⟩
  · -- the masses sum to one
    rw [Fin.sum_univ_eq_sum_range (fun m => σ.EH (fun x => SoftBins.bump w δ θ m (σ.U 2 0 0 x))) M,
      ← Setup.EH_finset_sum]
    exact (σ.EH_congr fun x => SoftBins.sum_bump hδ0 hθ0 hθw hcount.2 (σ.U_mem_Icc ht1 2 0 0 x).1
      (σ.U_mem_Icc ht1 2 0 0 x).2).trans (σ.EH_const hH 1)
  -- one bin: the five comparisons
  have hbump : ∀ z, 0 ≤ SoftBins.bump w δ θ m z ∧ SoftBins.bump w δ θ m z ≤ 1 := fun z =>
    ⟨SoftBins.bump_nonneg hδ0 hw0.le θ m z, SoftBins.bump_le_one w δ θ m z⟩
  have ha := σ.EH_mem_Icc (φ := fun x => SoftBins.bump w δ θ m (σ.U 2 0 0 x)) fun _ => hbump _
  have hb := σ.EH_mem_Icc (φ := fun x => SoftBins.bump w δ θ m (σ.U 2 1 0 x)) fun _ => hbump _
  refine ⟨ha.1, ha.2, hb.1, hb.2, ?_⟩
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have e3 := hM 1 0 2 d01.symm d12 d02 w δ θ M m hδlo hδw hw3 m.isLt
  rw [σ.EH_congr fun x => mul_comm (SoftBins.bump w δ θ m (σ.U 2 1 0 x))
    (SoftBins.bump w δ θ m (σ.U 2 0 0 x))] at e3
  have key := Round.scalar_bin ha.1 hb.1 (hF 0 1 2 d01 d02 d12 w δ θ m hδlo hδ1)
    (hM 0 1 2 d01 d02 d12 w δ θ M m hδlo hδw hw3 m.isLt) e3 (hT 0 1 2 d01 d02 d12 w δ θ m hδlo)
    (hT 1 0 2 d01.symm d12 d02 w δ θ m hδlo)
  linarith

end PosetLaws.Undecidability.IntegerTest
