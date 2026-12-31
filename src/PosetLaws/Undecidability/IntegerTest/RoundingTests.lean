/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.TieVariance
public import PosetLaws.Undecidability.IntegerTest.RoundingReports
public import PosetLaws.Tools.Analysis.SoftBins

/-!
# Conditional expectations and admissible tests for the rounding

Outline: GUIDE.md §6.7.

Statements in words: `E H > 0` for small `t`; reports that are not those of three singletons
have conditional chance `O(t)`. A test for type `i` (`IsTest`) is an increasing
`[0, 1]`-valued function with covariance at most `t²⁰` with the guard `Gᵢ`; the test estimate
(8) holds against every test. For small `t` the following are
tests: constants one; projected chances averaging another type and their squares; a flag of a
pair omitting `k` times a projected chance averaging `k`; a flag times the halved maximum of the
ranks; and ramps of slope at most `2 t^(-1/8)` of a projected chance omitting the type
(covariance comparison through `z/δ - ramp`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools PosetLaws.Tools.SoftBins Filter

/-! ### Conditional expectations -/

/-- All three types are present with positive chance, for small `t`. -/
theorem eventually_E_H_pos : ∀ᶠ σ in smallT, 0 < bernExp σ.p σ.H :=
  eventually_E_H_bounds.mono fun σ h => (div_pos (pow_pos σ.t_pos 3) (by norm_num)).trans_le h.1

/-- Reports that are not those of three singletons have conditional chance `O(t)`. -/
theorem EH_notSingle_le : ∀ᶠ σ in smallT, σ.EH (σ.rd notSingle) ≤ 2112 * σ.t := by
  refine abs_EH_rd_sub_singleExp_le.mono fun σ h => ?_
  have h1 := h notSingle fun y =>
    abs_le.2 ⟨by linarith [(notSingle_mem_Icc y).1], (notSingle_mem_Icc y).2⟩
  rw [singleExp_notSingle, sub_zero] at h1
  exact (le_abs_self _).trans h1

namespace Round

/-! ### Tests -/

/-- A test for the projections averaging type `i`: increasing, valued in `[0, 1]`, with
covariance at most `t²⁰` with the guard `Gᵢ`. -/
def IsTest (σ : Setup) (i : Fin 3) (J : (Fin σ.n → Bool) → ℝ) : Prop :=
  Monotone J ∧ (∀ x, 0 ≤ J x ∧ J x ≤ 1) ∧ bernCov σ.p (σ.G i) J ≤ σ.t ^ 20

/-- (8) against a test. -/
theorem abs_EH_B_sub_U_mul_test_le : ∀ᶠ σ in smallT, ∀ i j a : Fin 3, i ≠ j →
    ∀ J : (Fin σ.n → Bool) → ℝ, IsTest σ i J →
      |σ.EH (fun x => (σ.B i j a x - σ.U i j a x) * J x)| ≤ 7536 * σ.t ^ ((1 : ℝ) / 2) :=
  abs_EH_B_sub_U_mul_le.mono fun _ h i j a hij J hJ => h i j a hij J hJ.1 hJ.2.1 hJ.2.2

/-- The constant one is a test. -/
theorem isTest_one (σ : Setup) (i : Fin 3) : IsTest σ i fun _ => 1 :=
  ⟨monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩, by
    rw [bernCov_const_right]
    exact pow_nonneg σ.t_pos.le 20⟩

/-- Projected chances averaging another type are tests, by the covariance bound (6). -/
theorem isTest_U : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : Fin 3,
    IsTest σ k (σ.U i j a) := by
  filter_upwards [cov_G_U_other_le, eventually_t_le_one,
    eventually_mul_pow_le (K := 12) (by norm_num) (show 20 < 99 by norm_num)]
    with σ hC ht1 hsmall i j k hij hik hjk a
  exact ⟨σ.monotone_U i j a, σ.U_mem_Icc ht1 i j a, (hC i j k a hij hik hjk).trans hsmall⟩

/-- Squares of projected chances averaging another type are tests. -/
theorem isTest_U_sq : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : Fin 3,
    IsTest σ k (fun x => σ.U i j a x ^ 2) := by
  filter_upwards [cov_G_U_other_le, eventually_t_le_one,
    eventually_mul_pow_le (K := 24) (by norm_num) (show 20 < 99 by norm_num)]
    with σ hC ht1 hsmall i j k hij hik hjk a
  have hU := σ.monotone_U i j a
  have hU01 := σ.U_mem_Icc ht1 i j a
  simp only [sq]
  refine ⟨hU.mul hU (fun x => (hU01 x).1) (fun x => (hU01 x).1),
    fun x => unitInterval.mul_mem (hU01 x) (hU01 x), ?_⟩
  linarith [bernCov_mul_le_right σ.isBias hU hU (σ.monotone_G k) hU01 hU01,
    hC i j k a hij hik hjk]

/-- A flag of a pair omitting `k` times a projected chance averaging `k` is a test for `k`. -/
theorem isTest_flag_mul_U : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ a b l : Fin 3, l ≠ k → IsTest σ k (fun x => σ.B i j a x * σ.U k l b x) := by
  filter_upwards [cov_G_U_self_le, eventually_t_le_one,
    eventually_mul_pow_le (K := 7) (by norm_num) (show 20 < 29 by norm_num)]
    with σ h₂ ht1 hsmall i j k hij hik hjk a b l hlk
  have hB := σ.monotone_B i j a
  have hU := σ.monotone_U k l b
  have hU01 := σ.U_mem_Icc ht1 k l b
  have c₁ : bernCov σ.p (σ.G k) (σ.B i j a) ≤ 6 * σ.t ^ 100 := (cov_guard_bounds σ).2.2 i j k a
    hij hik hjk
  refine ⟨hB.mul hU (fun x => (σ.B_mem_Icc i j a x).1) (fun x => (hU01 x).1),
    fun x => unitInterval.mul_mem (σ.B_mem_Icc i j a x) (hU01 x), ?_⟩
  linarith [bernCov_mul_le_right σ.isBias hB hU (σ.monotone_G k) (σ.B_mem_Icc i j a) hU01,
    h₂ k l b, pow_le_pow_of_le_one σ.t_pos.le ht1 (show 29 ≤ 100 by norm_num)]

/-- The strict flag of `i, j` times the halved maximum `max(rᵢ + Uₖᵢ⁼, rⱼ)/2` of the ranks is a
test for `k`. -/
theorem isTest_flag_mul_max : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    IsTest σ k
      (fun x => σ.B i j 0 x * (max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2)) := by
  filter_upwards [cov_G_U_self_le, eventually_t_le_one,
    eventually_mul_pow_le (K := 8) (by norm_num) (show 20 < 29 by norm_num)]
    with σ h₂ ht1 hsmall i j k hij hik hjk
  have hB := σ.monotone_B i j 0
  have hA : Monotone fun x => σ.U k i 0 x + σ.U k i 1 x :=
    (σ.monotone_U k i 0).add (σ.monotone_U k i 1)
  have hY : Monotone fun x => max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2 :=
    fun x x' h => div_le_div_of_nonneg_right (max_le_max (hA h) (σ.monotone_U k j 0 h))
      zero_le_two
  have hY01 : ∀ x, 0 ≤ max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2 ∧
      max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2 ≤ 1 := fun x => by
    have e0 := σ.U_mem_Icc ht1 k i 0 x
    have e1 := σ.U_mem_Icc ht1 k i 1 x
    have e2 := σ.U_mem_Icc ht1 k j 0 x
    exact ⟨div_nonneg (le_max_of_le_right e2.1) zero_le_two,
      (div_le_one two_pos).2 (max_le (by linarith) (by linarith))⟩
  have c₁ : bernCov σ.p (σ.G k) (σ.B i j 0) ≤ 6 * σ.t ^ 100 := (cov_guard_bounds σ).2.2 i j k 0
    hij hik hjk
  have cY : bernCov σ.p (σ.G k) (fun x => max (σ.U k i 0 x + σ.U k i 1 x) (σ.U k j 0 x) / 2) ≤
      (bernCov σ.p (σ.G k) (σ.U k i 0) + bernCov σ.p (σ.G k) (σ.U k i 1) +
        bernCov σ.p (σ.G k) (σ.U k j 0)) / 2 := by
    have h := bernCov_max_le_right σ.isBias hA (σ.monotone_U k j 0) (σ.monotone_G k)
    rw [bernCov_add_right] at h
    simp only [div_eq_inv_mul, bernCov_const_mul_right]
    linarith
  refine ⟨hB.mul hY (fun x => (σ.B_mem_Icc i j 0 x).1) (fun x => (hY01 x).1),
    fun x => unitInterval.mul_mem (σ.B_mem_Icc i j 0 x) (hY01 x), ?_⟩
  linarith [bernCov_mul_le_right σ.isBias hB hY (σ.monotone_G k) (σ.B_mem_Icc i j 0) hY01,
    h₂ k i 0, h₂ k i 1, h₂ k j 0, pow_le_pow_of_le_one σ.t_pos.le ht1 (show 29 ≤ 100 by norm_num),
    pow_nonneg σ.t_pos.le 29]

/-- Ramps of width `δ ≥ t^(1/8)/2` of a projected chance omitting `i` are tests for `i`: the
covariance of the ramp is at most `1/δ` times that of the projected chance. -/
theorem isTest_ramp_U : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ (a : Fin 3) (δ c : ℝ), σ.t ^ ((1 : ℝ) / 8) / 2 ≤ δ →
      IsTest σ i (fun x => ramp δ c (σ.U k j a x)) := by
  filter_upwards [cov_G_U_other_le, eventually_t_le_one,
    eventually_mul_pow_le (K := 24) (by norm_num) (show 21 < 99 by norm_num)]
    with σ hC ht1 hsmall i j k hij hik hjk a δ c hδ
  have ht := σ.t_pos
  have hδ0 : 0 < δ := (div_pos (Real.rpow_pos_of_pos ht _) two_pos).trans_le hδ
  have hU := σ.monotone_U k j a
  refine ⟨(monotone_ramp hδ0 c).comp hU, fun x => ⟨ramp_nonneg _ _ _, ramp_le_one _ _ _⟩, ?_⟩
  have hcov := (bernCov_mem_of_monotone_sub σ.isBias (u := fun x => ramp δ c (σ.U k j a x))
    (X := σ.U k j a) (c := δ⁻¹) ((monotone_ramp hδ0 c).comp hU)
    ((monotone_inv_mul_sub_ramp hδ0 c).comp hU) (σ.monotone_G i)).2
  rw [bernCov_comm σ.p _ (σ.G i), bernCov_comm σ.p (σ.U k j a)] at hcov
  have hCU := hC k j i a hjk.symm hik.symm hij.symm
  refine hcov.trans ((mul_le_mul_of_nonneg_left hCU (inv_nonneg.2 hδ0.le)).trans ?_)
  rw [inv_mul_le_iff₀ hδ0]
  linarith [mul_le_mul_of_nonneg_left hδ (pow_nonneg ht.le 20),
    mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one ht.le ht1
      (show (1 : ℝ) / 8 ≤ 1 by norm_num)) (pow_nonneg ht.le 20)]

end Round

end PosetLaws.Undecidability.IntegerTest
