/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.Reference
public import PosetLaws.Undecidability.IntegerTest.Singletons

/-!
# The reading near the reference law: guards, independence, tails, singletons, prices

Outline: GUIDE.md §6.7.

For a setup `σ` (a monotone reading within `2 t¹⁰⁰` of `w₁₂(s, t)`), uniformly for small `t`:
the guard probabilities are `pᵢ = t + O(t²)`; the omitted guard has covariance `O(t¹⁰⁰)` with
any bounded function of a pair report; `E H = p₀ p₁ p₂ + O(t¹⁰⁰) ≍ t³`; the count tails are
`O(t³)` and `O(t⁴)` with the third guard; conditional on `H` the report has the law of three
singletons (`Singletons`) up to `O(t)`; and the redraw prices are at most
`t⁴ (1 - s)(1 + 3s)(1 - 2s)/6 + O(t⁵)`. Each is the reference fact of `Reference` transferred
through `Setup.abs_E_rd_sub_refExp_le`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube Filter PosetLaws.Tools

/-! ### Singletons, guard probabilities and the field `H` -/

/-- A function of the twelve bits bounded by one has singleton expectation at most one. -/
theorem abs_singleExp_le {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) {φ : Cube 12 → ℝ}
    (hφ : ∀ y, |φ y| ≤ 1) : |singleExp s φ| ≤ 1 := by
  rw [← Ref.countExp_c111]
  exact Ref.abs_countExp_le hs hs' _ hφ

/-- The reference guard probability is `t + O(t²)`. -/
theorem abs_refGuard_sub_le {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    |refGuard s t - t| ≤ 3 * t ^ 2 := by
  have hD := one_le_countNorm hs'.le ht.le
  have hD0 : countNorm s t ≠ 0 := (zero_lt_one.trans_le hD).ne'
  have key : refGuard s t - t =
      (((1 - s) / 2 - 1) * t ^ 2 + (1 - (1 - s) / 2) * t ^ 3 - t ^ 4) / countNorm s t := by
    rw [refGuard, eq_div_iff hD0, sub_mul, div_mul_cancel₀ _ hD0, countNorm]
    ring
  have h3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have h4 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have hu0 : 0 ≤ (1 - s) / 2 := by linarith
  have hu1 : (1 - s) / 2 ≤ 1 := by linarith
  have hnum : |((1 - s) / 2 - 1) * t ^ 2 + (1 - (1 - s) / 2) * t ^ 3 - t ^ 4| ≤ 3 * t ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [mul_nonneg hu0 (sq_nonneg t), mul_nonneg hu0 (pow_nonneg ht.le 3),
      mul_le_of_le_one_left (sq_nonneg t) hu1, mul_le_of_le_one_left (pow_nonneg ht.le 3) hu1,
      pow_nonneg ht.le 4]
  rw [key, abs_div, abs_of_pos (zero_lt_one.trans_le hD)]
  exact (div_le_self (abs_nonneg _) hD).trans hnum

/-- The guard probabilities are within `2 t¹⁰⁰` of the reference one. -/
theorem Setup.abs_pr_sub_refGuard_le (σ : Setup) (i : Fin 3) :
    |σ.pr i - refGuard σ.s σ.t| ≤ 2 * σ.t ^ 100 := by
  have h := σ.abs_E_rd_sub_refExp_le (abs_guard_le i)
  rwa [refExp_guard σ.s_pos σ.s_lt σ.t_pos i, mul_one] at h

/-- **The guard probabilities** are `pᵢ = t + O(t²)`. -/
theorem abs_pr_sub_le : ∀ᶠ σ in smallT, ∀ i, |σ.pr i - σ.t| ≤ 5 * σ.t ^ 2 := by
  filter_upwards [eventually_t_le_one] with σ hσ i
  have h1 := σ.abs_pr_sub_refGuard_le i
  have h2 := abs_refGuard_sub_le σ.s_pos (by linarith [σ.s_lt]) σ.t_pos hσ
  have h3 : σ.t ^ 100 ≤ σ.t ^ 2 := pow_le_pow_of_le_one σ.t_pos.le hσ (by norm_num)
  linarith [abs_sub_le (σ.pr i) (refGuard σ.s σ.t) σ.t]

/-- For small `t`, `t/2 ≤ pᵢ ≤ 2t`. -/
theorem eventually_pr_bounds : ∀ᶠ σ in smallT, ∀ i, σ.t / 2 ≤ σ.pr i ∧ σ.pr i ≤ 2 * σ.t := by
  filter_upwards [abs_pr_sub_le, eventually_t_le (show tMax ≤ 1 / 10 by norm_num [tMax])]
    with σ h5 ht10 i
  have h := abs_le.1 (h5 i)
  have ht := σ.t_pos
  constructor <;> nlinarith

/-- **Independence of the omitted guard**, transferred. -/
theorem abs_cov_G_rd_le (σ : Setup) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {φ : Cube 12 → ℝ} (hφP : PairDep i j φ) (hφ : ∀ y, |φ y| ≤ 1) :
    |bernCov σ.p (σ.G k) (σ.rd φ)| ≤ 6 * σ.t ^ 100 := by
  have hX := σ.abs_E_rd_sub_refExp_le (φ := fun y => guard k y * φ y)
    fun y => abs_mul_le_one (abs_guard_le k y) (hφ y)
  rw [refExp_guard_mul_of_pairDep σ.s_pos σ.s_lt σ.t_pos hij hik hjk hφP] at hX
  have hY := σ.abs_E_rd_sub_refExp_le hφ
  have hP := σ.abs_pr_sub_refGuard_le k
  have hg := abs_refGuard_le σ.s_pos σ.s_lt σ.t_pos
  have hE : |bernExp σ.p (σ.rd φ)| ≤ 1 :=
    (abs_bernExp_le σ.isBias fun x => hφ (σ.f x)).trans_eq (bernExp_const _ _)
  have h2 : |refGuard σ.s σ.t * (bernExp σ.p (σ.rd φ) - refExp σ.s σ.t φ)| ≤
      1 * (2 * 1 * σ.t ^ 100) :=
    (abs_mul _ _).trans_le (mul_le_mul hg hY (abs_nonneg _) zero_le_one)
  have h3 : |(σ.pr k - refGuard σ.s σ.t) * bernExp σ.p (σ.rd φ)| ≤ 2 * σ.t ^ 100 * 1 :=
    (abs_mul _ _).trans_le (mul_le_mul hP hE (abs_nonneg _) (by positivity))
  have hcov : bernCov σ.p (σ.G k) (σ.rd φ) =
      bernExp σ.p (σ.rd fun y => guard k y * φ y) - σ.pr k * bernExp σ.p (σ.rd φ) := by
    rw [eq_sub_iff_add_eq]
    exact (bernExp_mul_eq_bernCov_add σ.p (σ.G k) (σ.rd φ)).symm
  rw [hcov, abs_le]
  have a := abs_le.1 hX
  have b := abs_le.1 h2
  have c := abs_le.1 h3
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- **All three types present**: `E H = p₀ p₁ p₂ + O(t¹⁰⁰)`. -/
theorem abs_E_H_sub_le (σ : Setup) :
    |bernExp σ.p σ.H - σ.pr 0 * σ.pr 1 * σ.pr 2| ≤ 8 * σ.t ^ 100 := by
  have hE := σ.abs_E_rd_sub_refExp_le abs_allGuard_le
  rw [refExp_allGuard σ.s_pos σ.s_lt σ.t_pos, mul_one] at hE
  change |bernExp σ.p σ.H - _| ≤ _ at hE
  have hg := abs_refGuard_le σ.s_pos σ.s_lt σ.t_pos
  have hp : ∀ i, |σ.pr i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [σ.pr_nonneg i],
    (bernExp_mono σ.isBias fun x => (σ.G_mem_Icc i x).2).trans_eq (bernExp_const _ _)⟩
  have hd := σ.abs_pr_sub_refGuard_le
  have h1 : |(σ.pr 0 - refGuard σ.s σ.t) * σ.pr 1 * σ.pr 2| ≤ 2 * σ.t ^ 100 * 1 * 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hd 0) (hp 1) (abs_nonneg _) (by positivity)) (hp 2)
      (abs_nonneg _) (by positivity)
  have h2 : |refGuard σ.s σ.t * (σ.pr 1 - refGuard σ.s σ.t) * σ.pr 2| ≤
      1 * (2 * σ.t ^ 100) * 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hg (hd 1) (abs_nonneg _) zero_le_one) (hp 2) (abs_nonneg _)
      (by positivity)
  have h3 : |refGuard σ.s σ.t * refGuard σ.s σ.t * (σ.pr 2 - refGuard σ.s σ.t)| ≤
      1 * 1 * (2 * σ.t ^ 100) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hg hg (abs_nonneg _) zero_le_one) (hd 2) (abs_nonneg _)
      (by positivity)
  rw [abs_le] at hE h1 h2 h3 ⊢
  constructor <;> linarith [hE.1, hE.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- For small `t`, `t³/16 ≤ E H ≤ 16 t³`. -/
theorem eventually_E_H_bounds :
    ∀ᶠ σ in smallT, σ.t ^ 3 / 16 ≤ bernExp σ.p σ.H ∧ bernExp σ.p σ.H ≤ 16 * σ.t ^ 3 := by
  filter_upwards [eventually_mul_pow_le (K := 128) (by norm_num) (e := 100) (e' := 3)
    (by norm_num), eventually_pr_bounds] with σ hKt hpr
  obtain ⟨e1, e2⟩ := abs_le.mp (abs_E_H_sub_le σ)
  have ht := σ.t_pos
  obtain ⟨a0, a1⟩ := hpr 0
  obtain ⟨b0, b1⟩ := hpr 1
  obtain ⟨c0, c1⟩ := hpr 2
  have hlow : σ.t / 2 * (σ.t / 2) * (σ.t / 2) ≤ σ.pr 0 * σ.pr 1 * σ.pr 2 :=
    mul_le_mul (mul_le_mul a0 b0 (by linarith) (by linarith)) c0 (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  have hup : σ.pr 0 * σ.pr 1 * σ.pr 2 ≤ 2 * σ.t * (2 * σ.t) * (2 * σ.t) :=
    mul_le_mul (mul_le_mul a1 b1 (by linarith) (by linarith)) c1 (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  constructor <;> linarith

/-! ### Tails, singletons and prices -/

/-- **The count tails**, transferred. -/
theorem E_tail_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    bernExp σ.p (fun x => |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) ≤ 198 * σ.t ^ 3 ∧
    bernExp σ.p (fun x => σ.G k x * |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) ≤
      198 * σ.t ^ 4 := by
  filter_upwards [eventually_t_le_one] with σ hσ i j k hij hik hjk
  obtain ⟨h1, h2⟩ := refExp_tail_le σ.s_pos σ.s_lt σ.t_pos hσ hij hik hjk
  have e1 := (abs_le.1 (σ.abs_E_rd_sub_refExp_le
    (φ := fun y => |∑ a, flag i j a y - guard i y * guard j y|)
    fun y => (abs_abs _).trans_le (abs_tail_le i j y))).2
  have e2 := (abs_le.1 (σ.abs_E_rd_sub_refExp_le (abs_guard_mul_tail_le i j k))).2
  have hp3 : σ.t ^ 100 ≤ σ.t ^ 3 := pow_le_pow_of_le_one σ.t_pos.le hσ (by norm_num)
  have hp4 : σ.t ^ 100 ≤ σ.t ^ 4 := pow_le_pow_of_le_one σ.t_pos.le hσ (by norm_num)
  constructor
  · change bernExp σ.p (σ.rd fun y => |∑ a, flag i j a y - guard i y * guard j y|) ≤ _
    linarith
  · change bernExp σ.p
      (σ.rd fun y => guard k y * |∑ a, flag i j a y - guard i y * guard j y|) ≤ _
    linarith

/-- **The conditional singleton law**, transferred. -/
theorem abs_EH_rd_sub_singleExp_le : ∀ᶠ σ in smallT, ∀ φ : Cube 12 → ℝ,
    (∀ y, |φ y| ≤ 1) → |σ.EH (σ.rd φ) - singleExp σ.s φ| ≤ 2112 * σ.t := by
  filter_upwards [eventually_t_le_one, eventually_E_H_bounds] with σ hσ hEH φ hφ
  have ht := σ.t_pos
  have hu : σ.t ^ 100 ≤ σ.t ^ 4 := pow_le_pow_of_le_one ht.le hσ (by norm_num)
  have hN := abs_le.1 (σ.abs_E_rd_sub_refExp_le (φ := fun y => allGuard y * φ y)
    fun y => abs_mul_le_one (abs_allGuard_le y) (hφ y))
  have hR := abs_le.1 (abs_refExp_allGuard_mul_sub_le σ.s_pos σ.s_lt ht hσ hφ)
  have hD := σ.abs_E_rd_sub_refExp_le abs_allGuard_le
  rw [refExp_allGuard σ.s_pos σ.s_lt ht] at hD
  have hSD := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul (abs_singleExp_le σ.s_pos σ.s_lt hφ)
    hD (abs_nonneg _) zero_le_one) : |singleExp σ.s φ *
      (bernExp σ.p (σ.rd allGuard) - refGuard σ.s σ.t ^ 3)| ≤ 1 * (2 * 1 * σ.t ^ 100))
  have hpos : 0 < bernExp σ.p σ.H := lt_of_lt_of_le (by positivity) hEH.1
  have hb : |bernExp σ.p (σ.rd fun y => allGuard y * φ y) -
      bernExp σ.p σ.H * singleExp σ.s φ| ≤ 132 * σ.t ^ 4 := by
    change |_ - bernExp σ.p (σ.rd allGuard) * _| ≤ _
    rw [abs_le]
    constructor <;> linarith [hN.1, hN.2, hR.1, hR.2, hSD.1, hSD.2]
  change |bernExp σ.p (σ.rd fun y => allGuard y * φ y) / bernExp σ.p σ.H - _| ≤ _
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hEH.1 (by positivity : (0 : ℝ) ≤ 2112 * σ.t)]

/-- **The redraw prices**, transferred. -/
theorem E_rd_priceFn_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    bernExp σ.p (σ.rd (priceFn i j k)) ≤ σ.t ^ 4 * doubleWeight σ.s + 641 * σ.t ^ 5 := by
  filter_upwards [eventually_t_le_one, eventually_mul_pow_le (K := 20) (by norm_num) (e := 100)
    (e' := 5) (by norm_num)] with σ hσ h20 i j k hij hik hjk
  have hb := (abs_le.1 (σ.abs_E_rd_sub_refExp_le (abs_priceFn_le i j k))).2
  have hR := refExp_priceFn_le σ.s_pos σ.s_lt σ.t_pos hσ hij hik hjk
  linarith

end PosetLaws.Undecidability.IntegerTest
