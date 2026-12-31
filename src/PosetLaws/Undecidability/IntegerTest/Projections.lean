/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.ProjectionsBounds

/-!
# The projected chances: leakage, covariance, square and test estimates

Outline: GUIDE.md §6.7.

For a setup with small `t` and distinct types `i, j, k`, the projected chances
`Uᵢⱼᵃ = pᵢ⁻¹ P_K(Bᵢⱼᵃ - L(Gᵢ - pᵢ))`, `L = t⁻³⁰`, satisfy:
* `pᵢ E Uᵢⱼᵃ = E Bᵢⱼᵃ`;
* (6) the leakage `E[Uᵢⱼᵃ (1 - Gⱼ)] = O(t⁶⁹)`, and the covariances
  `Cov(Gᵢ, Uᵢⱼᵃ) = O(t²⁹)`, `Cov(Gₖ, Uᵢⱼᵃ) = O(t⁹⁹)`;
* (7) the square bounds `E[Gₖ (∑ₐ Uᵢⱼᵃ - Gⱼ)²] = O(t³)` and `E_H[(∑ₐ Uᵢⱼᵃ - 1)²] = O(t)`;
* (8) the test estimate: for every increasing `[0,1]`-valued test `J` with
  `Cov(Gᵢ, J) ≤ t²⁰`, `E_H[(Bᵢⱼᵃ - Uᵢⱼᵃ) J] = O(√t)`.
The constants are uniform in `s`, in the setup and in the test.

Proof. With `Pₐ = P_K(Bᵢⱼᵃ - L(Gᵢ - pᵢ))` the residual `E[(Bᵢⱼᵃ - Pₐ) V]` lies in
`[0, L Cov(Gᵢ, V)]` for every increasing `V` (covariance contraction, `E(Gᵢ - pᵢ) = 0`), and
`E Pₐ = E Bᵢⱼᵃ`. Each estimate is first proved as an exact inequality for one setup
(`ProjectionsResidual`, `ProjectionsBounds`), then evaluated here with the transferred facts of
`Primitive` and the arithmetic of the powers of `t`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools Filter

/-- For `0 ≤ t ≤ 1` and `m < n`: `tⁿ ≤ tᵐ √t`. -/
theorem pow_le_pow_mul_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {m n : ℕ} (h : m < n) :
    t ^ n ≤ t ^ m * √t := by
  refine (pow_le_pow_of_le_one ht0 ht1 h).trans ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.2 ht1) (pow_nonneg ht0 m)

namespace Proj

/-! ### Arithmetic of the exponents -/

/-- Arithmetic of the leakage: `L c / p = O(t⁶⁹)` for `c = O(t¹⁰⁰)`, `p ≥ t/2`. -/
theorem arith_leak {t L c p K X : ℝ} (ht : 0 < t) (hL : L = 1 / t ^ 30) (hK : 0 ≤ K)
    (hc : c ≤ K * t ^ 100) (hp : t / 2 ≤ p) (hX : X ≤ L * c) : X / p ≤ 2 * K * t ^ 69 := by
  refine div_le_of_le_mul₀ (by linarith) (by positivity) ?_
  have hLc : L * c ≤ L * (K * t ^ 100) := mul_le_mul_of_nonneg_left hc (by rw [hL]; positivity)
  have e : L * (K * t ^ 100) = K * t ^ 69 * t := by rw [hL]; field_simp
  linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K * t ^ 69)]

/-- Arithmetic of the omitted-guard covariance: `c / p = O(t⁹⁹)`. -/
theorem arith_other {t c p K X : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hc : c ≤ K * t ^ 100)
    (hp : t / 2 ≤ p) (hX : X ≤ c / p) : X ≤ 2 * K * t ^ 99 := by
  refine hX.trans (div_le_of_le_mul₀ (by linarith) (by positivity) ?_)
  linarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K * t ^ 99)]

/-- Arithmetic of the square bound (7): the numerator is `O(t⁴)`, `p ≥ t/2`. -/
theorem arith_sq {t L p T c₁ c₂ K₁ K₀ X : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hL : L = 1 / t ^ 30)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hT : T ≤ K₁ * t ^ 4) (hc₁ : c₁ ≤ K₀ * t ^ 100)
    (hc₂ : c₂ ≤ 3 * (t ^ 30 / 4)) (hp : t / 2 ≤ p)
    (hX : X ≤ (4 * T + 3 * L * c₁ + 3 * c₁ + c₂) / p) :
    X ≤ 2 * (4 * K₁ + 6 * K₀ + 1) * t ^ 3 := by
  refine hX.trans (div_le_of_le_mul₀ (by linarith) (by positivity) ?_)
  have hLc : L * c₁ ≤ L * (K₀ * t ^ 100) := mul_le_mul_of_nonneg_left hc₁ (by rw [hL]; positivity)
  have e : L * (K₀ * t ^ 100) = K₀ * t ^ 70 := by rw [hL]; field_simp
  have h4 : ∀ n : ℕ, 4 ≤ n → K₀ * t ^ n ≤ K₀ * t ^ 4 := fun n hn =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 hn) hK₀
  linarith [h4 70 (by norm_num), h4 100 (by norm_num), pow_nonneg ht.le 4,
    pow_le_pow_of_le_one ht.le ht1 (show 4 ≤ 30 by norm_num),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (4 * K₁ + 6 * K₀ + 1) * t ^ 3)]

/-- Arithmetic of the conditional square bound: the numerator is `O(t⁴)`, `E H ≥ t³/16`. -/
theorem arith_cond {t p Q c₃ c₂ c₁ e K₇ K₀ X : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hK₀ : 0 ≤ K₀)
    (hK₇ : 0 ≤ K₇) (hp0 : 0 ≤ p) (hp : p ≤ 2 * t) (hQ : Q ≤ K₇ * t ^ 3) (hc₃ : c₃ ≤ K₀ * t ^ 100)
    (hc₂ : c₂ ≤ 3 * (t ^ 30 / 4)) (hc₁ : c₁ ≤ K₀ * t ^ 100) (he : t ^ 3 / 16 ≤ e)
    (hX : X ≤ (p * Q + 9 * c₃ + 6 * c₂ + c₁) / e) :
    X ≤ 16 * (2 * K₇ + 10 * K₀ + 5) * t := by
  refine hX.trans (div_le_of_le_mul₀ ((by positivity : (0 : ℝ) ≤ t ^ 3 / 16).trans he)
    (by positivity) ?_)
  have hpQ : p * Q ≤ 2 * t * (K₇ * t ^ 3) :=
    (mul_le_mul_of_nonneg_left hQ hp0).trans (mul_le_mul_of_nonneg_right hp (by positivity))
  have h4 : K₀ * t ^ 100 ≤ K₀ * t ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by norm_num)) hK₀
  linarith [pow_le_pow_of_le_one ht.le ht1 (show 4 ≤ 30 by norm_num), pow_nonneg ht.le 4,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16 * (2 * K₇ + 10 * K₀ + 5) * t)]

/-- `E[GⱼGₖ] = Cov(Gⱼ, Gₖ) + pⱼ pₖ = O(t²)`. -/
theorem arith_GG {t pj pk c K₀ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hK₀ : 0 ≤ K₀)
    (hpj : pj ≤ 2 * t) (hpk0 : 0 ≤ pk) (hpk : pk ≤ 2 * t) (hc : c ≤ K₀ * t ^ 100) :
    c + pj * pk ≤ (4 + K₀) * t ^ 2 := by
  have h1 : pj * pk ≤ (2 * t) * (2 * t) := mul_le_mul hpj hpk hpk0 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by norm_num : 2 ≤ 100)) hK₀
  linarith

/-- Arithmetic of the test estimate (8): the numerator is `O(t³ √t)`, `E H ≥ t³/16`. -/
theorem arith_test {t T p g Q c cJ cU e K₁ K₀ K₇ X : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₇ : 0 ≤ K₇) (hT : T ≤ K₁ * t ^ 4) (hp : p ≤ 2 * t)
    (hg : g ≤ (4 + K₀) * t ^ 2)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ K₇ * t ^ 3) (hc : c ≤ K₀ * t ^ 100) (hcJ : cJ ≤ t ^ 20)
    (hcU : cU ≤ t ^ 30 / 4) (he : t ^ 3 / 16 ≤ e)
    (hX : |X| ≤ T + p * √(g * Q) + 2 * c + 2 * cJ + cU) :
    |X / e| ≤ 16 * (K₁ + 2 * √((4 + K₀) * K₇) + 2 * K₀ + 3) * t ^ ((1 : ℝ) / 2) := by
  have he0 : 0 < e := (by positivity : (0 : ℝ) < t ^ 3 / 16).trans_le he
  have hsq : √(g * Q) ≤ √((4 + K₀) * K₇) * t ^ 2 * √t := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le]
    linarith [mul_le_mul hg hQ hQ0 (by positivity)]
  have h3 : ∀ n : ℕ, 3 < n → t ^ n ≤ t ^ 3 * √t := fun n hn => pow_le_pow_mul_sqrt ht.le ht1 hn
  rw [abs_div, abs_of_pos he0, ← Real.sqrt_eq_rpow]
  refine div_le_of_le_mul₀ he0.le (by positivity) ?_
  linarith [mul_le_mul hp hsq (Real.sqrt_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left (h3 4 (by norm_num)) hK₁,
    hc.trans (mul_le_mul_of_nonneg_left (h3 100 (by norm_num)) hK₀),
    h3 20 (by norm_num), h3 30 (by norm_num), pow_nonneg ht.le 30,
    mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ 16 * (K₁ + 2 * √((4 + K₀) * K₇) + 2 * K₀ + 3) * √t)]

end Proj

/-! ### The estimates for small `t` -/

/-- The guard covariances of distinct types: `Cov(Gᵢ, Gₖ)` (in absolute value), `Cov(Gᵢ, GⱼGₖ)`
and `Cov(Gₖ, Bᵢⱼᵃ)` are at most `6 t¹⁰⁰`. -/
theorem cov_guard_bounds (σ : Setup) :
    (∀ i k : Fin 3, i ≠ k → |bernCov σ.p (σ.G i) (σ.G k)| ≤ 6 * σ.t ^ 100) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) ≤ 6 * σ.t ^ 100) ∧
    (∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      bernCov σ.p (σ.G k) (σ.B i j a) ≤ 6 * σ.t ^ 100) := by
  refine ⟨fun i k hik => ?_, fun i j k hij hik hjk => ?_, fun i j k a hij hik hjk => ?_⟩
  · obtain ⟨l, hli, hlk⟩ := Fin.exists_ne_and_ne_of_two_lt i k (by norm_num)
    exact abs_cov_G_rd_le σ hlk.symm hik.symm hli (pairDep_guard_left k l) (abs_guard_le k)
  · exact (le_abs_self _).trans (abs_cov_G_rd_le σ hjk hij.symm hik.symm
      (pairDep_guard_mul j k) fun y => abs_mul_le_one (abs_guard_le j y) (abs_guard_le k y))
  · exact (le_abs_self _).trans
      (abs_cov_G_rd_le σ hij hik hjk (pairDep_flag i j a) (abs_flag_le i j a))

open Proj

/-- The projection keeps the mean: `pᵢ E Uᵢⱼᵃ = E Bᵢⱼᵃ`. -/
theorem pr_mul_E_U : ∀ᶠ σ in smallT, ∀ i j a : Fin 3,
    σ.pr i * bernExp σ.p (σ.U i j a) = bernExp σ.p (σ.B i j a) := by
  filter_upwards [eventually_pr_bounds] with σ hp i j a
  rw [E_U, E_P, mul_div_cancel₀ _ ((half_pos σ.t_pos).trans_le (hp i).1).ne']

/-- (6) **Leakage** off the opponent guard. -/
theorem E_U_mul_one_sub_G_le : ∀ᶠ σ in smallT, ∀ i j a : Fin 3, i ≠ j →
    bernExp σ.p (fun x => σ.U i j a x * (1 - σ.G j x)) ≤ 12 * σ.t ^ 69 := by
  filter_upwards [eventually_pr_bounds] with σ hp i j a hij
  rw [E_U_mul]
  exact (arith_leak σ.t_pos rfl (by norm_num)
    ((le_abs_self _).trans ((cov_guard_bounds σ).1 i j hij)) (hp i).1
    (E_P_mul_one_sub_G_le σ i j a)).trans_eq (by norm_num)

/-- (6) Covariance with the own guard. -/
theorem cov_G_U_self_le : ∀ᶠ σ in smallT, ∀ i j a : Fin 3,
    bernCov σ.p (σ.G i) (σ.U i j a) ≤ σ.t ^ 29 := by
  filter_upwards [eventually_t_le_one] with σ ht i j a
  linarith [cov_G_U_le σ i j a, pow_pos σ.t_pos 30,
    pow_le_pow_of_le_one σ.t_pos.le ht (show 29 ≤ 30 by norm_num)]

/-- (6) Covariance with the omitted guard. -/
theorem cov_G_U_other_le : ∀ᶠ σ in smallT, ∀ i j k a : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → bernCov σ.p (σ.G k) (σ.U i j a) ≤ 12 * σ.t ^ 99 := by
  filter_upwards [eventually_pr_bounds] with σ hp i j k a hij hik hjk
  exact (arith_other σ.t_pos (by norm_num) ((cov_guard_bounds σ).2.2 i j k a hij hik hjk) (hp i).1
    (cov_U_le_cov_B σ i j a (σ.monotone_G k))).trans_eq (by norm_num)

/-- (7) **The square bound.** -/
theorem E_G_mul_sum_U_sub_sq_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    bernExp σ.p (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) ≤ 1658 * σ.t ^ 3 := by
  filter_upwards [E_tail_le, eventually_pr_bounds, eventually_t_le_one] with
    σ hT hp ht i j k hij hik hjk
  exact (arith_sq σ.t_pos ht rfl (by norm_num) (by norm_num) (hT i j k hij hik hjk).2
    ((cov_guard_bounds σ).2.1 i j k hij hik hjk) (cov_G_sum_U_le σ i j) (hp i).1
    (E_G_mul_sum_U_sub_sq_le_of σ i j k ht ((half_pos σ.t_pos).trans_le (hp i).1))).trans_eq
      (by norm_num)

/-- (7) The conditional square bound. -/
theorem EH_sum_U_sub_one_sq_le : ∀ᶠ σ in smallT, ∀ i j : Fin 3, i ≠ j →
    σ.EH (fun x => (∑ a, σ.U i j a x - 1) ^ 2) ≤ 54096 * σ.t := by
  filter_upwards [E_G_mul_sum_U_sub_sq_le, eventually_pr_bounds, eventually_E_H_bounds,
    eventually_t_le_one] with σ hQ hp hH ht i j hij
  have hc := cov_guard_bounds σ
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num)
  have hHpos : 0 < bernExp σ.p σ.H :=
    (div_pos (pow_pos σ.t_pos 3) (by norm_num) : 0 < σ.t ^ 3 / 16).trans_le hH.1
  exact (arith_cond σ.t_pos ht (by norm_num) (by norm_num) (σ.pr_nonneg i) (hp i).2
    (hQ i j k hij hki.symm hkj.symm) ((le_abs_self _).trans (hc.1 i k hki.symm))
    (cov_G_sum_U_le σ i j) (hc.2.1 i j k hij hki.symm hkj.symm) hH.1
    (EH_sum_U_sub_one_sq_le_of σ hij hki.symm hkj.symm ht hHpos)).trans_eq (by norm_num)

/-- (8) **The test estimate.** -/
theorem abs_EH_B_sub_U_mul_le : ∀ᶠ σ in smallT, ∀ i j a : Fin 3, i ≠ j →
    ∀ J : (Fin σ.n → Bool) → ℝ, Monotone J → (∀ x, 0 ≤ J x ∧ J x ≤ 1) →
      bernCov σ.p (σ.G i) J ≤ σ.t ^ 20 →
        |σ.EH (fun x => (σ.B i j a x - σ.U i j a x) * J x)| ≤ 7536 * σ.t ^ ((1 : ℝ) / 2) := by
  filter_upwards [E_tail_le, E_G_mul_sum_U_sub_sq_le, eventually_pr_bounds, eventually_E_H_bounds,
    eventually_t_le_one] with σ hT hQ hp hH ht i j a hij J hJ hJ01 hJc
  have hc := cov_guard_bounds σ
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num)
  have hGG : bernExp σ.p (fun x => σ.G j x * σ.G k x) ≤ (4 + 6) * σ.t ^ 2 := by
    rw [σ.bernExp_G_mul]
    exact arith_GG σ.t_pos ht (by norm_num) (hp j).2 (σ.pr_nonneg k) (hp k).2
      ((le_abs_self _).trans (hc.1 j k hkj.symm))
  have hsqrt : √((4 + 6) * 1658) ≤ 129 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact (arith_test σ.t_pos ht (by norm_num) (by norm_num) (by norm_num)
    (hT i j k hij hki.symm hkj.symm).2 (hp i).2 hGG
    (bernExp_nonneg σ.isBias fun x => mul_nonneg (σ.G_mem_Icc k x).1 (sq_nonneg _))
    (hQ i j k hij hki.symm hkj.symm) (hc.2.1 i j k hij hki.symm hkj.symm) hJc
    (cov_G_U_le σ i j a) hH.1 (abs_E_H_B_sub_U_mul_le σ hij hki.symm hkj.symm ht
      ((half_pos σ.t_pos).trans_le (hp i).1) a hJ hJ01)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg σ.t_pos.le _))

end PosetLaws.Undecidability.IntegerTest
