/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.Primitive

/-!
# The projected chances on one setup: the residual (3) and the covariances (6)

Outline: GUIDE.md §6.7.

For one setup `σ` (no asymptotics), with `Pᵢⱼᵃ = P_K(Bᵢⱼᵃ - L(Gᵢ - pᵢ))`, `L = t⁻³⁰`, and
`Uᵢⱼᵃ = Pᵢⱼᵃ / pᵢ`:
* the residual (3): `E P = E B` and `0 ≤ E[(B - P) V] ≤ L Cov(Gᵢ, V)` for increasing `V`
  (`bernExp_sub_penaltyProj_mul_mem`), and its sum over the signs
  `∑ₐ E[(Bₐ - Pₐ) V] = E[(∑ₐ Bₐ) V] - pᵢ E[(∑ₐ Uₐ) V]`;
* (6) on one setup: the leakage `E[P (1 - Gⱼ)] ≤ L Cov(Gᵢ, Gⱼ)`; `Cov(Gᵢ, Uᵢⱼᵃ) ≤ t³⁰/4`
  (`bernCov_guardAverage_self_le`); and `Cov(V, Uᵢⱼᵃ) ≤ Cov(V, Bᵢⱼᵃ)/pᵢ` for increasing `V`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube PosetLaws.Tools

namespace Proj

variable (σ : Setup)

/-! ### The residual (3) -/

/-- The residual (3): `0 ≤ E[(B - P) V] ≤ L Cov(Gᵢ, V)` for increasing `V`. -/
theorem residual_mem (i j a : Fin 3) {V : (Fin σ.n → Bool) → ℝ} (hV : Monotone V) :
    bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * V x) ∈
      Set.Icc 0 (σ.L * bernCov σ.p (σ.G i) V) :=
  bernExp_sub_penaltyProj_mul_mem σ.fullSupport (σ.monotone_G i) σ.L_pos.le (σ.monotone_B i j a) hV

/-- The projection keeps the mean. -/
theorem E_P (i j a : Fin 3) : bernExp σ.p (σ.P i j a) = bernExp σ.p (σ.B i j a) :=
  bernExp_penaltyProj σ.fullSupport (σ.G i) σ.L _

/-- The lower sign of the residual (3). -/
theorem residual_nonneg (i j a : Fin 3) {V : (Fin σ.n → Bool) → ℝ} (hV : Monotone V) :
    0 ≤ bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * V x) :=
  (residual_mem σ i j a hV).1

/-- The upper sign of the residual (3). -/
theorem residual_le (i j a : Fin 3) {V : (Fin σ.n → Bool) → ℝ} (hV : Monotone V) :
    bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * V x) ≤ σ.L * bernCov σ.p (σ.G i) V :=
  (residual_mem σ i j a hV).2

/-- `pᵢ Uᵢⱼᵃ = Pᵢⱼᵃ` for `pᵢ > 0`. -/
theorem pr_mul_U (i j a : Fin 3) (hp : 0 < σ.pr i) (x : Fin σ.n → Bool) :
    σ.pr i * σ.U i j a x = σ.P i j a x :=
  mul_div_cancel₀ _ hp.ne'

/-- `pᵢ ∑ₐ Uᵢⱼᵃ = ∑ₐ Pᵢⱼᵃ` for `pᵢ > 0`. -/
theorem pr_mul_sum_U (i j : Fin 3) (hp : 0 < σ.pr i) (x : Fin σ.n → Bool) :
    σ.pr i * ∑ a, σ.U i j a x = ∑ a, σ.P i j a x := by
  simp only [mul_sum, pr_mul_U σ i j _ hp x]

/-- The residuals summed over the signs. -/
theorem sum_E_residual_eq (i j : Fin 3) (hp : 0 < σ.pr i) (V : (Fin σ.n → Bool) → ℝ) :
    ∑ a, bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * V x) =
      bernExp σ.p (fun x => (∑ a, σ.B i j a x) * V x) -
        σ.pr i * bernExp σ.p (fun x => (∑ a, σ.U i j a x) * V x) := by
  rw [← bernExp_finset_sum, ← bernExp_const_mul, ← bernExp_sub]
  refine bernExp_congr _ fun x => ?_
  rw [← sum_mul, sum_sub_distrib, ← pr_mul_sum_U σ i j hp x]
  ring

/-- `E Uᵢⱼᵃ = E Pᵢⱼᵃ / pᵢ`. -/
theorem E_U (i j a : Fin 3) : bernExp σ.p (σ.U i j a) = bernExp σ.p (σ.P i j a) / σ.pr i := by
  rw [div_eq_inv_mul, ← bernExp_const_mul]
  exact bernExp_congr _ fun x => div_eq_inv_mul _ _

/-- `E[Uᵢⱼᵃ φ] = E[Pᵢⱼᵃ φ] / pᵢ`. -/
theorem E_U_mul (i j a : Fin 3) (φ : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun x => σ.U i j a x * φ x) =
      bernExp σ.p (fun x => σ.P i j a x * φ x) / σ.pr i := by
  rw [div_eq_inv_mul, ← bernExp_const_mul]
  exact bernExp_congr _ fun x => by
    rw [show σ.U i j a x = σ.P i j a x / σ.pr i from rfl]
    ring

/-- `Cov(V, Uᵢⱼᵃ) = Cov(V, Pᵢⱼᵃ) / pᵢ`. -/
theorem cov_U (i j a : Fin 3) (V : (Fin σ.n → Bool) → ℝ) :
    bernCov σ.p V (σ.U i j a) = bernCov σ.p V (σ.P i j a) / σ.pr i := by
  rw [div_eq_inv_mul, ← bernCov_const_mul_right]
  exact congrArg (bernCov σ.p V) (funext fun x => div_eq_inv_mul _ _)

/-! ### (6) on one setup -/

/-- Leakage: `E[P (1 - Gⱼ)] = E[(B - P) Gⱼ] ≤ L Cov(Gᵢ, Gⱼ)`. -/
theorem E_P_mul_one_sub_G_le (i j a : Fin 3) :
    bernExp σ.p (fun x => σ.P i j a x * (1 - σ.G j x)) ≤ σ.L * bernCov σ.p (σ.G i) (σ.G j) := by
  have e : bernExp σ.p (fun x => σ.P i j a x * (1 - σ.G j x)) =
      bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * σ.G j x) +
        (bernExp σ.p (σ.P i j a) - bernExp σ.p (σ.B i j a)) := by
    rw [← bernExp_sub, ← bernExp_add]
    exact bernExp_congr _ fun x => by linear_combination -σ.B_mul_G_right i j a x
  rw [e, E_P, sub_self, add_zero]
  exact residual_le σ i j a (σ.monotone_G j)

/-- The own-guard covariance: `Cov(Gᵢ, U) ≤ 1/(4L) = t³⁰/4`. -/
theorem cov_G_U_le (i j a : Fin 3) : bernCov σ.p (σ.G i) (σ.U i j a) ≤ σ.t ^ 30 / 4 := by
  rcases (σ.pr_nonneg i).eq_or_lt with h | h
  · rw [cov_U, ← h, div_zero]
    exact div_nonneg (pow_pos σ.t_pos 30).le zero_le_four
  · rw [bernCov_comm]
    refine (bernCov_guardAverage_self_le σ.fullSupport h σ.L_pos (fun x => (σ.G_mem_Icc i x).2)
      (fun x => (σ.B_mem_Icc i j a x).1) (σ.B_le_G i j a)).trans_eq ?_
    rw [Setup.L]
    field_simp

/-- The own-guard covariance of the sum over the signs: `Cov(Gᵢ, ∑ₐ Uᵢⱼᵃ) ≤ 3 t³⁰/4`. -/
theorem cov_G_sum_U_le (i j : Fin 3) :
    bernCov σ.p (σ.G i) (fun x => ∑ a, σ.U i j a x) ≤ 3 * (σ.t ^ 30 / 4) := by
  rw [bernCov_finset_sum_right, Fin.sum_univ_three]
  linarith [cov_G_U_le σ i j 0, cov_G_U_le σ i j 1, cov_G_U_le σ i j 2]

/-- `Cov(u, Uᵢⱼᵃ) ≤ Cov(u, Bᵢⱼᵃ) / pᵢ` for increasing `u`. -/
theorem cov_U_le_cov_B (i j a : Fin 3) {u : (Fin σ.n → Bool) → ℝ} (hu : Monotone u) :
    bernCov σ.p u (σ.U i j a) ≤ bernCov σ.p u (σ.B i j a) / σ.pr i := by
  rw [cov_U, bernCov_comm, bernCov_comm _ u]
  exact div_le_div_of_nonneg_right (bernCov_penaltyProj_le σ.fullSupport (σ.monotone_G i)
    σ.L_pos.le (σ.monotone_B i j a) hu) (σ.pr_nonneg i)

end Proj

end PosetLaws.Undecidability.IntegerTest
