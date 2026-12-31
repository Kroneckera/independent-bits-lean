/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.ProjectionsResidual

/-!
# The projected chances on one setup: the square bound (7) and the test bound (8)

Outline: GUIDE.md §6.7.

For one setup `σ` and types `i, j, k` (no asymptotics), with `U = ∑ₐ Uᵢⱼᵃ`, the count tail
`T = E[Gₖ |∑ₐ Bᵢⱼᵃ - Gᵢ Gⱼ|]` and covariances with the own guard `Gᵢ`:
* (7): `E[Gₖ (U - Gⱼ)²] ≤ (4T + 3L Cov(Gᵢ, GⱼGₖ) + 3 Cov(Gᵢ, GⱼGₖ) + Cov(Gᵢ, U)) / pᵢ`, from the
  residual (3) at `GⱼGₖ` (upper sign) and at `U Gₖ` (lower sign); and the conditional form
  `E_H[(U - 1)²] ≤ (pᵢ E[Gₖ (U - Gⱼ)²] + 9 Cov(Gᵢ, Gₖ) + 6 Cov(Gᵢ, U) + Cov(Gᵢ, GⱼGₖ)) / E H`;
* (8): for an increasing `[0,1]`-valued test `J`, `|E[H (Bᵢⱼᵃ - Uᵢⱼᵃ) J]|` is at most
  `T + pᵢ √(E[GⱼGₖ] E[Gₖ (U - Gⱼ)²]) + 2 Cov(Gᵢ, GⱼGₖ) + 2 Cov(Gᵢ, J) + Cov(Gᵢ, Uᵢⱼᵃ)`, from
  the sum of the three nonnegative residuals against `GⱼGₖ J`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest

open Finset BernoulliCube

namespace Proj

variable (σ : Setup)

/-! ### (7) on one setup -/

/-- (3) tested at `Gⱼ Gₖ`, summed over the signs. -/
theorem pr_mul_E_GG_le (i j k : Fin 3) (hp : 0 < σ.pr i) :
    σ.pr i * bernExp σ.p (fun x => σ.G j x * σ.G k x) ≤
      σ.pr i * bernExp σ.p (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) +
      bernExp σ.p (fun x => σ.G k x * |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) +
      3 * σ.L * bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) := by
  have hres := sum_le_sum fun a (_ : a ∈ univ) => residual_le σ i j a (σ.monotone_G_mul j k)
  rw [sum_E_residual_eq σ i j hp, Fin.sum_const, nsmul_eq_mul, Nat.cast_ofNat] at hres
  have hA : bernExp σ.p (fun x => (∑ a, σ.B i j a x) * (σ.G j x * σ.G k x)) =
      bernExp σ.p (fun x => (∑ a, σ.B i j a x - σ.G i x * σ.G j x) * (σ.G j x * σ.G k x)) +
        bernExp σ.p (fun x => σ.G i x * (σ.G j x * σ.G k x)) := by
    rw [← bernExp_add]
    exact bernExp_congr _ fun x => by linear_combination (σ.G i x * σ.G k x) * σ.G_mul_self j x
  have hT : 0 ≤ bernExp σ.p (fun x => σ.G k x * |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) +
      bernExp σ.p (fun x => (∑ a, σ.B i j a x - σ.G i x * σ.G j x) * (σ.G j x * σ.G k x)) := by
    rw [← bernExp_add]
    refine bernExp_nonneg σ.isBias fun x => ?_
    obtain ⟨hj0, hj1⟩ := σ.G_mem_Icc j x
    have hk0 := (σ.G_mem_Icc k x).1
    have hD := neg_le_iff_add_nonneg.1 (neg_abs_le (∑ a, σ.B i j a x - σ.G i x * σ.G j x))
    nlinarith [mul_nonneg hD (mul_nonneg hj0 hk0),
      mul_nonneg (abs_nonneg (∑ a, σ.B i j a x - σ.G i x * σ.G j x))
        (mul_nonneg hk0 (sub_nonneg.2 hj1))]
  have hc := bernCov_nonneg σ.isBias (σ.monotone_G i) (σ.monotone_G_mul j k)
  linarith [σ.bernExp_G_mul i fun x => σ.G j x * σ.G k x]

/-- (3) tested at `U Gₖ`, summed over the signs. -/
theorem pr_mul_E_sq_le (i j k : Fin 3) (ht : σ.t ≤ 1) (hp : 0 < σ.pr i) :
    σ.pr i * bernExp σ.p (fun x => (∑ a, σ.U i j a x) ^ 2 * σ.G k x) ≤
      σ.pr i * bernExp σ.p (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) +
      3 * bernExp σ.p (fun x => σ.G k x * |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) +
      bernCov σ.p (σ.G i) (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) := by
  have hV : Monotone fun x => (∑ a, σ.U i j a x) * σ.G k x :=
    (σ.monotone_sum_U i j univ).mul (σ.monotone_G k) (fun x => (σ.sum_U_mem_Icc ht i j univ x).1)
      fun x => (σ.G_mem_Icc k x).1
  have hsq : bernExp σ.p (fun x => (∑ a, σ.U i j a x) * ((∑ b, σ.U i j b x) * σ.G k x)) =
      bernExp σ.p (fun x => (∑ a, σ.U i j a x) ^ 2 * σ.G k x) :=
    bernExp_congr _ fun x => by ring
  have hres := sum_nonneg fun a (_ : a ∈ univ) => residual_nonneg σ i j a hV
  rw [sum_E_residual_eq σ i j hp, hsq] at hres
  have hA : bernExp σ.p (fun x => (∑ a, σ.B i j a x) * ((∑ b, σ.U i j b x) * σ.G k x)) =
      bernExp σ.p (fun x => (∑ a, σ.B i j a x - σ.G i x * σ.G j x) *
        ((∑ b, σ.U i j b x) * σ.G k x)) +
        bernExp σ.p (fun x => σ.G i x * ((∑ b, σ.U i j b x) * (σ.G j x * σ.G k x))) := by
    rw [← bernExp_add]
    exact bernExp_congr _ fun x => by ring
  have hX : bernExp σ.p (fun x => (∑ a, σ.B i j a x - σ.G i x * σ.G j x) *
      ((∑ b, σ.U i j b x) * σ.G k x)) ≤
      3 * bernExp σ.p (fun x => σ.G k x * |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) := by
    rw [← bernExp_const_mul]
    refine bernExp_mono σ.isBias fun x => ?_
    obtain ⟨hU0, hU3⟩ := σ.sum_U_mem_Icc ht i j univ x
    have hG0 := (σ.G_mem_Icc k x).1
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self (∑ a, σ.B i j a x - σ.G i x * σ.G j x)))
        (mul_nonneg hU0 hG0),
      mul_nonneg (abs_nonneg (∑ a, σ.B i j a x - σ.G i x * σ.G j x))
        (mul_nonneg hG0 (sub_nonneg.2 hU3))]
  linarith [σ.bernExp_G_mul i fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)]

/-- `Cov(Gᵢ, U GⱼGₖ) ≤ Cov(Gᵢ, U) + 3 Cov(Gᵢ, GⱼGₖ)` for `U = ∑ₐ Uᵢⱼᵃ ∈ [0, 3]`. -/
theorem cov_G_sum_U_mul_GG_le (i j k : Fin 3) (ht : σ.t ≤ 1) :
    bernCov σ.p (σ.G i) (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) ≤
      bernCov σ.p (σ.G i) (fun x => ∑ a, σ.U i j a x) +
        3 * bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) := by
  have h := bernCov_mul_le_right σ.isBias (X := fun x => 1 / 3 * ∑ a, σ.U i j a x)
    (fun _ _ h => mul_le_mul_of_nonneg_left (σ.monotone_sum_U i j univ h) (by norm_num))
    (σ.monotone_G_mul j k) (σ.monotone_G i)
    (fun x => ⟨mul_nonneg (by norm_num) (σ.sum_U_mem_Icc ht i j univ x).1,
      by linarith [(σ.sum_U_mem_Icc ht i j univ x).2]⟩)
    (fun x => unitInterval.mul_mem (σ.G_mem_Icc j x) (σ.G_mem_Icc k x))
  have e : bernCov σ.p (σ.G i) (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) =
      3 * bernCov σ.p (σ.G i) (fun x => 1 / 3 * (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) := by
    rw [← bernCov_const_mul_right]
    exact congrArg (bernCov σ.p (σ.G i)) (funext fun x => by ring)
  rw [bernCov_const_mul_right] at h
  linarith

/-- (7) on one setup. -/
theorem E_G_mul_sum_U_sub_sq_le_of (i j k : Fin 3) (ht : σ.t ≤ 1) (hp : 0 < σ.pr i) :
    bernExp σ.p (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) ≤
      (4 * bernExp σ.p (fun x => σ.G k x * |∑ a, σ.B i j a x - σ.G i x * σ.G j x|) +
        3 * σ.L * bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) +
        3 * bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) +
        bernCov σ.p (σ.G i) (fun x => ∑ a, σ.U i j a x)) / σ.pr i := by
  have hE : bernExp σ.p (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) =
      bernExp σ.p (fun x => (∑ a, σ.U i j a x) ^ 2 * σ.G k x) -
        2 * bernExp σ.p (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) +
        bernExp σ.p (fun x => σ.G j x * σ.G k x) := by
    rw [← bernExp_const_mul, ← bernExp_sub, ← bernExp_add]
    exact bernExp_congr _ fun x => by linear_combination σ.G k x * σ.G_mul_self j x
  rw [hE, le_div_iff₀ hp]
  linarith [pr_mul_E_GG_le σ i j k hp, pr_mul_E_sq_le σ i j k ht hp,
    cov_G_sum_U_mul_GG_le σ i j k ht]

/-- On all three guards `(U - 1)² = Gₖ (U - Gⱼ)²`. -/
theorem E_H_mul_sum_U_sub_one_sq_le {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bernExp σ.p (fun x => σ.H x * (∑ a, σ.U i j a x - 1) ^ 2) ≤
      bernExp σ.p (fun x => σ.G i x * (σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2)) := by
  refine bernExp_mono σ.isBias fun x => ?_
  rw [σ.H_eq_mul hij hik hjk x]
  have hik0 := mul_nonneg (σ.G_mem_Icc i x).1 (σ.G_mem_Icc k x).1
  rcases σ.G_eq_zero_or_one j x with h | h <;> rw [h] <;>
    nlinarith [mul_nonneg hik0 (sq_nonneg (∑ a, σ.U i j a x)),
      mul_nonneg hik0 (sq_nonneg (∑ a, σ.U i j a x - 1))]

/-- The own-guard covariance of `Gₖ (U - Gⱼ)²`. -/
theorem cov_G_G_mul_sum_U_sub_sq_le (i j k : Fin 3) (ht : σ.t ≤ 1) :
    bernCov σ.p (σ.G i) (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) ≤
      9 * bernCov σ.p (σ.G i) (σ.G k) + 6 * bernCov σ.p (σ.G i) (fun x => ∑ a, σ.U i j a x) +
        bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) := by
  obtain ⟨v, hv⟩ : ∃ v : (Fin σ.n → Bool) → ℝ, ∀ x, v x = (1 / 3 : ℝ) * ∑ a, σ.U i j a x :=
    ⟨_, fun _ => rfl⟩
  have hvm : Monotone v := fun x y h => by
    rw [hv, hv]
    exact mul_le_mul_of_nonneg_left (σ.monotone_sum_U i j univ h) (by norm_num)
  have hv01 : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := fun x => by
    obtain ⟨h₁, h₂⟩ := σ.sum_U_mem_Icc ht i j univ x
    rw [hv]
    constructor <;> linarith
  have hG := σ.monotone_G i
  have c₁ := bernCov_mul_le_right σ.isBias hvm hvm hG hv01 hv01
  have c₂ := bernCov_mul_le_right σ.isBias (Y := fun x => v x * v x) (σ.monotone_G k)
    (hvm.mul hvm (fun x => (hv01 x).1) fun x => (hv01 x).1) hG (σ.G_mem_Icc k)
    fun x => unitInterval.mul_mem (hv01 x) (hv01 x)
  have e₁ : bernCov σ.p (σ.G i) v =
      1 / 3 * bernCov σ.p (σ.G i) (fun x => ∑ a, σ.U i j a x) := by
    rw [← bernCov_const_mul_right]
    exact congrArg (bernCov σ.p (σ.G i)) (funext hv)
  have e₂ : bernCov σ.p (σ.G i) (fun x => σ.G k x * (∑ a, σ.U i j a x) ^ 2) =
      9 * bernCov σ.p (σ.G i) (fun x => σ.G k x * (v x * v x)) := by
    rw [← bernCov_const_mul_right]
    exact congrArg (bernCov σ.p (σ.G i)) (funext fun x => by rw [hv]; ring)
  have e₃ : bernCov σ.p (σ.G i) (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) =
      bernCov σ.p (σ.G i) (fun x => σ.G k x * (∑ a, σ.U i j a x) ^ 2) -
        2 * bernCov σ.p (σ.G i) (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) +
        bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) := by
    rw [← bernCov_const_mul_right, ← bernCov_sub_right, ← bernCov_add_right]
    exact congrArg (bernCov σ.p (σ.G i))
      (funext fun x => by linear_combination σ.G k x * σ.G_mul_self j x)
  have h₄ : 0 ≤ bernCov σ.p (σ.G i) (fun x => (∑ a, σ.U i j a x) * (σ.G j x * σ.G k x)) :=
    bernCov_nonneg σ.isBias hG ((σ.monotone_sum_U i j univ).mul (σ.monotone_G_mul j k)
      (fun x => (σ.sum_U_mem_Icc ht i j univ x).1)
      fun x => mul_nonneg (σ.G_mem_Icc j x).1 (σ.G_mem_Icc k x).1)
  linarith

/-- (7), conditional, on one setup. -/
theorem EH_sum_U_sub_one_sq_le_of {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : σ.t ≤ 1) (hH : 0 < bernExp σ.p σ.H) :
    σ.EH (fun x => (∑ a, σ.U i j a x - 1) ^ 2) ≤
      (σ.pr i * bernExp σ.p (fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2) +
        9 * bernCov σ.p (σ.G i) (σ.G k) + 6 * bernCov σ.p (σ.G i) (fun x => ∑ a, σ.U i j a x) +
        bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x)) / bernExp σ.p σ.H := by
  refine div_le_div_of_nonneg_right ?_ hH.le
  linarith [E_H_mul_sum_U_sub_one_sq_le σ hij hik hjk, cov_G_G_mul_sum_U_sub_sq_le σ i j k ht,
    σ.bernExp_G_mul i fun x => σ.G k x * (∑ a, σ.U i j a x - σ.G j x) ^ 2]

/-! ### (8) on one setup -/

/-- The count tail against `GⱼGₖ J`. -/
theorem abs_E_sum_B_sub_mul_le (i j k : Fin 3) {J : (Fin σ.n → Bool) → ℝ}
    (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    |bernExp σ.p (fun x => (∑ b, σ.B i j b x - σ.G i x * σ.G j x) * (σ.G j x * σ.G k x * J x))| ≤
      bernExp σ.p (fun x => σ.G k x * |∑ b, σ.B i j b x - σ.G i x * σ.G j x|) := by
  refine abs_bernExp_le σ.isBias fun x => ?_
  obtain ⟨hJ0, hJ1⟩ := hJ01 x
  obtain ⟨hj0, hj1⟩ := σ.G_mem_Icc j x
  have hk0 := (σ.G_mem_Icc k x).1
  rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hj0 hk0) hJ0)]
  nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (∑ b, σ.B i j b x - σ.G i x * σ.G j x)) hk0)
    (sub_nonneg.2 ((mul_le_of_le_one_left hJ0 hj1).trans hJ1))]

/-- Cauchy–Schwarz with the square bound. -/
theorem abs_E_one_sub_sum_U_mul_le (i j k : Fin 3) {J : (Fin σ.n → Bool) → ℝ}
    (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    |bernExp σ.p (fun x => (1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x))| ≤
      √(bernExp σ.p (fun x => σ.G j x * σ.G k x) *
        bernExp σ.p (fun x => σ.G k x * (∑ b, σ.U i j b x - σ.G j x) ^ 2)) := by
  apply Real.abs_le_sqrt
  have hGG : ∀ x, σ.G j x * σ.G k x * (σ.G j x * σ.G k x) = σ.G j x * σ.G k x := fun x => by
    linear_combination σ.G k x ^ 2 * σ.G_mul_self j x + σ.G j x * σ.G_mul_self k x
  have cs := bernExp_mul_sq_le σ.isBias (fun x => σ.G j x * σ.G k x)
    (fun x => (1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x))
  have e₁ : bernExp σ.p (fun x => σ.G j x * σ.G k x *
      ((1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x))) =
      bernExp σ.p (fun x => (1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x)) :=
    bernExp_congr _ fun x => by linear_combination (1 - ∑ b, σ.U i j b x) * J x * hGG x
  have e₂ : bernExp σ.p (fun x => (σ.G j x * σ.G k x) ^ 2) =
      bernExp σ.p (fun x => σ.G j x * σ.G k x) :=
    bernExp_congr _ fun x => by rw [sq, hGG]
  rw [e₁, e₂] at cs
  have h₃ : bernExp σ.p (fun x => ((1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x)) ^ 2) ≤
      bernExp σ.p (fun x => σ.G k x * (∑ b, σ.U i j b x - σ.G j x) ^ 2) :=
    bernExp_mono σ.isBias fun x => by
      obtain ⟨hJ0, hJ1⟩ := hJ01 x
      obtain ⟨hk0, -⟩ := σ.G_mem_Icc k x
      set u := ∑ b, σ.U i j b x
      have e : σ.G k x * (u - σ.G j x) ^ 2 =
          σ.G j x * σ.G k x * (1 - u) ^ 2 + σ.G k x * (1 - σ.G j x) * u ^ 2 := by
        linear_combination σ.G k x * σ.G_mul_self j x
      have e' : ((1 - u) * (σ.G j x * σ.G k x * J x)) ^ 2 =
          σ.G j x * σ.G k x * (1 - u) ^ 2 * J x ^ 2 := by
        linear_combination (1 - u) ^ 2 * J x ^ 2 * hGG x
      rw [e, e']
      linarith [mul_nonneg (mul_nonneg (mul_nonneg (σ.G_mem_Icc j x).1 hk0) (sq_nonneg (1 - u)))
        (sub_nonneg.2 (pow_le_one₀ hJ0 hJ1 : J x ^ 2 ≤ 1)),
        mul_nonneg (mul_nonneg hk0 (sub_nonneg.2 (σ.G_mem_Icc j x).2)) (sq_nonneg u)]
  exact cs.trans (mul_le_mul_of_nonneg_left h₃ (bernExp_nonneg σ.isBias fun x =>
    mul_nonneg (σ.G_mem_Icc j x).1 (σ.G_mem_Icc k x).1))

/-- `Cov(Gᵢ, GⱼGₖ J) ≤ Cov(Gᵢ, GⱼGₖ) + Cov(Gᵢ, J)`. -/
theorem cov_G_GGJ_le (i j k : Fin 3) {J : (Fin σ.n → Bool) → ℝ} (hJ : Monotone J)
    (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x * J x) ≤
      bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) + bernCov σ.p (σ.G i) J :=
  bernCov_mul_le_right σ.isBias (σ.monotone_G_mul j k) hJ (σ.monotone_G i)
    (fun x => unitInterval.mul_mem (σ.G_mem_Icc j x) (σ.G_mem_Icc k x)) hJ01

/-- The sum of the three residuals against `Gⱼ Gₖ J`. -/
theorem sum_residual_eq (i j k : Fin 3) (hp : 0 < σ.pr i) (J : (Fin σ.n → Bool) → ℝ) :
    ∑ b, bernExp σ.p (fun x => (σ.B i j b x - σ.P i j b x) * (σ.G j x * σ.G k x * J x)) =
      bernExp σ.p (fun x => (∑ b, σ.B i j b x - σ.G i x * σ.G j x) * (σ.G j x * σ.G k x * J x)) +
      σ.pr i * bernExp σ.p (fun x => (1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x)) +
      bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x * J x) := by
  have hR1 : bernExp σ.p (fun x => (∑ b, σ.B i j b x - σ.G i x * σ.G j x) *
      (σ.G j x * σ.G k x * J x)) =
      bernExp σ.p (fun x => (∑ b, σ.B i j b x) * (σ.G j x * σ.G k x * J x)) -
        bernExp σ.p (fun x => σ.G i x * (σ.G j x * σ.G k x * J x)) := by
    rw [← bernExp_sub]
    exact bernExp_congr _ fun x => by
      linear_combination (-(σ.G i x * σ.G k x * J x)) * σ.G_mul_self j x
  have hR2 : bernExp σ.p (fun x => (1 - ∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x)) =
      bernExp σ.p (fun x => σ.G j x * σ.G k x * J x) -
        bernExp σ.p (fun x => (∑ b, σ.U i j b x) * (σ.G j x * σ.G k x * J x)) := by
    rw [← bernExp_sub]
    exact bernExp_congr _ fun x => by ring
  rw [sum_E_residual_eq σ i j hp, hR1, hR2, σ.bernExp_G_mul]
  ring

/-- The sum of the three residuals against `Gⱼ Gₖ J` is small. -/
theorem sum_residual_le (i j k : Fin 3) (hp : 0 < σ.pr i) {J : (Fin σ.n → Bool) → ℝ}
    (hJ : Monotone J) (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    ∑ b, bernExp σ.p (fun x => (σ.B i j b x - σ.P i j b x) * (σ.G j x * σ.G k x * J x)) ≤
      bernExp σ.p (fun x => σ.G k x * |∑ b, σ.B i j b x - σ.G i x * σ.G j x|) +
      σ.pr i * √(bernExp σ.p (fun x => σ.G j x * σ.G k x) *
        bernExp σ.p (fun x => σ.G k x * (∑ b, σ.U i j b x - σ.G j x) ^ 2)) +
      bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) + bernCov σ.p (σ.G i) J := by
  have h3 := (le_abs_self _).trans (abs_E_sum_B_sub_mul_le σ i j k hJ01)
  have h5 := (le_abs_self _).trans (abs_E_one_sub_sum_U_mul_le σ i j k hJ01)
  rw [sum_residual_eq σ i j k hp J]
  linarith [mul_le_mul_of_nonneg_left h5 (σ.pr_nonneg i), cov_G_GGJ_le σ i j k hJ hJ01]

/-- `E[H (Bᵢⱼᵃ - Uᵢⱼᵃ) J]` is the residual against `GⱼGₖ J` minus `Cov(Gᵢ, Uᵢⱼᵃ GⱼGₖ J)`. -/
theorem E_H_B_sub_U_mul_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : 0 < σ.pr i) (a : Fin 3) (J : (Fin σ.n → Bool) → ℝ) :
    bernExp σ.p (fun x => σ.H x * ((σ.B i j a x - σ.U i j a x) * J x)) =
      bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * (σ.G j x * σ.G k x * J x)) -
        bernCov σ.p (σ.G i) (fun x => σ.U i j a x * (σ.G j x * σ.G k x * J x)) := by
  have e : bernExp σ.p (fun x => σ.H x * ((σ.B i j a x - σ.U i j a x) * J x)) =
      bernExp σ.p (fun x => (σ.B i j a x - σ.P i j a x) * (σ.G j x * σ.G k x * J x)) +
        σ.pr i * bernExp σ.p (fun x => σ.U i j a x * (σ.G j x * σ.G k x * J x)) -
        bernExp σ.p (fun x => σ.G i x * (σ.U i j a x * (σ.G j x * σ.G k x * J x))) := by
    rw [← bernExp_const_mul, ← bernExp_add, ← bernExp_sub]
    refine bernExp_congr _ fun x => ?_
    rw [σ.H_eq_mul hij hik hjk x, ← pr_mul_U σ i j a hp x]
    linear_combination (σ.G j x * σ.G k x * J x) * σ.B_mul_G_left i j a x
  rw [e, σ.bernExp_G_mul]
  ring

/-- `0 ≤ Cov(Gᵢ, Uᵢⱼᵃ GⱼGₖ J) ≤ Cov(Gᵢ, Uᵢⱼᵃ) + Cov(Gᵢ, GⱼGₖ) + Cov(Gᵢ, J)`. -/
theorem cov_G_U_GGJ_mem (i j k a : Fin 3) (ht : σ.t ≤ 1) {J : (Fin σ.n → Bool) → ℝ}
    (hJ : Monotone J) (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    0 ≤ bernCov σ.p (σ.G i) (fun x => σ.U i j a x * (σ.G j x * σ.G k x * J x)) ∧
      bernCov σ.p (σ.G i) (fun x => σ.U i j a x * (σ.G j x * σ.G k x * J x)) ≤
        bernCov σ.p (σ.G i) (σ.U i j a) + bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) +
          bernCov σ.p (σ.G i) J := by
  have hV01 : ∀ x, 0 ≤ σ.G j x * σ.G k x * J x ∧ σ.G j x * σ.G k x * J x ≤ 1 := fun x =>
    unitInterval.mul_mem (unitInterval.mul_mem (σ.G_mem_Icc j x) (σ.G_mem_Icc k x)) (hJ01 x)
  have hV : Monotone fun x => σ.G j x * σ.G k x * J x :=
    (σ.monotone_G_mul j k).mul hJ (fun x => mul_nonneg (σ.G_mem_Icc j x).1 (σ.G_mem_Icc k x).1)
      fun x => (hJ01 x).1
  refine ⟨bernCov_nonneg σ.isBias (σ.monotone_G i) ((σ.monotone_U i j a).mul hV
    (fun x => (σ.U_mem_Icc ht i j a x).1) fun x => (hV01 x).1), ?_⟩
  linarith [bernCov_mul_le_right σ.isBias (σ.monotone_U i j a) hV (σ.monotone_G i)
    (σ.U_mem_Icc ht i j a) hV01, cov_G_GGJ_le σ i j k hJ hJ01]

/-- (8) on one setup, before conditioning. -/
theorem abs_E_H_B_sub_U_mul_le {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : σ.t ≤ 1) (hp : 0 < σ.pr i) (a : Fin 3) {J : (Fin σ.n → Bool) → ℝ}
    (hJ : Monotone J) (hJ01 : ∀ x, 0 ≤ J x ∧ J x ≤ 1) :
    |bernExp σ.p (fun x => σ.H x * ((σ.B i j a x - σ.U i j a x) * J x))| ≤
      bernExp σ.p (fun x => σ.G k x * |∑ b, σ.B i j b x - σ.G i x * σ.G j x|) +
      σ.pr i * √(bernExp σ.p (fun x => σ.G j x * σ.G k x) *
        bernExp σ.p (fun x => σ.G k x * (∑ b, σ.U i j b x - σ.G j x) ^ 2)) +
      2 * bernCov σ.p (σ.G i) (fun x => σ.G j x * σ.G k x) + 2 * bernCov σ.p (σ.G i) J +
      bernCov σ.p (σ.G i) (σ.U i j a) := by
  have hV : Monotone fun x => σ.G j x * σ.G k x * J x :=
    (σ.monotone_G_mul j k).mul hJ (fun x => mul_nonneg (σ.G_mem_Icc j x).1 (σ.G_mem_Icc k x).1)
      fun x => (hJ01 x).1
  have hR : ∀ b,
      0 ≤ bernExp σ.p (fun x => (σ.B i j b x - σ.P i j b x) * (σ.G j x * σ.G k x * J x)) :=
    fun b => residual_nonneg σ i j b hV
  have f1 := single_le_sum (fun b _ => hR b) (mem_univ a)
  obtain ⟨hC0, hC1⟩ := cov_G_U_GGJ_mem σ i j k a ht hJ hJ01
  have hT := bernExp_nonneg σ.isBias fun x =>
    mul_nonneg (σ.G_mem_Icc k x).1 (abs_nonneg (∑ b, σ.B i j b x - σ.G i x * σ.G j x))
  have hS := mul_nonneg (σ.pr_nonneg i) (Real.sqrt_nonneg (bernExp σ.p
    (fun x => σ.G j x * σ.G k x) *
      bernExp σ.p (fun x => σ.G k x * (∑ b, σ.U i j b x - σ.G j x) ^ 2)))
  have hGG := bernCov_nonneg σ.isBias (σ.monotone_G i) (σ.monotone_G_mul j k)
  have hJc := bernCov_nonneg σ.isBias (σ.monotone_G i) hJ
  have hU := bernCov_nonneg σ.isBias (σ.monotone_G i) (σ.monotone_U i j a)
  rw [E_H_B_sub_U_mul_eq σ hij hik hjk hp a J, abs_le]
  constructor <;> linarith [hR a, sum_residual_le σ i j k hp hJ hJ01]

end Proj

end PosetLaws.Undecidability.IntegerTest
