/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mrdp.NumberTheory.Dioph.Coding

/-!
# Jones's code polynomial

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, codes a
candidate solution `z₀, …, z_ν` of a polynomial equation of degree at most `δ` as the base-`B`
number `c = 1 + ∑_k z_k B ^ (δ + 1) ^ k` ((3.7)). This file defines the corresponding integer
polynomial `Mrdp.Jones.codePoly δ z = 1 + ∑_k z_k X ^ (δ + 1) ^ k`, used by both of Jones's
constructions (§3, nine unknowns, and §4–§5, the universal pair `(58, 4)`), and specializes the
coefficient extraction of `Mrdp.NumberTheory.Dioph.Coding` to it.

Jones's multi-indices `(i₀, …, i_ν)` with `i₀ + ⋯ + i_ν ≤ δ` are the homogeneous multi-indices
`α : Fin (ν + 2) → ℕ` with `∑ α = δ` (the finset `Finset.univ.piAntidiag δ`): `α k.succ = i_k`
and `α 0 = δ - (i₀ + ⋯ + i_ν)` is the exponent of the summand `1` of the code. Jones's
multinomial coefficient `c_α` of (3.4) is `Nat.multinomial Finset.univ α`, and his exponent
`e(α) = i₀ + i₁ (δ + 1) + ⋯ + i_ν (δ + 1) ^ ν` of (3.10) is `∑ k, α k.succ * (δ + 1) ^ k`.

## Main statements

* `Mrdp.Jones.coeff_codePoly_pow_mul_sum`: coefficient extraction ((3.10), (M5), (4.6), (D12)):
  the coefficient of `X ^ K` in `c(X) ^ δ ∑_α a_α X ^ (K - e(α))` is `∑_α c_α z ^ α a_α`.
* `Mrdp.Jones.coeff_codePoly_pow_mul_geom`: the geometric part of (4.6) and (D12).
* `Mrdp.Jones.abs_coeff_codePoly_pow_mul_le`: the coefficient bound before (M6) and (4.9).
-/

@[expose] public section

open Finset Polynomial

namespace Mrdp.Jones

/-- **Jones's code polynomial** `1 + ∑_k z_k X ^ (δ + 1) ^ k` (Jones (1982), (3.7)): its value
at `X = B` is the code `c` of the candidate solution `z`. -/
noncomputable def codePoly (δ : ℕ) {n : ℕ} (z : Fin (n + 1) → ℕ) : ℤ[X] :=
  1 + ∑ k : Fin (n + 1), C (z k : ℤ) * X ^ ((δ + 1) ^ (k : ℕ))

variable (δ : ℕ) {n : ℕ} (z : Fin (n + 1) → ℕ)

/-- The value of the code polynomial at `B` is the code `1 + ∑_k z_k B ^ (δ + 1) ^ k`. -/
theorem eval_codePoly (B : ℤ) :
    (codePoly δ z).eval B = 1 + ∑ k : Fin (n + 1), (z k : ℤ) * B ^ (δ + 1) ^ (k : ℕ) := by
  simp [codePoly, eval_finsetSum]

/-- The code polynomial has degree at most `(δ + 1) ^ n`. -/
theorem natDegree_codePoly_le : (codePoly δ z).natDegree ≤ (δ + 1) ^ n := by
  refine natDegree_add_le_of_degree_le (by simp) (natDegree_sum_le_of_forall_le _ _ ?_)
  exact fun k _ => (natDegree_C_mul_X_pow_le _ _).trans
    (Nat.pow_le_pow_right δ.succ_pos (Nat.lt_succ_iff.1 k.isLt))

/-! ### The code as a sum of monomials over `Fin (n + 2)` -/

/-- Jones's weights `(0, 1, δ + 1, …, (δ + 1) ^ n)`. -/
private def codeWeight : Fin (n + 2) → ℕ := Fin.cons 0 fun k : Fin (n + 1) => (δ + 1) ^ (k : ℕ)

/-- Jones's code coefficients `(1, z₀, …, z_n)`. -/
private def codeCoeff : Fin (n + 2) → ℤ := Fin.cons 1 fun k => (z k : ℤ)

private theorem sum_codeCoeff_mul_X_pow :
    ∑ i, C (codeCoeff z i) * X ^ codeWeight δ i = codePoly δ z := by
  simp [Fin.sum_univ_succ, codeCoeff, codeWeight, codePoly]

private theorem sum_mul_codeWeight (α : Fin (n + 2) → ℕ) :
    ∑ i, α i * codeWeight δ i = ∑ k : Fin (n + 1), α k.succ * (δ + 1) ^ (k : ℕ) := by
  simp [Fin.sum_univ_succ, codeWeight]

private theorem prod_codeCoeff_pow (α : Fin (n + 2) → ℕ) :
    ∏ i, codeCoeff z i ^ α i = ∏ k : Fin (n + 1), (z k : ℤ) ^ α k.succ := by
  simp [Fin.prod_univ_succ, codeCoeff]

private theorem sum_mul_codeWeight_le {K : ℕ} (hK : δ * (δ + 1) ^ n ≤ K) :
    ∀ α ∈ (univ.piAntidiag δ : Finset (Fin (n + 2) → ℕ)), ∑ i, α i * codeWeight δ i ≤ K :=
  fun α hα => (sum_mul_codeWeight δ α).trans_le ((Nat.sum_mul_succ_pow_le hα).trans hK)

/-! ### Coefficient extraction and the coefficient bound -/

/-- **Coefficient extraction** (Jones (1982), (3.10), (M5), (4.6), (D12)): if
`K ≥ δ (δ + 1) ^ n`, the coefficient of `X ^ K` in `c(X) ^ δ ∑_α a_α X ^ (K - e(α))` is
`∑_α c_α z ^ α a_α`. With `a = P_α` of (3.5) it is `δ! P(z)`. -/
theorem coeff_codePoly_pow_mul_sum {K : ℕ} (hK : δ * (δ + 1) ^ n ≤ K)
    (a : (Fin (n + 2) → ℕ) → ℤ) :
    (codePoly δ z ^ δ *
        ∑ α ∈ univ.piAntidiag δ,
          C (a α) * X ^ (K - ∑ k : Fin (n + 1), α k.succ * (δ + 1) ^ (k : ℕ))).coeff K =
      ∑ α ∈ univ.piAntidiag δ,
        (Nat.multinomial univ α : ℤ) * a α * ∏ k : Fin (n + 1), (z k : ℤ) ^ α k.succ := by
  have hw : Set.InjOn (fun α : Fin (n + 2) → ℕ => ∑ i, α i * codeWeight δ i)
      (univ.piAntidiag δ : Finset (Fin (n + 2) → ℕ)) := by
    simp_rw [sum_mul_codeWeight]
    exact Nat.injOn_sum_mul_succ_pow n δ
  have h := coeff_sum_C_mul_X_pow_pow_mul_sum univ (codeCoeff z) (codeWeight δ) δ hw
    (sum_mul_codeWeight_le δ hK) a
  simp only [sum_codeCoeff_mul_X_pow, sum_mul_codeWeight, prod_codeCoeff_pow] at h
  rw [h]
  exact sum_congr rfl fun α _ => by ring

/-- **The geometric part of (4.6) and (D12)**: if `K ≥ δ (δ + 1) ^ n`, the coefficient of `X ^ K`
in `c(X) ^ δ (1 + X + ⋯ + X ^ K)` is `c(1) ^ δ = ∑_α c_α z ^ α`. This cancels the summands `z` of
`z + P_α` in §4–§5. -/
theorem coeff_codePoly_pow_mul_geom {K : ℕ} (hK : δ * (δ + 1) ^ n ≤ K) :
    (codePoly δ z ^ δ * ∑ j ∈ range (K + 1), (X : ℤ[X]) ^ j).coeff K =
      ∑ α ∈ univ.piAntidiag δ,
        (Nat.multinomial univ α : ℤ) * ∏ k : Fin (n + 1), (z k : ℤ) ^ α k.succ := by
  have h := coeff_sum_C_mul_X_pow_pow_mul_geom univ (codeCoeff z) (codeWeight δ) δ
    (sum_mul_codeWeight_le δ hK)
  simpa only [sum_codeCoeff_mul_X_pow, prod_codeCoeff_pow] using h

/-- **The coefficient bound** (Jones (1982), before (M6) and before (4.9)): if every coefficient
of `D` is at most `M` in absolute value, every coefficient of `c(X) ^ δ D(X)` is at most
`c(1) ^ δ M = (1 + ∑ z_k) ^ δ M` in absolute value. -/
theorem abs_coeff_codePoly_pow_mul_le {D : ℤ[X]} {M : ℤ} (hD : ∀ j, |D.coeff j| ≤ M) (j : ℕ) :
    |(codePoly δ z ^ δ * D).coeff j| ≤ (1 + ∑ k : Fin (n + 1), (z k : ℤ)) ^ δ * M := by
  have h := abs_coeff_sum_C_mul_X_pow_pow_mul_le univ (z := codeCoeff z)
    (fun i _ => by cases i using Fin.cases <;> simp [codeCoeff]) (codeWeight δ) δ hD j
  rw [sum_codeCoeff_mul_X_pow] at h
  simpa only [Fin.sum_univ_succ (n := n + 1), codeCoeff, Fin.cons_zero, Fin.cons_succ] using h

end Mrdp.Jones
