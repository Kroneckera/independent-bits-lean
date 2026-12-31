/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Pseudo-division of polynomials

Over a commutative ring, a polynomial `A` can be divided by a nonzero polynomial `B` after
multiplication by a power of the leading coefficient of `B`:
`C (B.leadingCoeff) ^ k * A = q * B + r` with `r.degree < B.degree`. The coefficients of the
pseudo-remainder `r` are polynomial expressions in those of `A` and `B`, which is what makes it
uniform in parameters (the symbolic pseudo-division of `Tarski.TermPoly.premEven`). Over a field,
a pseudo-remainder is a nonzero constant multiple of the remainder
(`Polynomial.mod_eq_of_pseudoDivision`).

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §1.3
  (signed pseudo-remainders).
* [C. Cohen, A. Mahboubi, *Formal proofs in real algebraic geometry*][cohen12], §5.2–5.3
  (from fields to rings; pseudo-remainder sequences).
-/

@[expose] public section

namespace Polynomial

/-- Over a field, a pseudo-remainder is the remainder times a power of the leading coefficient
of the divisor. -/
theorem mod_eq_of_pseudoDivision {K : Type*} [Field K] {A B q r : K[X]} {c : K} (hc : c ≠ 0)
    {k : ℕ} (h : C c ^ k * A = q * B + r) (hr : r.degree < B.degree) :
    A % B = C (c⁻¹ ^ k) * r := by
  have hB : B ≠ 0 := by
    rintro rfl
    rw [degree_zero] at hr
    exact not_lt_bot hr
  have hk : C (c⁻¹ ^ k) * C c ^ k = 1 := by
    rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hc), map_one]
  have hA : A = (C (c⁻¹ ^ k) * q) * B + C (c⁻¹ ^ k) * r := by
    calc A = (C (c⁻¹ ^ k) * C c ^ k) * A := by rw [hk, one_mul]
      _ = C (c⁻¹ ^ k) * (C c ^ k * A) := by rw [mul_assoc]
      _ = C (c⁻¹ ^ k) * (q * B + r) := by rw [h]
      _ = _ := by ring
  rw [hA, mul_add_mod_of_degree_lt]
  rw [degree_C_mul (pow_ne_zero k (inv_ne_zero hc))]
  exact hr

end Polynomial
