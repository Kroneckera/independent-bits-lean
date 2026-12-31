/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Rat.Arith
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomials at primitive recursive rational points

A fixed rational multivariate polynomial, evaluated at rational points that depend primitive
recursively on a parameter, is primitive recursive in the parameter
(`Primrec.mvPolynomial_eval`), by induction on the polynomial with the rational arithmetic of
`ComputableAnalysis.Computability.Rat.Arith`.
-/

@[expose] public section

/-- A fixed rational polynomial, evaluated at rational points that depend primitive recursively
on a parameter, is primitive recursive in the parameter. -/
theorem Primrec.mvPolynomial_eval {σ α : Type*} [Primcodable α] (f : MvPolynomial σ ℚ)
    {v : α → σ → ℚ} (hv : ∀ i, Primrec fun a => v a i) :
    Primrec fun a => MvPolynomial.eval (v a) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact (Primrec.const a).of_eq fun x => by simp
  | add p q hp hq => exact (Primrec.rat_add.comp hp hq).of_eq fun x => by simp
  | mul_X p i hp => exact (Primrec.rat_mul.comp hp (hv i)).of_eq fun x => by simp
