/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial

/-!
# Structural bounds for the total degree

The tactic `total_degree_bound` proves a goal `p.totalDegree ≤ ?n`, where `p` is built by `+`,
`-`, `*`, `^` from variables, numerals, casts and subterms `q` with a hypothesis
`q.totalDegree ≤ m` in the context, and assigns to `?n` the structural bound: the maximum for sums
and differences, the sum for products, `k` times the bound for `k`-th powers. A typical use is

```
apply Nat.le_trans
· rewrite [definition]; total_degree_bound
· norm_num
```

Besides the monotone lemmas of `Mrdp.NumberTheory.Dioph.PolyMvPolynomial` it uses the bounds of a
sum and a difference by the maximum (`MvPolynomial.totalDegree_add_le_max_of_le`,
`MvPolynomial.totalDegree_sub_le_max_of_le`). All unification is at reducible transparency, so a
subterm that is a definition needs its own hypothesis. It counts the degrees of Jones's universal
Diophantine polynomials (`Mrdp.Jones.PellVars.DegreeLE`).
-/

@[expose] public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] {p q : MvPolynomial σ R} {a b : ℕ}

/-- A sum has total degree at most the maximum of bounds of the summands. -/
theorem totalDegree_add_le_max_of_le (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p + q).totalDegree ≤ max a b :=
  (totalDegree_add p q).trans (max_le_max hp hq)

/-- A difference has total degree at most the maximum of bounds of the two terms. -/
theorem totalDegree_sub_le_max_of_le (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p - q).totalDegree ≤ max a b :=
  (totalDegree_sub p q).trans (max_le_max hp hq)

end MvPolynomial

/-- Proves `p.totalDegree ≤ ?n` for an integer polynomial `p` built from `+`, `-`, `*`, `^`,
numerals, casts, variables and subterms whose degree bound is a hypothesis, assigning the
structural bound `?n`. -/
macro (name := totalDegreeBound) "total_degree_bound" : tactic => `(tactic| (
  repeat' first
    | with_reducible assumption
    | with_reducible_and_instances apply MvPolynomial.totalDegree_add_le_max_of_le (R := ℤ)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_sub_le_max_of_le (R := ℤ)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_neg_le_of_le (R := ℤ)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_mul_le_of_le (h := le_rfl)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_pow_le_of_le (h := le_rfl)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_X_le_one (R := ℤ)
    | with_reducible_and_instances apply le_of_eq (MvPolynomial.totalDegree_one (R := ℤ))
    | with_reducible_and_instances apply MvPolynomial.totalDegree_ofNat_le (R := ℤ) (n := 0)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_natCast_le (R := ℤ) (n := 0)
    | with_reducible_and_instances apply MvPolynomial.totalDegree_intCast_le (R := ℤ) (n := 0)))
