/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sign determination of a positivity condition through Tarski queries

For a polynomial `E` over an ordered field `K` and a list `l` of polynomials, the number of roots
of `E` at which every `q ∈ l` is positive is a linear combination of Tarski queries:
`∑_{S ⊆ l} TaQ(E, ∏_{q ∈ S} q · ∏_{q ∉ S} q²) = 2 ^ |l| · #{z | E z = 0, ∀ q ∈ l, q z > 0}`
(`Polynomial.sum_tarskiQueryOn_subsetProducts`). It follows from `sign a + (sign a)² = 2 · [a > 0]`
and the expansion of `∏_{q ∈ l} (sign q(z) + (sign q(z))²)` as a sum over subsets. The products
over the subsets are listed by `Polynomial.subsetProducts l`, a fold over `l` (so that the symbolic
version used for quantifier elimination, `Tarski.TermPoly.subsetProducts`, is primitive
recursive).

This replaces the inversion of the matrix of signs of Ben-Or, Kozen and Reif: only positivity of
all `q ∈ l` is needed, and the identity has one unknown.

## Main definitions

* `Polynomial.subsetProducts l`: the products `∏_{q ∈ S} q · ∏_{q ∉ S} q²` over the subsets `S`
  of the positions of `l`.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.4
  (Propositions 2.82 and 2.88, Lemma 2.90) and §10.3 (sign determination); the special case of
  positivity used here is elementary.
-/

@[expose] public section

namespace Polynomial

/-- `sign a + (sign a)² = 2` if `a > 0` and `0` otherwise. -/
private theorem sign_add_sign_sq {α : Type*} [Ring α] [LinearOrder α] (a : α) :
    (SignType.sign a : ℤ) + (SignType.sign a : ℤ) ^ 2 = if 0 < a then 2 else 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [sign_neg h, ite_eq_right (not_lt.2 h.le)]
    simp
  · rw [sign_zero, ite_eq_right (lt_irrefl 0)]
    simp
  · rw [sign_pos h, ite_eq_left h]
    simp

/-- The products `∏_{q ∈ S} q · ∏_{q ∉ S} q²` over the subsets `S` of the positions of `l`. -/
noncomputable def subsetProducts {R : Type*} [Semiring R] (l : List R[X]) : List R[X] :=
  l.foldr (fun q acc => acc.map (q * ·) ++ acc.map (q * q * ·)) [1]

@[simp]
theorem subsetProducts_nil {R : Type*} [Semiring R] : subsetProducts ([] : List R[X]) = [1] :=
  rfl

theorem subsetProducts_cons {R : Type*} [Semiring R] (q : R[X]) (l : List R[X]) :
    subsetProducts (q :: l) =
      (subsetProducts l).map (q * ·) ++ (subsetProducts l).map (q * q * ·) :=
  rfl

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sum of the signs at `z` of the subset products of `l` is `2 ^ |l|` if every polynomial of
`l` is positive at `z`, and `0` otherwise. -/
theorem sum_sign_eval_subsetProducts (l : List K[X]) (z : K) :
    ((subsetProducts l).map fun Q => (SignType.sign (Q.eval z) : ℤ)).sum =
      if ∀ q ∈ l, 0 < q.eval z then 2 ^ l.length else 0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hmul (R : K[X]) : (((subsetProducts l).map (R * ·)).map fun Q =>
        (SignType.sign (Q.eval z) : ℤ)).sum = (SignType.sign (R.eval z) : ℤ) *
          ((subsetProducts l).map fun Q => (SignType.sign (Q.eval z) : ℤ)).sum := by
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      exact List.map_congr_left fun Q _ => by simp [sign_mul]
    rw [subsetProducts_cons, List.map_append, List.sum_append, hmul, hmul, eval_mul, sign_mul,
      SignType.coe_mul, ← sq, ← add_mul, sign_add_sign_sq, ih, List.length_cons]
    by_cases hq : 0 < q.eval z <;> by_cases hl : ∀ q' ∈ l, 0 < q'.eval z <;>
      simp [hq, hl, pow_succ, mul_comm]

/-- Tarski queries count the roots of `E` at which every polynomial of `l` is positive. -/
theorem sum_tarskiQueryOn_subsetProducts (E : K[X]) (l : List K[X]) :
    ((subsetProducts l).map fun Q => tarskiQueryOn E Q Set.univ).sum =
      2 ^ l.length * ((E.roots.toFinset.filter fun z => ∀ q ∈ l, 0 < q.eval z).card : ℤ) := by
  have swap (L : List K[X]) (f : K[X] → K → ℤ) (s : Finset K) :
      (L.map fun Q => ∑ x ∈ s, f Q x).sum = ∑ x ∈ s, (L.map fun Q => f Q x).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp [ih, Finset.sum_add_distrib]
  simp only [tarskiQueryOn, Finset.sum_filter, Set.mem_univ, ite_true]
  rw [swap, Finset.sum_congr rfl fun x _ => sum_sign_eval_subsetProducts l x, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Sign determination**: `E` is nonzero and has a root at which every polynomial of `l` is
positive iff the sum of the Tarski queries of `E` and the subset products of `l` is positive. -/
theorem exists_isRoot_forall_pos_iff (E : K[X]) (l : List K[X]) :
    (E ≠ 0 ∧ ∃ z, E.IsRoot z ∧ ∀ q ∈ l, 0 < q.eval z) ↔
      0 < ((subsetProducts l).map fun Q => tarskiQueryOn E Q Set.univ).sum := by
  rw [sum_tarskiQueryOn_subsetProducts, mul_pos_iff_of_pos_left (by positivity), Nat.cast_pos,
    Finset.card_pos]
  rcases eq_or_ne E 0 with rfl | hE
  · simp
  · simp only [ne_eq, hE, not_false_eq_true, true_and, Finset.Nonempty, Finset.mem_filter,
      Multiset.mem_toFinset, mem_roots hE]

end Polynomial
