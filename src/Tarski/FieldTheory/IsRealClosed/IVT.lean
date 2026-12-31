/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Sign.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Tarski.FieldTheory.IsRealClosed.Irreducible

/-!
# The intermediate value property of polynomials over a real closed field

Over a real closed ordered field `K` (Mathlib's `IsRealClosed`: nonnegative elements are squares
and polynomials of odd degree have roots), every polynomial is, up to its leading coefficient, a
product of linear factors `X - r` and of monic quadratic factors without roots, which are
positive everywhere. Hence the sign of `P` at `x` is that of its leading coefficient times the
signs of `x - r` over its roots `r` (`IsRealClosed.sign_eval_eq_sign_leadingCoeff_mul`), and
polynomials over `K` have the intermediate value property. This generalizes Mathlib's
`Mathlib/Analysis/Polynomial/Order.lean`, which is stated over `ℝ` (its TODO: "Generalize to
real-closed fields"); the names are those of Mathlib's lemmas, in the namespace `IsRealClosed`.

## Main statements

* `IsRealClosed.sign_eval_eq_sign_leadingCoeff_mul`: the sign of `P` at `x` from its roots.
* `IsRealClosed.sign_eval_eq_of_forall_ne_zero`, `IsRealClosed.exists_mem_Icc_isRoot`: the
  intermediate value theorem for polynomials.
* `IsRealClosed.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg`,
  `IsRealClosed.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos`: the sign of a polynomial beyond
  its largest root.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.1:
  Theorem 2.11 (`K[i]` is algebraically closed), Theorem 2.17 and Proposition 2.27
  (intermediate values for polynomials).
* E. Artin, O. Schreier, *Algebraische Konstruktion reeller Körper* (1926).
-/

@[expose] public section

open Polynomial

namespace IsRealClosed

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  {P : K[X]} {x : K}

/-- A polynomial of degree two without roots has the sign of its leading coefficient. -/
private theorem sign_eval_eq_sign_leadingCoeff_of_natDegree_eq_two (hP : P.natDegree = 2)
    (hroot : ∀ y, ¬P.IsRoot y) (x : K) :
    SignType.sign (P.eval x) = SignType.sign P.leadingCoeff := by
  have hlc : P.leadingCoeff = P.coeff 2 := by rw [leadingCoeff, hP]
  have ha : P.coeff 2 ≠ 0 := by
    rw [← hlc, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hP
  have hd : discrim (P.coeff 2) (P.coeff 1) (P.coeff 0) < 0 := by
    by_contra! hd
    obtain ⟨y, hy⟩ := Polynomial.exists_isRoot_of_natDegree_eq_two hP (IsSquare.of_nonneg hd)
    exact hroot y hy
  have heval : P.eval x = P.coeff 2 * (x * x) + P.coeff 1 * x + P.coeff 0 := by
    rw [eval_eq_sum_range, hP, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hpos : 0 < P.coeff 2 * P.eval x := by
    have h4 : 4 * (P.coeff 2 * P.eval x) =
        (2 * P.coeff 2 * x + P.coeff 1) ^ 2 - discrim (P.coeff 2) (P.coeff 1) (P.coeff 0) := by
      rw [heval, discrim]
      ring
    nlinarith [sq_nonneg (2 * P.coeff 2 * x + P.coeff 1)]
  rw [hlc]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [sign_pos h1, sign_pos h2]
  · rw [sign_neg h1, sign_neg h2]

/-- A polynomial without roots has the sign of its leading coefficient everywhere. -/
private theorem sign_eval_eq_sign_leadingCoeff_of_forall_not_isRoot (hroot : ∀ y, ¬P.IsRoot y)
    (x : K) : SignType.sign (P.eval x) = SignType.sign P.leadingCoeff := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd (eval_zero (x := x)) (hroot x)
  | unit u hu =>
    obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    simp
  | mul a f ha hf ih =>
    have hroot_f : ∀ y, ¬f.IsRoot y := fun y hy => hroot y (by simp [IsRoot, hy.eq_zero])
    have hroot_a : ∀ y, ¬a.IsRoot y := fun y hy => hroot y (by simp [IsRoot, hy.eq_zero])
    have hdeg : f.natDegree = 2 := by
      have h1 := IsRealClosed.natDegree_le_two_of_irreducible hf
      have h2 := Irreducible.natDegree_pos hf
      have h3 : f.natDegree ≠ 1 := fun h => by
        obtain ⟨y, hy⟩ := exists_root_of_degree_eq_one
          (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr h)
        exact hroot_f y hy
      omega
    rw [eval_mul, sign_mul, leadingCoeff_mul, sign_mul, ih hroot_a,
      sign_eval_eq_sign_leadingCoeff_of_natDegree_eq_two hdeg hroot_f x]

/-- The sign of a nonzero polynomial at `x` is the sign of its leading coefficient times the
signs of `x - r` over its roots `r`, counted with multiplicity. -/
theorem sign_eval_eq_sign_leadingCoeff_mul (hP : P ≠ 0) (x : K) :
    SignType.sign (P.eval x) =
      SignType.sign P.leadingCoeff * (P.roots.map fun r => SignType.sign (x - r)).prod := by
  obtain ⟨q, hq, -, hqr⟩ := P.exists_prod_multiset_X_sub_C_mul
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hP hq.symm
  have hqroot : ∀ y, ¬q.IsRoot y := fun y hy => by
    simpa [hqr] using (mem_roots hq0).mpr hy
  have hlc : P.leadingCoeff = q.leadingCoeff := by
    rw [← hq, leadingCoeff_mul, (monic_multisetProd_X_sub_C _).leadingCoeff, one_mul]
  rw [hlc, ← sign_eval_eq_sign_leadingCoeff_of_forall_not_isRoot hqroot x, mul_comm]
  conv_lhs => rw [← hq]
  rw [eval_mul, sign_mul, eval_multiset_prod, Multiset.map_map]
  congr 1
  exact (map_multiset_prod (signHom : K →*₀ SignType) _).trans
    (by simp [Multiset.map_map])

/-- A polynomial with no root between `a` and `b`, endpoints included, has the same sign at `a`
and `b`. -/
theorem sign_eval_eq_of_forall_ne_zero {a b : K} (h : ∀ x ∈ Set.uIcc a b, ¬P.IsRoot x) :
    SignType.sign (P.eval a) = SignType.sign (P.eval b) := by
  have hP : P ≠ 0 := by
    rintro rfl
    exact h a Set.left_mem_uIcc (eval_zero (x := a))
  rw [sign_eval_eq_sign_leadingCoeff_mul hP, sign_eval_eq_sign_leadingCoeff_mul hP]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
  have hr' : r ∉ Set.uIcc a b := fun hm => h r hm ((mem_roots hP).mp hr)
  rw [Set.mem_uIcc] at hr'
  push Not at hr'
  rcases lt_or_ge r a with hra | hra <;> rcases lt_or_ge r b with hrb | hrb
  · rw [sign_pos (sub_pos.mpr hra), sign_pos (sub_pos.mpr hrb)]
  · exact absurd (hr'.2 hrb) (not_lt.mpr hra.le)
  · exact absurd (hr'.1 hra) (not_lt.mpr hrb.le)
  · rw [sign_neg (sub_neg.mpr (hr'.2 hrb)), sign_neg (sub_neg.mpr (hr'.1 hra))]

/-- **Intermediate value theorem** for polynomials over a real closed field. -/
theorem exists_mem_Icc_isRoot {a b : K} (hab : a ≤ b) (ha : P.eval a ≤ 0) (hb : 0 ≤ P.eval b) :
    ∃ x ∈ Set.Icc a b, P.IsRoot x := by
  by_contra! h
  have h' : ∀ x ∈ Set.uIcc a b, ¬P.IsRoot x := by rwa [Set.uIcc_of_le hab]
  have hs := sign_eval_eq_of_forall_ne_zero h'
  have ha' : P.eval a < 0 := lt_of_le_of_ne ha (h a ⟨le_rfl, hab⟩)
  have hb' : 0 < P.eval b := lt_of_le_of_ne hb (Ne.symm (h b ⟨hab, le_rfl⟩))
  rw [sign_neg ha', sign_pos hb'] at hs
  exact absurd hs (by decide)

/-- Beyond its largest root a polynomial with leading coefficient `≥ 0` is positive. -/
theorem zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (hroots : ∀ y, P.IsRoot y → y < x) (hlc : 0 ≤ P.leadingCoeff) : 0 < P.eval x := by
  have hP : P ≠ 0 := by
    rintro rfl
    exact lt_irrefl x (hroots x (eval_zero (x := x)))
  have hlc' : 0 < P.leadingCoeff := lt_of_le_of_ne hlc (Ne.symm (leadingCoeff_ne_zero.mpr hP))
  have h := sign_eval_eq_sign_leadingCoeff_mul hP x
  rw [sign_pos hlc', one_mul, Multiset.prod_eq_one] at h
  · exact sign_eq_one_iff.mp h
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hs
    exact sign_pos (sub_pos.mpr (hroots r ((mem_roots hP).mp hr)))

/-- Beyond its largest root a polynomial with leading coefficient `≤ 0` is negative. -/
theorem eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
    (hroots : ∀ y, P.IsRoot y → y < x) (hlc : P.leadingCoeff ≤ 0) : P.eval x < 0 := by
  suffices 0 < (-P).eval x by apply neg_pos.mp; rwa [← eval_neg]
  refine zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy => hroots y ?_) ?_
  · rwa [IsRoot, ← neg_zero, ← neg_eq_iff_eq_neg, ← eval_neg]
  · rwa [leadingCoeff_neg, le_neg, neg_zero]

end IsRealClosed
