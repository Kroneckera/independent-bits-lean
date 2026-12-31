/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Syntax.Accept
public import Percolation.Undecidability.Syntax.Comp
public import Percolation.Undecidability.Syntax.Zeros

/-!
# The residual of a Diophantine equation

Outline: `GUIDE.md` §10.13.

Let `P` be an integer polynomial of degree at most `g` in the unknowns `0, …, b - 1`, and let
`q 0, …, q (4 b - 1)` be rational expressions whose values are close to numbers `y j` with
`D * y j` integral. The residual `zeroTest D b g P q` is `2 Q̂(q 0, …, q (4 b - 1))` for the
polynomial `Q̂ = PolyList.zeroPoly D b P`.

* `exists_pos_zero_of_abs_eval_zeroTest_lt_one`: if the residual has absolute value less than `1`
  and the values are close enough to the `y j`, then `P` has a zero in positive integers.
* `exists_int_vanishes_zeroTest`: if `P` has a zero in positive integers, then there are integers
  `y j` such that the residual vanishes whenever the values of the `q j` tend to the `y j`.
* `degree_zeroTest_le`: its degree is at most `(2 g D ^ (4 b) + 1) ∑ deg (q j)`; it does not depend
  on the coefficients or on the number of monomials of `P`.
-/

@[expose] public section

open Filter
open scoped Topology
open PosetLaws

namespace Percolation

variable {V : Type*}

/-- The degree `D ^ (4 b) * (2 g)` of `PolyList.zeroPoly D b P` for `P` of degree `g`. -/
def zeroDegree (D b g : ℕ) : ℕ :=
  D ^ (4 * b) * (2 * g)

/-- The residual `2 Q̂(q 0, …, q (4 b - 1))` for `Q̂ = PolyList.zeroPoly D b P`, where `P` has the
unknowns `0, …, b - 1` and degree at most `g`. -/
def zeroTest (D b g : ℕ) (P : PolyList ℕ) (q : ℕ → RatForm V) : RatForm V :=
  .const 2 * (P.zeroPoly D b).comp (4 * b) (zeroDegree D b g) q

variable {D b g : ℕ} {P : PolyList ℕ} {q : ℕ → RatForm V}

/-- The degree of `zeroPoly D b P` is at most `zeroDegree D b g`. -/
theorem degree_zeroPoly_le_zeroDegree (hg : P.degree ≤ g) :
    (P.zeroPoly D b).degree ≤ zeroDegree D b g :=
  (PolyList.degree_zeroPoly_le D b P).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg))

section Eval

variable {μ : V → ℝ}

/-- The residual is defined exactly if all arguments are defined. -/
@[simp]
theorem defined_zeroTest :
    (zeroTest D b g P q).Defined μ ↔ ∀ j < 4 * b, (q j).Defined μ := by
  simp [zeroTest]

/-- The value of the arithmetic residual. -/
theorem eval_zeroTest (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    (hq : ∀ j < 4 * b, (q j).Defined μ) :
    (zeroTest D b g P q).eval μ = 2 * (P.zeroPoly D b).eval fun j => (q j).eval μ := by
  rw [zeroTest, RatForm.eval_mul, RatForm.eval_const,
    PolyList.eval_comp (hP.zeroPoly D) (degree_zeroPoly_le_zeroDegree hg) hq]
  norm_num

/-- **Soundness of the arithmetic residual.** Let the values of the arguments `q j` be within `ε` of
numbers `y j` with `D * y j` integral, all of absolute value at most `T`. If
`2 ‖Q̂‖₁ m T ^ (m - 1) ε ≤ 1` for `m = zeroDegree D b g`, and the residual has absolute value less
than `1`, then `P` has a zero in positive integers. -/
theorem exists_pos_zero_of_abs_eval_zeroTest_lt_one (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) (hq : ∀ j < 4 * b, (q j).Defined μ) {y : ℕ → ℝ} {T ε : ℝ} (hT : 1 ≤ T)
    (hε : 0 ≤ ε) (hy : ∀ j < 4 * b, ∃ a : ℤ, (a : ℝ) = D * y j)
    (hqT : ∀ j < 4 * b, |(q j).eval μ| ≤ T) (hyT : ∀ j < 4 * b, |y j| ≤ T)
    (hqy : ∀ j < 4 * b, |(q j).eval μ - y j| ≤ ε)
    (hsmall : 2 * ((P.zeroPoly D b).coeffSum * zeroDegree D b g *
      T ^ (zeroDegree D b g - 1) * ε) ≤ 1)
    (h : |(zeroTest D b g P q).eval μ| < 1) : P.HasPosRoot := by
  rw [eval_zeroTest hP hg hq, abs_mul, abs_two] at h
  refine PolyList.exists_pos_zero_of_abs_eval_zeroPoly_lt (q := fun j => (q j).eval μ) hP hy
    (by linarith) ?_
  have := (hP.zeroPoly D).abs_eval_sub_le (degree_zeroPoly_le_zeroDegree hg) hT hε hqT hyT hqy
  linarith

/-- **Completeness of the arithmetic residual.** If `P` has a zero in positive integers, then there
are integers `y j` such that the residual vanishes whenever the values of its arguments tend to the
`y j`. -/
theorem exists_int_vanishes_zeroTest (hD : 0 < D) (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    (h : P.HasPosRoot) :
    ∃ y : ℕ → ℤ, ∀ {V ι : Type*} {q : ℕ → RatForm V} {l : Filter ι} {ν : ι → V → ℝ},
      (∀ j < 4 * b, ∀ᶠ i in l, (q j).Defined (ν i)) →
      (∀ j < 4 * b, Tendsto (fun i => (q j).eval (ν i)) l (𝓝 (y j))) →
      (zeroTest D b g P q).Vanishes l ν := by
  obtain ⟨y, hy⟩ := PolyList.exists_int_eval_zeroPoly_eq_zero hD hP h
  refine ⟨y, fun {V ι q l ν} hd ht => ?_⟩
  have hU : (P.zeroPoly D b).UsesOnly {i | i < 4 * b} := hP.zeroPoly D
  have hlim : Tendsto (fun i => (P.zeroPoly D b).eval fun j =>
      if j < 4 * b then (q j).eval (ν i) else y j) l (𝓝 0) := by
    rw [← Int.cast_zero, ← hy, ← PolyList.eval_intCast]
    refine ((PolyList.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
    by_cases hj : j < 4 * b
    · simpa only [ite_eq_left hj] using ht j hj
    · simpa only [ite_eq_right hj] using tendsto_const_nhds
  have hd' : ∀ᶠ i in l, ∀ j < 4 * b, (q j).Defined (ν i) :=
    ((Set.finite_lt_nat (4 * b)).eventually_all (l := l)
      (p := fun j i => (q j).Defined (ν i))).2 hd
  refine ⟨hd'.mono fun i hi => defined_zeroTest.2 hi, ?_⟩
  rw [← mul_zero 2]
  refine (hlim.const_mul 2).congr' (hd'.mono fun i hi => ?_)
  change _ = (zeroTest D b g P q).eval (ν i)
  rw [eval_zeroTest hP hg hi]
  refine congrArg _ (hU.eval_congr fun j hj => ?_)
  exact ite_eq_left (show j < 4 * b from hj)

end Eval

/-- The degree of the arithmetic residual. -/
theorem degree_zeroTest_le (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) :
    (zeroTest D b g P q).degree ≤
      (zeroDegree D b g + 1) * ((List.range (4 * b)).map fun j => (q j).degree).sum := by
  refine (RatForm.degree_mul_le _ _).trans ?_
  rw [RatForm.degree_const, zero_add]
  exact PolyList.degree_comp_le (hP.zeroPoly D) (degree_zeroPoly_le_zeroDegree hg)

/-- The variables of the arithmetic residual. -/
theorem usesOnly_zeroTest {S : Set V} (hP : P.UsesOnly {i | i < b})
    (hq : ∀ j < 4 * b, (q j).UsesOnly S) : (zeroTest D b g P q).UsesOnly S :=
  (RatForm.usesOnly_const 2).mul (PolyList.usesOnly_comp (hP.zeroPoly D) hq)

section Primrec

variable [Primcodable V] {α : Type*} [Primcodable α] {D b g : α → ℕ}

/-- `zeroDegree` is primitive recursive. -/
@[fun_prop]
theorem primrec_zeroDegree (hD : Primrec D) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => zeroDegree (D x) (b x) (g x) := by
  unfold zeroDegree
  primrec

/-- **The arithmetic residual is primitive recursive** in all its data. -/
@[fun_prop]
theorem primrec_zeroTest {P : α → PolyList ℕ} {q : α → ℕ → RatForm V} (hD : Primrec D)
    (hb : Primrec b) (hg : Primrec g) (hP : Primrec P)
    (hq : Primrec fun y : α × ℕ => q y.1 y.2) :
    Primrec fun x => zeroTest (D x) (b x) (g x) (P x) (q x) := by
  unfold zeroTest
  primrec

end Primrec

end Percolation
