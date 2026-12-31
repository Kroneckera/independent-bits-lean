/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import PosetLaws.Syntax.PolyList
public import Mathlib.NumberTheory.SumFourSquares
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Undecidability.Syntax.Digits

/-!
# Positive integral zeros and zeros with a known denominator, as syntax

Outline: `GUIDE.md` §10.15.

Let `P` be an integer polynomial in the unknowns `0, …, b - 1`, given as syntax. This file writes
the condition "`P` has a zero in positive integers" as the existence of a zero with a known
denominator `D` of one computable integer polynomial in `4 b` unknowns.

* `PolyList.fourSquares P` is `P (1 + y₀² + y₁² + y₂² + y₃², 1 + y₄² + …, …)`. By Lagrange's theorem
  it has an integral zero exactly if `P` has a zero in positive integers
  (`exists_eval_fourSquares_eq_zero_iff`).
* `PolyList.residueProd D n Q` is the product `∏ r, Q (D y + r)` over `r ∈ {0, …, D - 1}^n`. If
  `D y` is integral, then all factors are values of `Q` at integral points, so the product is an
  integer (`exists_int_eval_residueProd_eq`), and if it is `0`, then `Q` has an integral zero
  (`exists_int_zero_of_eval_residueProd`). Conversely, an integral zero `z` of `Q` with the
  residues `r` gives the integral zero `(z - r) / D` of the product
  (`exists_int_eval_residueProd_eq_zero`). So the integrality of the unknowns need not be tested if
  a common denominator of them is known.
* `PolyList.zeroPoly D b P` combines both. If `D y` is integral, then `zeroPoly D b P` has an
  integral value at `y`, and this value is `0` for some `y` exactly if `P` has a zero in positive
  integers (`exists_eval_zeroPoly_eq_zero_iff`). A value less than `1 / 2` near such a point is
  enough (`exists_pos_zero_of_abs_eval_zeroPoly_lt`).

The degree of `zeroPoly D b P` is at most `D ^ (4 b) (2 deg P)` (`degree_zeroPoly_le`), and all
operations are primitive recursive in all arguments.
-/

@[expose] public section

open Percolation

namespace PosetLaws.PolyList

/-! ### Positive integers as sums of squares -/

section FourSquares

/-- The polynomial `P (1 + y₀² + y₁² + y₂² + y₃², 1 + y₄² + y₅² + y₆² + y₇², …)`. -/
def fourSquares (P : PolyList ℕ) : PolyList ℕ :=
  subst (fun i => const 1 ++ (List.range 4).flatMap fun j => pow (var (4 * i + j)) 2) P

variable {P : PolyList ℕ}

/-- The value of `fourSquares P`. -/
theorem eval_fourSquares {R : Type*} [CommRing R] (P : PolyList ℕ) (y : ℕ → R) :
    (fourSquares P).eval y = P.eval fun i => 1 + ∑ j ∈ Finset.range 4, y (4 * i + j) ^ 2 := by
  simp only [fourSquares, eval_subst, eval_append, eval_const, Int.cast_one, eval_flatMap, eval_pow,
    eval_var, List.sum_map_range]

/-- **Positive integers as sums of squares.** The polynomial `fourSquares P` has an integral zero
exactly if `P` has a zero in positive integers. -/
theorem exists_eval_fourSquares_eq_zero_iff :
    (∃ y : ℕ → ℤ, (fourSquares P).eval y = 0) ↔ P.HasPosRoot := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i => 1 + ∑ j ∈ Finset.range 4, (y (4 * i + j)).natAbs ^ 2,
      fun i => by positivity, ?_⟩
    rw [eval_fourSquares] at hy
    simpa using hy
  · rintro ⟨z, hz, h0⟩
    choose a b c d h using fun i => Nat.sum_four_squares (z i - 1)
    let y : ℕ → ℤ := fun k => ([a (k / 4), b (k / 4), c (k / 4), d (k / 4)].getD (k % 4) 0 : ℕ)
    have hy : ∀ i j, j < 4 → y (4 * i + j) = ([a i, b i, c i, d i].getD j 0 : ℕ) := fun i j hj => by
      have h₁ : (4 * i + j) / 4 = i := by omega
      have h₂ : (4 * i + j) % 4 = j := by omega
      simp only [y, h₁, h₂]
    refine ⟨y, ?_⟩
    rw [eval_fourSquares, ← h0]
    refine congrArg (eval P) (funext fun i => ?_)
    have hi : 1 + (a i ^ 2 + b i ^ 2 + c i ^ 2 + d i ^ 2) = z i := by
      have := hz i
      rw [h]
      omega
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hy i 0 (by omega), hy i 1 (by omega),
      hy i 2 (by omega), hy i 3 (by omega), ← hi]
    simp

/-- A bound for the degree of `fourSquares P`. -/
theorem degree_fourSquares_le (P : PolyList ℕ) : (fourSquares P).degree ≤ 2 * P.degree := by
  rw [mul_comm]
  refine degree_subst_le (fun i => ?_) P
  rw [degree_append, degree_const]
  exact max_le (Nat.zero_le _) (degree_flatMap_le fun j _ => degree_pow_le _ _)

/-- If `P` has the unknowns `0, …, b - 1`, then `fourSquares P` has the unknowns
`0, …, 4 b - 1`. -/
theorem UsesOnly.fourSquares {b : ℕ} (hP : P.UsesOnly {i | i < b}) :
    (PolyList.fourSquares P).UsesOnly {i | i < 4 * b} :=
  hP.subst fun i hi => (usesOnly_const 1).append <| usesOnly_flatMap fun j hj =>
    (usesOnly_var (by
      have := List.mem_range.1 hj
      simp only [Set.mem_ofPred_eq] at hi ⊢
      omega)).pow 2

/-- `fourSquares` is primitive recursive. -/
@[fun_prop]
theorem primrec_fourSquares {α : Type*} [Primcodable α] {P : α → PolyList ℕ} (hP : Primrec P) :
    Primrec fun x => fourSquares (P x) := by
  unfold fourSquares
  primrec

end FourSquares

/-! ### The product over the residues -/

section ResidueProd

/-- The product `∏ r, Q (D y + r)` over the residues `r ∈ {0, …, D - 1}^n`, for a polynomial `Q` in
the unknowns `0, …, n - 1`. The residues `r` are numbered by their digits in base `D`. -/
def residueProd (D n : ℕ) (Q : PolyList ℕ) : PolyList ℕ :=
  prod ((List.range (D ^ n)).map fun k =>
    subst (fun i => smul D (var i) ++ const (digit D k i)) Q)

variable {D n : ℕ} {Q : PolyList ℕ}

/-- The value of the product over the residues. -/
theorem eval_residueProd {R : Type*} [CommRing R] (D n : ℕ) (Q : PolyList ℕ) (y : ℕ → R) :
    (residueProd D n Q).eval y =
      ∏ k ∈ Finset.range (D ^ n), Q.eval fun i => D * y i + digit D k i := by
  rw [residueProd, eval_prod, List.map_map, ← List.prod_map_range]
  simp only [Function.comp_def, eval_subst, eval_append, eval_smul, eval_var, eval_const,
    Int.cast_natCast]

/-- At a point `y` with `D y = a` integral the value is the integer `∏ r, Q (a + r)`. -/
private theorem eval_residueProd_of_eq (hQ : Q.UsesOnly {i | i < n}) {y : ℕ → ℝ} {a : ℕ → ℤ}
    (ha : ∀ i < n, (a i : ℝ) = D * y i) : (residueProd D n Q).eval y =
      ((∏ k ∈ Finset.range (D ^ n), Q.eval fun i => a i + digit D k i : ℤ) : ℝ) := by
  rw [eval_residueProd, Int.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← eval_intCast]
  refine hQ.eval_congr fun i hi => ?_
  rw [Int.cast_add, ha i hi, Int.cast_natCast]

/-- The product over the residues has an integral value at `y` if `D y` is integral. -/
theorem exists_int_eval_residueProd_eq (hQ : Q.UsesOnly {i | i < n}) {y : ℕ → ℝ}
    (hy : ∀ i < n, ∃ a : ℤ, (a : ℝ) = D * y i) :
    ∃ c : ℤ, (c : ℝ) = (residueProd D n Q).eval y := by
  choose! a ha using hy
  exact ⟨_, (eval_residueProd_of_eq hQ ha).symm⟩

/-- A zero `y` of the product over the residues with `D y` integral gives an integral zero of the
polynomial. -/
theorem exists_int_zero_of_eval_residueProd (hQ : Q.UsesOnly {i | i < n}) {y : ℕ → ℝ}
    (hy : ∀ i < n, ∃ a : ℤ, (a : ℝ) = D * y i) (h0 : (residueProd D n Q).eval y = 0) :
    ∃ z : ℕ → ℤ, Q.eval z = 0 := by
  choose! a ha using hy
  rw [eval_residueProd_of_eq hQ ha, Int.cast_eq_zero, Finset.prod_eq_zero_iff] at h0
  obtain ⟨k, -, hk⟩ := h0
  exact ⟨_, hk⟩

/-- An integral zero `z` of the polynomial gives an integral zero of the product over the residues:
the quotients `z i / D`, because the remainders are the digits of some `k < D ^ n`. -/
theorem exists_int_eval_residueProd_eq_zero (hD : 0 < D) (hQ : Q.UsesOnly {i | i < n}) {z : ℕ → ℤ}
    (hz : Q.eval z = 0) : ∃ y : ℕ → ℤ, (residueProd D n Q).eval y = 0 := by
  have hD' : (0 : ℤ) < D := Int.natCast_pos.2 hD
  have hr : ∀ i < n, (z i % D).toNat < D := fun i _ =>
    (Int.toNat_lt (Int.emod_nonneg _ hD'.ne')).2 (Int.emod_lt_of_pos _ hD')
  refine ⟨fun i => z i / D, ?_⟩
  rw [eval_residueProd]
  refine Finset.prod_eq_zero (Finset.mem_range.2 (gridCode_lt hr)) ?_
  rw [← hz]
  refine hQ.eval_congr fun i hi => ?_
  rw [digit_gridCode hr hi, Int.toNat_of_nonneg (Int.emod_nonneg _ hD'.ne'),
    Int.mul_ediv_add_emod]

/-- A bound for the degree of the product over the residues. -/
theorem degree_residueProd_le (D n : ℕ) (Q : PolyList ℕ) :
    (residueProd D n Q).degree ≤ D ^ n * Q.degree := by
  refine (degree_prod_le _).trans ((List.sum_le_length_nsmul _ Q.degree fun m hm => ?_).trans_eq ?_)
  · simp only [List.map_map, List.mem_map] at hm
    obtain ⟨k, _, rfl⟩ := hm
    refine (degree_subst_le (n := 1) (fun i => ?_) Q).trans_eq (mul_one _)
    simp
  · simp

/-- The product over the residues has the same unknowns. -/
theorem UsesOnly.residueProd {S : Set ℕ} (hQ : Q.UsesOnly S) (D n : ℕ) :
    (PolyList.residueProd D n Q).UsesOnly S :=
  usesOnly_prod <| List.forall_mem_map.2 fun _ _ => hQ.subst fun _ hi =>
    ((usesOnly_var hi).smul _).append (usesOnly_const _)

/-- `residueProd` is primitive recursive. -/
@[fun_prop]
theorem primrec_residueProd {α : Type*} [Primcodable α] {D n : α → ℕ} {Q : α → PolyList ℕ}
    (hD : Primrec D) (hn : Primrec n) (hQ : Primrec Q) :
    Primrec fun x => residueProd (D x) (n x) (Q x) := by
  unfold residueProd
  primrec

end ResidueProd

/-! ### Zeros in positive integers -/

section ZeroPoly

/-- For a polynomial `P` in the unknowns `0, …, b - 1`, the integer polynomial in the unknowns
`0, …, 4 b - 1` whose zeros `y` with `D y` integral correspond to the zeros of `P` in positive
integers. -/
def zeroPoly (D b : ℕ) (P : PolyList ℕ) : PolyList ℕ :=
  residueProd D (4 * b) (fourSquares P)

variable {D b : ℕ} {P : PolyList ℕ}

/-- **Zeros in positive integers and zeros with the denominator `D`.** -/
theorem exists_eval_zeroPoly_eq_zero_iff (hD : 0 < D) (hP : P.UsesOnly {i | i < b}) :
    (∃ y : ℕ → ℝ, (∀ i < 4 * b, ∃ a : ℤ, (a : ℝ) = D * y i) ∧ (zeroPoly D b P).eval y = 0) ↔
      P.HasPosRoot := by
  rw [← exists_eval_fourSquares_eq_zero_iff]
  refine ⟨fun ⟨y, hy, h0⟩ => exists_int_zero_of_eval_residueProd hP.fourSquares hy h0,
    fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨y, hy⟩ := exists_int_eval_residueProd_eq_zero hD hP.fourSquares hz
  exact ⟨fun i => y i, fun i _ => ⟨D * y i, by push_cast; rfl⟩, by
    rw [eval_intCast, zeroPoly, hy, Int.cast_zero]⟩

/-- A zero of `P` in positive integers gives an integral zero of `zeroPoly D b P`. -/
theorem exists_int_eval_zeroPoly_eq_zero (hD : 0 < D) (hP : P.UsesOnly {i | i < b})
    (h : P.HasPosRoot) : ∃ y : ℕ → ℤ, (zeroPoly D b P).eval y = 0 :=
  let ⟨_, hz⟩ := exists_eval_fourSquares_eq_zero_iff.2 h
  exists_int_eval_residueProd_eq_zero hD hP.fourSquares hz

/-- **An approximate zero is enough.** If `|zeroPoly D b P| < 1 / 2` at `q`, and the value changes
by at most `1 / 2` between `q` and a point `y` with `D y` integral, then `P` has a zero in positive
integers. -/
theorem exists_pos_zero_of_abs_eval_zeroPoly_lt (hP : P.UsesOnly {i | i < b}) {q y : ℕ → ℝ}
    (hy : ∀ i < 4 * b, ∃ a : ℤ, (a : ℝ) = D * y i) (hq : |(zeroPoly D b P).eval q| < 1 / 2)
    (hqy : |(zeroPoly D b P).eval q - (zeroPoly D b P).eval y| ≤ 1 / 2) : P.HasPosRoot := by
  obtain ⟨c, hc⟩ := exists_int_eval_residueProd_eq hP.fourSquares hy
  have hlt : |((c : ℤ) : ℝ)| < 1 := by
    rw [hc]
    have := abs_sub_abs_le_abs_sub ((zeroPoly D b P).eval y) ((zeroPoly D b P).eval q)
    rw [abs_sub_comm] at this
    change |(zeroPoly D b P).eval y| < 1
    linarith
  have hc0 : c = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  rw [hc0, Int.cast_zero] at hc
  exact exists_eval_fourSquares_eq_zero_iff.1
    (exists_int_zero_of_eval_residueProd hP.fourSquares hy hc.symm)

/-- The degree of `zeroPoly D b P` depends only on `D`, `b` and the degree of `P`. -/
theorem degree_zeroPoly_le (D b : ℕ) (P : PolyList ℕ) :
    (zeroPoly D b P).degree ≤ D ^ (4 * b) * (2 * P.degree) :=
  (degree_residueProd_le _ _ _).trans (Nat.mul_le_mul_left _ (degree_fourSquares_le P))

/-- The variables of `zeroPoly D b P`. -/
theorem UsesOnly.zeroPoly (hP : P.UsesOnly {i | i < b}) (D : ℕ) :
    (PolyList.zeroPoly D b P).UsesOnly {i | i < 4 * b} :=
  hP.fourSquares.residueProd _ _

/-- `zeroPoly` is primitive recursive. -/
@[fun_prop]
theorem primrec_zeroPoly {α : Type*} [Primcodable α] {D b : α → ℕ} {P : α → PolyList ℕ}
    (hD : Primrec D) (hb : Primrec b) (hP : Primrec P) :
    Primrec fun x => zeroPoly (D x) (b x) (P x) := by
  unfold zeroPoly
  primrec

end ZeroPoly

end PosetLaws.PolyList
