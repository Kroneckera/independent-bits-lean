/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.Finsupp.Fintype
public import Percolation.Tools.Interpolation.AbsCoeffSum
public import Percolation.Tools.Interpolation.IntegerMatrix

/-!
# Coefficient bounds from many points of an integer box

Outline: `GUIDE.md` §1.14.

A polynomial in `d` variables of total degree at most `m` that is bounded by `E` on more than
`m * n ^ (d - 1)` points of a grid with `n` integral points per side has coefficients bounded by an
explicit constant times `E`. The points are arbitrary: they need not form a grid themselves.

* `MvPolynomial.card_filter_eval_eq_zero_le`: a nonzero polynomial of total degree at most `m` has
  at most `m * n ^ (d - 1)` zeros on a grid `T ^ d` with `#T = n` (the Schwartz–Zippel lemma of
  Mathlib, as a count).
* `MvPolynomial.samplingConst`: the constant `N * N! * r ^ (m * N)`, where `N = (m + 1) ^ d` and `r`
  bounds the coordinates of the grid.
* `MvPolynomial.absCoeffSum_le_samplingConst_mul`: the sum of the absolute values of the
  coefficients is at most `samplingConst d m r * E`.
* `MvPolynomial.abs_eval_le_samplingConst_mul`: hence the polynomial is at most
  `samplingConst d m r * ρ ^ m * E` at all points with coordinates at most `ρ`, where `1 ≤ ρ`.

The proof: the integer matrix of the monomials at the given points has trivial kernel by the count
of zeros, so `Matrix.abs_le_of_abs_mulVec_le` applies.
-/

@[expose] public section

open Finset
open scoped Nat

namespace MvPolynomial

variable {d m r : ℕ}

/-- **The number of zeros on a grid.** A nonzero polynomial in `d` variables of total degree at
most `m` has at most `m * #T ^ (d - 1)` zeros in `T ^ d`. -/
theorem card_filter_eval_eq_zero_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {p : MvPolynomial (Fin d) R} (hp0 : p ≠ 0) (hp : p.totalDegree ≤ m) (T : Finset R) :
    #{x ∈ Fintype.piFinset fun _ : Fin d => T | eval x p = 0} ≤ m * #T ^ (d - 1) := by
  obtain rfl | ⟨k, rfl⟩ : d = 0 ∨ ∃ k, d = k + 1 := by cases d <;> simp
  · have h : ∀ x : Fin 0 → R, eval x p ≠ 0 := fun x => by
      rw [p.eq_C_of_isEmpty, eval_C]
      exact fun h0 => hp0 (by rw [p.eq_C_of_isEmpty, h0, C_0])
    rw [filter_false_of_mem fun x _ => h x, card_empty]
    exact Nat.zero_le _
  obtain rfl | hT := T.eq_empty_or_nonempty
  · simp
  have hT0 : (#T : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hT.card_pos.ne'
  have h := schwartz_zippel_totalDegree hp0 T
  rw [div_le_iff₀ (by positivity), pow_succ', ← mul_assoc, div_mul_cancel₀ _ hT0] at h
  rw [Nat.add_sub_cancel]
  exact (by exact_mod_cast h : _ ≤ p.totalDegree * #T ^ k).trans (Nat.mul_le_mul_right _ hp)

/-- The constant of the coefficient bound from many points: `N * N! * r ^ (m * N)`, where
`N = (m + 1) ^ d` bounds the number of monomials of degree at most `m` in `d` variables. -/
def samplingConst (d m r : ℕ) : ℕ :=
  (m + 1) ^ d * ((m + 1) ^ d)! * r ^ (m * (m + 1) ^ d)

/-- The definition of `samplingConst`. -/
theorem samplingConst_def (d m r : ℕ) :
    samplingConst d m r = (m + 1) ^ d * ((m + 1) ^ d)! * r ^ (m * (m + 1) ^ d) :=
  rfl

/-- The exponents of the monomials of degree at most `m` in `d` variables. -/
private abbrev Exponent (d m : ℕ) : Type := {s : Fin d → Fin (m + 1) // ∑ i, (s i : ℕ) ≤ m}

/-- An exponent as a finitely supported function. -/
private noncomputable def Exponent.toFinsupp (s : Exponent d m) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (s.val i : ℕ)

private theorem Exponent.toFinsupp_apply (s : Exponent d m) (i : Fin d) :
    s.toFinsupp i = (s.val i : ℕ) := rfl

private theorem Exponent.toFinsupp_injective :
    Function.Injective (Exponent.toFinsupp : Exponent d m → Fin d →₀ ℕ) := fun _ _ h =>
  Subtype.ext (funext fun i => Fin.ext (DFunLike.congr_fun h i))

private theorem Exponent.card_le : Fintype.card (Exponent d m) ≤ (m + 1) ^ d :=
  (Fintype.card_subtype_le _).trans_eq (by simp)

private theorem Exponent.sum_toFinsupp_le (s : Exponent d m) :
    (s.toFinsupp.sum fun _ n => n) ≤ m := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  exact s.property

/-- The exponents of a polynomial of total degree at most `m`. -/
private theorem Exponent.exists_toFinsupp_eq {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin d) R} (hp : p.totalDegree ≤ m) {t : Fin d →₀ ℕ} (ht : t ∈ p.support) :
    ∃ s : Exponent d m, s.toFinsupp = t := by
  have hsum : ∑ i, t i ≤ m := by
    rw [← Finsupp.sum_fintype t (fun _ n => n) fun _ => rfl]
    exact (le_totalDegree ht).trans hp
  exact ⟨⟨fun i => ⟨t i, Nat.lt_succ_of_le ((single_le_sum (f := fun i => t i)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsum)⟩, hsum⟩, Finsupp.ext fun i => rfl⟩

/-- A sum over the support of a polynomial of total degree at most `m`, as a sum over all
exponents. -/
private theorem sum_support_eq_sum_exponent {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    {p : MvPolynomial (Fin d) R} (hp : p.totalDegree ≤ m) {g : (Fin d →₀ ℕ) → M}
    (hg : ∀ t ∉ p.support, g t = 0) :
    ∑ t ∈ p.support, g t = ∑ s : Exponent d m, g s.toFinsupp := by
  classical
  rw [← sum_image (s := univ) (g := Exponent.toFinsupp) (f := g)
    fun s _ t _ h => Exponent.toFinsupp_injective h]
  exact sum_subset (fun t ht => by simpa using Exponent.exists_toFinsupp_eq hp ht)
    fun t _ ht => hg t ht

/-- The value of a polynomial of total degree at most `m`, as a sum over all exponents. -/
private theorem sum_exponent_eq_eval {R : Type*} [CommSemiring R] {p : MvPolynomial (Fin d) R}
    (hp : p.totalDegree ≤ m) (x : Fin d → R) :
    ∑ s : Exponent d m, (∏ i, x i ^ (s.val i : ℕ)) * p.coeff s.toFinsupp = eval x p := by
  rw [eval_eq, sum_support_eq_sum_exponent hp fun t ht => by
    rw [notMem_support_iff.1 ht, zero_mul]]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm]
  exact congrArg _ (Finsupp.prod_fintype s.toFinsupp (fun i n => x i ^ n)
    fun _ => pow_zero _).symm

/-- The integer matrix of the monomials of degree at most `m` at the points of `S`. -/
private def monomialMatrix (m : ℕ) (S : Finset (Fin d → ℤ)) : Matrix S (Exponent d m) ℤ :=
  Matrix.of fun x s => ∏ i, x.val i ^ (s.val i : ℕ)

private theorem monomialMatrix_apply (S : Finset (Fin d → ℤ)) (x : S) (s : Exponent d m) :
    monomialMatrix m S x s = ∏ i, x.val i ^ (s.val i : ℕ) := rfl

/-- The matrix of the monomials at more than `m * #T ^ (d - 1)` points of `T ^ d` has trivial
kernel. -/
private theorem monomialMatrix_ker {S : Finset (Fin d → ℤ)} {T : Finset ℤ}
    (hST : ∀ x ∈ S, ∀ i, x i ∈ T) (hcard : m * #T ^ (d - 1) < #S) (v : Exponent d m → ℤ)
    (hv : (monomialMatrix m S).mulVec v = 0) : v = 0 := by
  classical
  set p : MvPolynomial (Fin d) ℤ := ∑ s : Exponent d m, monomial s.toFinsupp (v s) with hp
  have hdeg : p.totalDegree ≤ m := totalDegree_finsetSum_le fun s _ =>
    (totalDegree_monomial_le _ _).trans s.sum_toFinsupp_le
  have hcoeff : ∀ s : Exponent d m, p.coeff s.toFinsupp = v s := fun s => by
    rw [hp, coeff_sum, Finset.sum_eq_single s (fun t _ ht => ?_) (by simp), coeff_monomial,
      ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun h => ht (Exponent.toFinsupp_injective h).symm]
  have hzero : ∀ x ∈ S, eval x p = 0 := fun x hx => by
    rw [← sum_exponent_eq_eval hdeg]
    simp only [hcoeff]
    exact congrFun hv ⟨x, hx⟩
  have hp0 : p = 0 := by
    by_contra hne
    refine (card_filter_eval_eq_zero_le hne hdeg T).not_gt (hcard.trans_le (card_le_card ?_))
    exact fun x hx => mem_filter.2 ⟨Fintype.mem_piFinset.2 (hST x hx), hzero x hx⟩
  ext s
  rw [← hcoeff s, hp0]
  rfl

/-- The entries of the matrix of the monomials are at most `r ^ m` if the coordinates are at most
`r`, where `1 ≤ r`. -/
private theorem abs_monomialMatrix_le {S : Finset (Fin d → ℤ)} (hr : 1 ≤ r)
    (hS : ∀ x ∈ S, ∀ i, |x i| ≤ r) (x : S) (s : Exponent d m) :
    |monomialMatrix m S x s| ≤ (r ^ m : ℕ) :=
  calc |monomialMatrix m S x s| = ∏ i, |x.val i| ^ (s.val i : ℕ) := by
        rw [monomialMatrix_apply, abs_prod]
        exact prod_congr rfl fun i _ => abs_pow _ _
    _ ≤ ∏ i, (r : ℤ) ^ (s.val i : ℕ) := by
        gcongr with i
        exact hS _ x.property i
    _ = (r : ℤ) ^ ∑ i, (s.val i : ℕ) := prod_pow_eq_pow_sum _ _ _
    _ ≤ (r : ℤ) ^ m := pow_le_pow_right₀ (by exact_mod_cast hr) s.property
    _ = (r ^ m : ℕ) := (Nat.cast_pow _ _).symm

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Coefficient bounds from many points of an integer box.** Let `p` be a polynomial in `d`
variables of total degree at most `m`, and let `T` be a finite set of integers of absolute value
at most `r`, where `1 ≤ r`. If `|p| ≤ E` on more than `m * #T ^ (d - 1)` points of `T ^ d`, then the
sum of the absolute values of the coefficients of `p` is at most `samplingConst d m r * E`. -/
theorem absCoeffSum_le_samplingConst_mul {p : MvPolynomial (Fin d) K} (hp : p.totalDegree ≤ m)
    {S : Finset (Fin d → ℤ)} {T : Finset ℤ} (hST : ∀ x ∈ S, ∀ i, x i ∈ T) (hr : 1 ≤ r)
    (hT : ∀ t ∈ T, |t| ≤ r) (hcard : m * #T ^ (d - 1) < #S) {E : K}
    (hE : ∀ x ∈ S, |eval (fun i => (x i : K)) p| ≤ E) :
    p.absCoeffSum ≤ samplingConst d m r * E := by
  classical
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt hcard)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE x₀ hx₀)
  have hrm : 1 ≤ r ^ m := Nat.one_le_pow _ _ hr
  set N := (m + 1) ^ d with hN
  have hcardN : Fintype.card (Exponent d m) ≤ N := Exponent.card_le
  -- the values of `p` at the points of `S` are the image of its coefficients
  have hval : ∀ x : S, ((monomialMatrix m S).map (Int.cast : ℤ → K)).mulVec
      (fun s => p.coeff s.toFinsupp) x = eval (fun i => (x.val i : K)) p := fun x => by
    rw [← sum_exponent_eq_eval hp]
    have hentry : ∀ s, (monomialMatrix m S x s : K) = ∏ i, (x.val i : K) ^ (s.val i : ℕ) :=
      fun s => by simp only [monomialMatrix_apply, Int.cast_prod, Int.cast_pow]
    exact sum_congr rfl fun s _ => congrArg (· * p.coeff s.toFinsupp) (hentry s)
  have hcoeff : ∀ s : Exponent d m, |p.coeff s.toFinsupp| ≤ N ! * (r : K) ^ (m * N) * E :=
    fun s => by
      have h := Matrix.abs_le_of_abs_mulVec_le
        (abs_monomialMatrix_le hr fun x hx i => hT _ (hST x hx i)) (monomialMatrix_ker hST hcard)
        (c := fun s => p.coeff s.toFinsupp) (E := E)
        (fun x => (hval x).symm ▸ hE x.val x.property) s
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hE0)
      rw [pow_mul, ← Nat.cast_pow]
      have h1 : (Fintype.card (Exponent d m))! * (r ^ m) ^ (Fintype.card (Exponent d m) - 1) ≤
          N ! * (r ^ m) ^ N :=
        Nat.mul_le_mul (Nat.factorial_le hcardN)
          (Nat.pow_le_pow_right hrm ((Nat.sub_le _ _).trans hcardN))
      exact_mod_cast h1
  calc p.absCoeffSum = ∑ s : Exponent d m, |p.coeff s.toFinsupp| :=
        sum_support_eq_sum_exponent hp fun t ht => by rw [notMem_support_iff.1 ht, abs_zero]
    _ ≤ ∑ _s : Exponent d m, N ! * (r : K) ^ (m * N) * E := sum_le_sum fun s _ => hcoeff s
    _ = Fintype.card (Exponent d m) * (N ! * (r : K) ^ (m * N) * E) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ N * (N ! * (r : K) ^ (m * N) * E) := by gcongr
    _ = samplingConst d m r * E := by
        rw [samplingConst_def, ← hN]
        push_cast
        ring

/-- **Extension to a larger box.** Under the hypotheses of `absCoeffSum_le_samplingConst_mul`, the
polynomial is at most `samplingConst d m r * ρ ^ m * E` at every point with coordinates at most `ρ`,
where `1 ≤ ρ`. The point need not be integral. -/
theorem abs_eval_le_samplingConst_mul {p : MvPolynomial (Fin d) K} (hp : p.totalDegree ≤ m)
    {S : Finset (Fin d → ℤ)} {T : Finset ℤ} (hST : ∀ x ∈ S, ∀ i, x i ∈ T) (hr : 1 ≤ r)
    (hT : ∀ t ∈ T, |t| ≤ r) (hcard : m * #T ^ (d - 1) < #S) {E : K}
    (hE : ∀ x ∈ S, |eval (fun i => (x i : K)) p| ≤ E) {ρ : K} (hρ : 1 ≤ ρ) {y : Fin d → K}
    (hy : ∀ i, |y i| ≤ ρ) : |eval y p| ≤ samplingConst d m r * ρ ^ m * E := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  calc |eval y p| ≤ p.absCoeffSum * ρ ^ m := abs_eval_le_absCoeffSum_mul_pow hp hρ hy
    _ ≤ samplingConst d m r * E * ρ ^ m := by
        gcongr
        exact absCoeffSum_le_samplingConst_mul hp hST hr hT hcard hE
    _ = samplingConst d m r * ρ ^ m * E := by ring

end MvPolynomial
