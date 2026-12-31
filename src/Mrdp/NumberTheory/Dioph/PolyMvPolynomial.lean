/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# `Poly` and integer multivariate polynomials

Mathlib's `Poly α` (`Mathlib.NumberTheory.Dioph`) is the ring of functions `(α → ℕ) → ℤ` given by
integer polynomials; its module docstring lists "connect `Poly` to `MvPolynomial`" as a to-do.
This file does it, and adds a few bounds on `MvPolynomial.totalDegree` for explicit polynomials.

## Main declarations

* `Poly.ofMvPolynomial : MvPolynomial α ℤ →+* Poly α`, the evaluation of an integer polynomial at
  natural-number points, with `Poly.ofMvPolynomial_apply`;
* `Poly.mvPolynomialEquiv : MvPolynomial α ℤ ≃+* Poly α`: it is a ring isomorphism (surjective by
  induction on `Poly`, injective since an integer polynomial vanishing on `ℕ^α` is zero,
  `MvPolynomial.funext_set`);
* `Poly.exists_mvPolynomial`: every `Poly α` is the evaluation of an integer `MvPolynomial`;
* `MvPolynomial.totalDegree_aeval_le`: substituting polynomials of total degree at most `d`
  multiplies the total degree by at most `d`;
* `MvPolynomial.totalDegree_sum_sq_le`, `MvPolynomial.eval_sum_sq_nonneg`,
  `MvPolynomial.eval_sum_sq_eq_zero_iff`: a system of equations becomes one equation, the sum of
  squares, at most doubling the degree;
* `MvPolynomial.totalDegree_aeval_X_add_C_le`, `MvPolynomial.eval_aeval_X_add_C`: the affine
  shifts `z ↦ z + c` do not increase the total degree;
* `MvPolynomial.totalDegree_add_le_of_le`, `totalDegree_sub_le_of_le`, `totalDegree_mul_le_of_le`,
  `totalDegree_pow_le_of_le`, …: monotone forms of Mathlib's degree bounds, for `apply_rules`.

The degree bounds serve the explicit polynomial systems of J. P. Jones, *Universal Diophantine
equation*, J. Symbolic Logic 47 (1982), §5.
-/

@[expose] public section

open MvPolynomial

namespace Poly

variable {α : Type*}

/-- An integer multivariate polynomial as a `Poly`: the ring homomorphism sending `X i` to the
projection `Poly.proj i`. -/
noncomputable def ofMvPolynomial : MvPolynomial α ℤ →+* Poly α :=
  eval₂Hom (Int.castRingHom (Poly α)) Poly.proj

/-- `ofMvPolynomial` sends the variable `X i` to the projection `Poly.proj i`. -/
theorem ofMvPolynomial_X (i : α) : ofMvPolynomial (X i : MvPolynomial α ℤ) = proj i := by
  simp [ofMvPolynomial]

/-- `ofMvPolynomial P` evaluates `P` at natural-number points. -/
@[simp]
theorem ofMvPolynomial_apply (P : MvPolynomial α ℤ) (v : α → ℕ) :
    ofMvPolynomial P v = eval (fun i => (v i : ℤ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [ofMvPolynomial]
  | add p q hp hq => rw [map_add, add_apply, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, mul_apply, hp, ofMvPolynomial_X, Poly.proj_apply, map_mul, eval_X]

/-- Every `Poly` is the evaluation of an integer multivariate polynomial. -/
theorem ofMvPolynomial_surjective : Function.Surjective (ofMvPolynomial (α := α)) := by
  intro p
  induction p using Poly.induction with
  | H1 i => exact ⟨X i, ofMvPolynomial_X i⟩
  | H2 n =>
    refine ⟨C n, Poly.ext fun v => ?_⟩
    simp [ofMvPolynomial]
  | H3 f g hf hg =>
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨G, rfl⟩ := hg
    exact ⟨F - G, map_sub _ _ _⟩
  | H4 f g hf hg =>
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨G, rfl⟩ := hg
    exact ⟨F * G, map_mul _ _ _⟩

/-- An integer multivariate polynomial is determined by its values at natural-number points. -/
theorem ofMvPolynomial_injective : Function.Injective (ofMvPolynomial (α := α)) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hz : ∀ v : α → ℕ, eval (fun i => (v i : ℤ)) P = 0 := fun v => by
    have h := DFunLike.congr_fun hP v
    rwa [zero_apply, ofMvPolynomial_apply] at h
  refine MvPolynomial.funext_set (fun _ : α => Set.range (Nat.cast : ℕ → ℤ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective) ?_
  intro x hx
  have hv : ∀ i, ∃ n : ℕ, (n : ℤ) = x i := fun i => hx i (Set.mem_univ _)
  choose v hv using hv
  have hxv : x = fun i => ((v i : ℕ) : ℤ) := funext fun i => (hv i).symm
  rw [hxv, hz v, map_zero]

/-- `Poly α` is isomorphic to the ring of integer multivariate polynomials in `α`. -/
noncomputable def mvPolynomialEquiv : MvPolynomial α ℤ ≃+* Poly α :=
  RingEquiv.ofBijective ofMvPolynomial ⟨ofMvPolynomial_injective, ofMvPolynomial_surjective⟩

/-- `mvPolynomialEquiv` is `ofMvPolynomial`. -/
@[simp]
theorem mvPolynomialEquiv_apply (P : MvPolynomial α ℤ) :
    mvPolynomialEquiv P = ofMvPolynomial P := rfl

/-- Evaluating the polynomial of a `Poly`. -/
theorem eval_mvPolynomialEquiv_symm (p : Poly α) (v : α → ℕ) :
    eval (fun i => (v i : ℤ)) (mvPolynomialEquiv.symm p) = p v := by
  rw [← ofMvPolynomial_apply, ← mvPolynomialEquiv_apply, RingEquiv.apply_symm_apply]

/-- Every `Poly` is the evaluation of an integer multivariate polynomial at natural-number
points. -/
theorem exists_mvPolynomial (p : Poly α) :
    ∃ P : MvPolynomial α ℤ, ∀ v : α → ℕ, p v = eval (fun i => (v i : ℤ)) P :=
  ⟨mvPolynomialEquiv.symm p, fun v => (eval_mvPolynomialEquiv_symm p v).symm⟩

end Poly

namespace MvPolynomial

variable {σ τ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- A monomial substituted by polynomials of total degree at most `d` has total degree at most
`d` times its degree. -/
theorem totalDegree_aeval_monomial_le (f : σ → MvPolynomial τ R) {d : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ d) (m : σ →₀ ℕ) (c : R) :
    (aeval f (monomial m c)).totalDegree ≤ d * (m.sum fun _ e => e) := by
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc (∑ i ∈ m.support, (f i ^ m i).totalDegree)
      ≤ ∑ i ∈ m.support, m i * d :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = d * (m.sum fun _ e => e) := by
        simp only [Finsupp.sum]
        rw [← Finset.sum_mul, mul_comm]

/-- Substituting, for every variable, a polynomial of total degree at most `d` multiplies the total
degree by at most `d`. -/
theorem totalDegree_aeval_le (f : σ → MvPolynomial τ R) {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d)
    (P : MvPolynomial σ R) : (aeval f P).totalDegree ≤ d * P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  exact (totalDegree_aeval_monomial_le f hf m _).trans (Nat.mul_le_mul_left _ (le_totalDegree hm))

/-- Substituting polynomials of total degree at most `1` does not increase the total degree. -/
theorem totalDegree_aeval_le_of_le_one (f : σ → MvPolynomial τ R)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  simpa using totalDegree_aeval_le f hf P

/-- Monotone form of `totalDegree_add`. -/
theorem totalDegree_add_le_of_le {p q : MvPolynomial σ R} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p + q).totalDegree ≤ n :=
  (totalDegree_add p q).trans (max_le hp hq)

/-- Monotone form of `totalDegree_mul`. -/
theorem totalDegree_mul_le_of_le {p q : MvPolynomial σ R} {m n k : ℕ} (hp : p.totalDegree ≤ m)
    (hq : q.totalDegree ≤ n) (h : m + n ≤ k) : (p * q).totalDegree ≤ k :=
  (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)

/-- Monotone form of `totalDegree_pow`. -/
theorem totalDegree_pow_le_of_le {p : MvPolynomial σ R} {m k : ℕ} (n : ℕ)
    (hp : p.totalDegree ≤ m) (h : n * m ≤ k) : (p ^ n).totalDegree ≤ k :=
  (totalDegree_pow p n).trans ((Nat.mul_le_mul_left n hp).trans h)

/-- A constant has total degree at most any `n`. -/
theorem totalDegree_C_le (a : R) {n : ℕ} : (C a : MvPolynomial σ R).totalDegree ≤ n := by
  simp

/-- A variable has total degree at most `1` (with equality over a nontrivial ring). -/
theorem totalDegree_X_le_one (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (X i : MvPolynomial σ R) 0, totalDegree_zero]
    exact zero_le
  · rw [totalDegree_X]

/-- A variable has total degree at most any `n ≥ 1`. -/
theorem totalDegree_X_le (i : σ) {n : ℕ} (h : 1 ≤ n) : (X i : MvPolynomial σ R).totalDegree ≤ n :=
  (totalDegree_X_le_one i).trans h

/-- A natural-number constant has total degree at most any `n`. -/
theorem totalDegree_natCast_le (a : ℕ) {n : ℕ} : (a : MvPolynomial σ R).totalDegree ≤ n := by
  rw [← C_eq_natCast]
  exact totalDegree_C_le _

/-- A numeral has total degree at most any `n`. -/
theorem totalDegree_ofNat_le (a : ℕ) [a.AtLeastTwo] {n : ℕ} :
    (OfNat.ofNat a : MvPolynomial σ R).totalDegree ≤ n :=
  totalDegree_natCast_le a

/-- Monotone form of `totalDegree_rename_le`. -/
theorem totalDegree_rename_le_of_le (g : σ → τ) {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.totalDegree ≤ n) : (rename g p).totalDegree ≤ n :=
  (totalDegree_rename_le g p).trans hp

end CommSemiring

section CommRing

variable [CommRing R]

/-- Monotone form of `totalDegree_sub`. -/
theorem totalDegree_sub_le_of_le {p q : MvPolynomial σ R} {n : ℕ} (hp : p.totalDegree ≤ n)
    (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ n :=
  (totalDegree_sub p q).trans (max_le hp hq)

/-- Monotone form of `totalDegree_neg`. -/
theorem totalDegree_neg_le_of_le {p : MvPolynomial σ R} {n : ℕ} (hp : p.totalDegree ≤ n) :
    (-p).totalDegree ≤ n := by
  rwa [totalDegree_neg]

/-- An integer constant has total degree at most any `n`. -/
theorem totalDegree_intCast_le (a : ℤ) {n : ℕ} : (a : MvPolynomial σ R).totalDegree ≤ n := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) a]
  exact totalDegree_C_le _

end CommRing

section SumSq

variable {ι : Type*}

/-- A sum of squares of polynomials of total degree at most `d` has total degree at most
`2 d`. -/
theorem totalDegree_sum_sq_le [CommSemiring R] (s : Finset ι) (P : ι → MvPolynomial σ R)
    {d : ℕ} (h : ∀ i ∈ s, (P i).totalDegree ≤ d) : (∑ i ∈ s, P i ^ 2).totalDegree ≤ 2 * d := by
  refine totalDegree_finsetSum_le (f := fun i => P i ^ 2) fun i hi => ?_
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (h i hi))

/-- The affine shift `X i ↦ X i + C (c i)` does not increase the total degree. -/
theorem totalDegree_aeval_X_add_C_le [CommSemiring R] (c : σ → R) (P : MvPolynomial σ R) :
    (aeval (fun i => X i + C (c i)) P).totalDegree ≤ P.totalDegree := by
  have hX : ∀ i, (X i + C (c i) : MvPolynomial σ R).totalDegree ≤ 1 := by
    intro i
    exact totalDegree_add_le_of_le (totalDegree_X_le_one i) (totalDegree_C_le _)
  simpa only [one_mul] using totalDegree_aeval_le _ hX P

/-- Evaluating the shifted polynomial is evaluating at the shifted point. -/
@[simp]
theorem eval_aeval_X_add_C [CommSemiring R] (c v : σ → R) (P : MvPolynomial σ R) :
    eval v (aeval (fun i => X i + C (c i)) P) = eval (fun i => v i + c i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A sum of squares is nonnegative at every point. -/
theorem eval_sum_sq_nonneg (s : Finset ι) (P : ι → MvPolynomial σ R) (v : σ → R) :
    0 ≤ eval v (∑ i ∈ s, P i ^ 2) := by
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- A sum of squares vanishes at a point if and only if every summand does. -/
theorem eval_sum_sq_eq_zero_iff (s : Finset ι) (P : ι → MvPolynomial σ R) (v : σ → R) :
    eval v (∑ i ∈ s, P i ^ 2) = 0 ↔ ∀ i ∈ s, eval v (P i) = 0 := by
  simpa only [map_sum, map_pow] using Finset.sum_sq_eq_zero_iff s fun i => eval v (P i)

end SumSq

end MvPolynomial
