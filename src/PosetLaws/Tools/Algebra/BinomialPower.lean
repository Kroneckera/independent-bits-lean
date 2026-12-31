/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Real powers of power series with constant term one

Mathlib-only tool. For a power series `a` in several variables without constant term and a real
number `s` let `(1 + a)^s = ∑ k, binom(s, k) a^k` (`onePlusPow a s`).

* `onePlusPow_natCast`, `onePlusPow_add`: `(1 + a)^n` is the ordinary power for natural `n`, and
  `(1 + a)^(s + t) = (1 + a)^s (1 + a)^t`.
* `onePlusPow_mul`: `((1 + a) (1 + b))^s = (1 + a)^s (1 + b)^s`. Every coefficient of both sides is
  a polynomial in `s`, and the two sides agree for all natural `s`.
* `coeff_mul_onePlusPow`: every coefficient of `F (1 + a)^s` is a finite sum.
-/

@[expose] public section

open Finset

/-- The binomial coefficient of an element of a commutative binomial ring as a product:
`k! binom(s, k) = s (s - 1) ⋯ (s - k + 1)`. -/
theorem Ring.factorial_mul_choose_eq_prod {R : Type*} [CommRing R] [BinomialRing R] (s : R)
    (k : ℕ) : (k.factorial : R) * Ring.choose s k = ∏ i ∈ range k, (s - i) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with
  | zero => simp
  | succ k ih => simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_natCast, prod_range_succ, ih]

namespace MvPowerSeries

variable {ι R : Type*} [CommRing R] [Algebra ℝ R] {a b : MvPowerSeries ι R}

/-- The power `(1 + a)^s = ∑ k, binom(s, k) a^k` of a series with constant term one. -/
noncomputable def onePlusPow (a : MvPowerSeries ι R) (s : ℝ) : MvPowerSeries ι R :=
  (PowerSeries.binomialSeries ℝ s).subst a

theorem onePlusPow_natCast (ha : constantCoeff a = 0) (n : ℕ) : onePlusPow a n = (1 + a) ^ n := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [onePlusPow, PowerSeries.binomialSeries_nat, PowerSeries.subst_pow hs,
    PowerSeries.subst_add hs, PowerSeries.subst_X hs]
  congr 2
  rw [← PowerSeries.coe_substAlgHom hs, map_one]

theorem onePlusPow_add (ha : constantCoeff a = 0) (s t : ℝ) :
    onePlusPow a (s + t) = onePlusPow a s * onePlusPow a t := by
  rw [onePlusPow, PowerSeries.binomialSeries_add,
    PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero ha)]
  rfl

/-- Every coefficient of `F (1 + a)^s` is a finite sum. -/
theorem coeff_mul_onePlusPow (ha : constantCoeff a = 0) (F : MvPowerSeries ι R) (s : ℝ)
    {e : ι →₀ ℕ} {N : ℕ} (hN : e.degree ≤ N) : coeff e (F * onePlusPow a s) =
      ∑ k ∈ range (N + 1), Ring.choose s k • coeff e (F * a ^ k) := by
  classical
  have h : ∀ e' : ι →₀ ℕ, e'.degree ≤ N → coeff e' (onePlusPow a s) =
      ∑ k ∈ range (N + 1), Ring.choose s k • coeff e' (a ^ k) := by
    intro e' he'
    rw [onePlusPow, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha)]
    refine (finsum_eq_finsetSum_of_support_subset _ fun k hk => ?_).trans
      (sum_congr rfl fun k _ => by simp)
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hk'
    exact hk (by simp [coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by simpa using ha)
      (by omega : 1 + e'.degree ≤ k)])
  simp only [coeff_mul, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [h x.2 (le_trans (by rw [← mem_antidiagonal.1 hx, map_add]; exact Nat.le_add_left _ _) hN),
    mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_smul_comm]

theorem coeff_onePlusPow (ha : constantCoeff a = 0) (s : ℝ) {e : ι →₀ ℕ} {N : ℕ}
    (hN : e.degree ≤ N) : coeff e (onePlusPow a s) =
      ∑ k ∈ range (N + 1), Ring.choose s k • coeff e (a ^ k) := by
  simpa using coeff_mul_onePlusPow ha 1 s hN

/-- Every coefficient of `(1 + a)^s` is a polynomial in `s`. -/
theorem exists_eval_eq_coeff_onePlusPow {a : MvPowerSeries ι ℝ} (ha : constantCoeff a = 0)
    (e : ι →₀ ℕ) : ∃ Q : Polynomial ℝ, ∀ s, coeff e (onePlusPow a s) = Q.eval s := by
  refine ⟨∑ k ∈ range (e.degree + 1), Polynomial.C ((k.factorial : ℝ)⁻¹ * coeff e (a ^ k)) *
    ∏ i ∈ range k, (Polynomial.X - Polynomial.C (i : ℝ)), fun s => ?_⟩
  rw [coeff_onePlusPow ha s le_rfl, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Ring.factorial_mul_choose_eq_prod, smul_eq_mul]
  field_simp

/-- **The power of a product**: `((1 + a) (1 + b))^s = (1 + a)^s (1 + b)^s`. -/
theorem onePlusPow_mul {a b c : MvPowerSeries ι ℝ} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (h : 1 + c = (1 + a) * (1 + b)) (s : ℝ) :
    onePlusPow c s = onePlusPow a s * onePlusPow b s := by
  classical
  have hc : constantCoeff c = 0 := by
    have := congrArg constantCoeff h
    simpa [ha, hb] using this
  ext e
  obtain ⟨Q, hQ⟩ := exists_eval_eq_coeff_onePlusPow hc e
  choose Qa hQa using exists_eval_eq_coeff_onePlusPow ha
  choose Qb hQb using exists_eval_eq_coeff_onePlusPow hb
  have key : Q = ∑ x ∈ antidiagonal e, Qa x.1 * Qb x.2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := ℝ)) fun n => ?_)
    rw [Set.mem_ofPred_eq, ← hQ, Polynomial.eval_finsetSum, onePlusPow_natCast hc, h, mul_pow,
      ← onePlusPow_natCast ha, ← onePlusPow_natCast hb, coeff_mul]
    simp only [hQa, hQb, Polynomial.eval_mul]
  rw [hQ, key, coeff_mul, Polynomial.eval_finsetSum]
  simp only [hQa, hQb, Polynomial.eval_mul]

end MvPowerSeries
