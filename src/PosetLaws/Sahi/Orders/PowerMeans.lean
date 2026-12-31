/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Scale
public import PosetLaws.Tools.Algebra.BinomialPower
public import PosetLaws.Tools.Algebra.PolarCoeff
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# One power series for Sahi's functionals of all orders

Attach a variable `t_j` to each function `f_j` and let `G = ∑ t_j f_j`, a power series whose
coefficients are functions on a finite probability space (`linearSeries`). Expectations are taken
coefficient by coefficient (`meanSeries`). The *power mean* of a series `F` with constant term one
is `(E F^q)^(1/q)` for `q ≠ 0` and `exp (E log F)` for `q = 0` (`powerMeanSeries`), where the
functions stand for their Taylor series at one. Let
`Z_q = 1 - (power mean of 1 - G with exponent q)` (`sahiSeries`).

* The coefficient of `t₁ t₂ ⋯ tₙ` in `Z_q` is `Eₙ^(q)(f₁, …, fₙ)` (`coeff_sahiSeries_sum_single`).
* The coefficient of `t₁^α₁ ⋯ tₙ^αₙ` is the functional of the list in which each `f_j` is repeated
  `α_j` times, divided by `α₁! ⋯ αₙ!` (`coeff_sahiSeries`).
* For `1/2 ≤ q ≤ 1` and nonnegative increasing functions on a finite poset with an associated law
  all coefficients of `Z_q` are nonnegative (`coeff_sahiSeries_nonneg`).

The series `Z_0` is due to Sahi. The mathematics is in *Monotone Functions of Independent Bits*, the
chapter on more than three increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition MvPowerSeries Nat PosetLaws.Laws

variable {ι κ Ω : Type*} [Fintype Ω]

section Definitions

/-- The expectation of a power series whose coefficients are functions, coefficient by coefficient.
-/
noncomputable def meanSeries (μ : Ω → ℝ) (F : MvPowerSeries ι (Ω → ℝ)) : MvPowerSeries ι ℝ :=
  fun d => mean μ (coeff d F)

@[simp]
theorem coeff_meanSeries (μ : Ω → ℝ) (F : MvPowerSeries ι (Ω → ℝ)) (d : ι →₀ ℕ) :
    coeff d (meanSeries μ F) = mean μ (coeff d F) := rfl

/-- The **power mean** with exponent `q` of a series `F` with constant term one: `(E F^q)^(1/q)` for
`q ≠ 0`, and `exp (E log F)` for `q = 0`. Here `F^s = ∑ binom(s, k) (F - 1)^k` (`onePlusPow`), and
`exp` and `log` stand for their Taylor series. -/
noncomputable def powerMeanSeries (q : ℝ) (μ : Ω → ℝ) (F : MvPowerSeries ι (Ω → ℝ)) :
    MvPowerSeries ι ℝ :=
  if q = 0 then (PowerSeries.exp ℝ).subst (meanSeries μ ((PowerSeries.log ℝ).subst (F - 1)))
  else onePlusPow (meanSeries μ (onePlusPow (F - 1) q) - 1) q⁻¹

/-- The series `G = ∑ j, f_j t_j`. -/
noncomputable def linearSeries {R : Type*} [CommSemiring R] [Fintype ι] (f : ι → R) :
    MvPowerSeries ι R :=
  ∑ j, C (f j) * X j

/-- The series `Z_q = 1 - (E (1 - G)^q)^(1/q)`, for `q = 0` the series
`Z_0 = 1 - exp (E log (1 - G))`, where `G = ∑ j, f_j t_j`. -/
noncomputable def sahiSeries [Fintype ι] (q : ℝ) (μ : Ω → ℝ) (f : ι → Ω → ℝ) : MvPowerSeries ι ℝ :=
  1 - powerMeanSeries q μ (1 - linearSeries f)

end Definitions

theorem polarCoeff_meanSeries (p : κ → ι) (S : Finset κ) (μ : Ω → ℝ)
    (F : MvPowerSeries ι (Ω → ℝ)) :
    polarCoeff p S (meanSeries μ F) = mean μ (polarCoeff p S F) := by
  rw [polarCoeff, polarCoeff, coeff_meanSeries, ← mean_smul]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.mul_apply, Pi.natCast_apply, Pi.smul_apply, smul_eq_mul]

section Linear

variable {R : Type*} [CommRing R] [Fintype ι] (f : ι → R)

@[simp]
theorem constantCoeff_linearSeries : constantCoeff (linearSeries f) = 0 := by
  simp [linearSeries]

theorem pderiv_linearSeries (i : ι) : pderiv i (linearSeries f) = C (f i) := by
  classical
  rw [linearSeries, map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj]

variable [DecidableEq κ]

@[simp]
theorem polarCoeff_linearSeries_singleton (p : κ → ι) (x : κ) :
    polarCoeff p {x} (linearSeries f) = f (p x) := by
  rw [← insert_empty_eq x, polarCoeff_insert (notMem_empty x), pderiv_linearSeries,
    polarCoeff_empty, constantCoeff_C]

theorem polarCoeff_linearSeries_of_one_lt_card (p : κ → ι) {B : Finset κ} (hB : 1 < #B) :
    polarCoeff p B (linearSeries f) = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hB
  rw [← insert_erase hx, polarCoeff_insert (notMem_erase x B), pderiv_linearSeries,
    ← insert_erase (mem_erase.2 ⟨hxy.symm, hy⟩), polarCoeff_insert (notMem_erase _ _), pderiv_C,
    polarCoeff, map_zero, mul_zero]

/-- A composition with the series `-G`: only the partition into single elements counts. -/
theorem polarCoeff_subst_neg_linearSeries [Algebra ℝ R] (ψ : PowerSeries ℝ) (p : κ → ι)
    (B : Finset κ) : polarCoeff p B (ψ.subst (-linearSeries f)) =
      ((#B)! * ψ.coeff #B * (-1) ^ #B) • ∏ x ∈ B, f (p x) := by
  rw [polarCoeff_subst p (by simp), weightedSum_of_card_ne_one]
  · simp only [polarCoeff_neg, polarCoeff_linearSeries_singleton, prod_neg, Algebra.smul_def,
      map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  · intro B hB
    rw [polarCoeff_neg, polarCoeff_linearSeries_of_one_lt_card f p hB, neg_zero]

end Linear

/-! ### The coefficients -/

section Coefficients

variable [Fintype ι] [DecidableEq κ] {μ : Ω → ℝ}

private theorem pow_mul_prod_range {q : ℝ} (hq : q ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (-q) ^ k * ∏ i ∈ range k, (q⁻¹ - i) = -countWeight q k := by
  induction k, hk using Nat.le_induction with
  | base => simp [hq]
  | succ k hk ih =>
    rw [prod_range_succ, countWeight_succ, _root_.pow_succ]
    linear_combination (-q * (q⁻¹ - k)) * ih + countWeight q k * mul_inv_cancel₀ hq

omit [DecidableEq κ] in
private theorem constantCoeff_meanSeries_subst (h1 : ∑ x, μ x = 1) (f : ι → Ω → ℝ)
    (ψ : PowerSeries ℝ) :
    constantCoeff (meanSeries μ (ψ.subst (-linearSeries f))) = ψ.constantCoeff := by
  classical
  rw [← polarCoeff_empty (id : ι → ι), polarCoeff_meanSeries, polarCoeff_subst_neg_linearSeries,
    mean_smul]
  simp [mean_one h1]

/-- **The coefficients of `Z_q`**, for repeated variables: `p x` is the variable of the element `x`.
-/
theorem polarCoeff_sahiSeries (h1 : ∑ x, μ x = 1) (q : ℝ) (f : ι → Ω → ℝ) (p : κ → ι) {S : Finset κ}
    (hS : S.Nonempty) : polarCoeff p S (sahiSeries q μ f) =
      sahiPowerSum q (fun B => mean μ (∏ x ∈ B, f (p x))) S := by
  have hsub : (1 - linearSeries f) - 1 = -linearSeries f := by ring
  rw [sahiSeries, polarCoeff_sub, polarCoeff_one, ite_eq_right hS.ne_empty, zero_sub,
    powerMeanSeries, hsub]
  have hmean : ∀ (ψ : PowerSeries ℝ) (B : Finset κ),
      polarCoeff p B (meanSeries μ (ψ.subst (-linearSeries f))) =
        (#B)! * ψ.coeff #B * (-1) ^ #B * mean μ (∏ x ∈ B, f (p x)) := fun ψ B => by
    rw [polarCoeff_meanSeries, polarCoeff_subst_neg_linearSeries, mean_smul]
  have hconst := constantCoeff_meanSeries_subst h1 f
  split_ifs with hq
  · -- the geometric mean
    subst hq
    rw [polarCoeff_subst p (by rw [hconst, PowerSeries.constantCoeff_log]),
      weightedSum_congr (b := fun B => -1 * (blockWeight 0 #B * mean μ (∏ x ∈ B, f (p x)))),
      weightedSum_const_mul, ← neg_one_mul, mul_weightedSum, sahiPowerSum]
    · refine weightedSum_congr_weight _ fun k _ _ => ?_
      have : (k ! : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      simp [countWeight, _root_.pow_succ, this]
    · intro B _ hB
      rw [hmean, blockWeight_zero, PowerSeries.coeff_log, ite_eq_right hB.card_ne_zero,
        ← mul_factorial_pred hB.card_ne_zero]
      have h0 : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
      have h2 : (-1 : ℝ) ^ (#B + 1) * (-1) ^ #B = -1 := by
        rw [← pow_add]; exact Odd.neg_one_pow ⟨#B, by ring⟩
      simp only [cast_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]
      field_simp
      linear_combination mean μ (∏ x ∈ B, f (p x)) * h2
  · -- the power mean with exponent `q ≠ 0`
    simp only [onePlusPow]
    rw [polarCoeff_subst p (by rw [map_sub, hconst]; simp),
      weightedSum_congr (b := fun B => -q * (blockWeight q #B * mean μ (∏ x ∈ B, f (p x)))),
      weightedSum_const_mul, ← neg_one_mul, mul_weightedSum, sahiPowerSum]
    · refine weightedSum_congr_weight _ fun k _ hk => ?_
      have := pow_mul_prod_range hq (Nat.one_le_iff_ne_zero.2 (hk hS))
      rw [← Ring.factorial_mul_choose_eq_prod] at this
      simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Algebra.algebraMap_self,
        RingHom.id_apply]
      linear_combination -this
    · intro B _ hB
      rw [polarCoeff_sub, polarCoeff_one, ite_eq_right hB.ne_empty, sub_zero, hmean,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.factorial_mul_choose_eq_prod,
        prod_range_sub_mul q hB.card_pos, mul_assoc]

/-- The constant term of `Z_q` is zero. -/
theorem constantCoeff_sahiSeries (h1 : ∑ x, μ x = 1) (q : ℝ) (f : ι → Ω → ℝ) :
    constantCoeff (sahiSeries q μ f) = 0 := by
  have hsub : (1 - linearSeries f) - 1 = -linearSeries f := by ring
  have hconst := constantCoeff_meanSeries_subst h1 f
  rw [sahiSeries, map_sub, map_one, powerMeanSeries, hsub]
  split_ifs with hq
  · rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by rw [hconst, PowerSeries.constantCoeff_log])]
    simp
  · simp only [onePlusPow]
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by rw [map_sub, hconst]; simp)]
    simp

variable [DecidableEq ι]

/-- **The coefficient of `t₁ t₂ ⋯ tₙ` in `Z_q`** is `Eₙ^(q)(f₁, …, fₙ)`. -/
theorem coeff_sahiSeries_sum_single [Nonempty ι] (h1 : ∑ x, μ x = 1) (q : ℝ) (f : ι → Ω → ℝ) :
    coeff (∑ j, Finsupp.single j 1) (sahiSeries q μ f) = sahiPower q μ f := by
  rw [← polarCoeff_id, polarCoeff_sahiSeries h1 q f id univ_nonempty]
  rfl

/-- **All coefficients of `Z_q`**: the coefficient of `∏ j, t_j^(α_j)` is the functional of the list
in which each `f_j` is repeated `α_j` times, divided by `∏ j, α_j!`. -/
theorem coeff_sahiSeries (h1 : ∑ x, μ x = 1) (q : ℝ) (f : ι → Ω → ℝ) {α : ι →₀ ℕ} (hα : α ≠ 0) :
    coeff α (sahiSeries q μ f) =
      sahiPower q μ (fun x : Σ j, Fin (α j) => f x.1) / ∏ j, (α j)! := by
  have he : exponentOf (Sigma.fst : (Σ j, Fin (α j)) → ι) univ = α := by
    ext i
    rw [exponentOf, _root_.sum_apply, Fintype.sum_sigma]
    simp [Finsupp.single_apply]
  have hne : (univ : Finset (Σ j, Fin (α j))).Nonempty := by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hα
    exact ⟨⟨j, ⟨0, Nat.pos_of_ne_zero hj⟩⟩, mem_univ _⟩
  have h := polarCoeff_sahiSeries h1 q f Sigma.fst hne
  have h0 : (∏ j, ((α j)! : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (α j).factorial_ne_zero
  rw [polarCoeff, he, Finsupp.prod_fintype _ _ fun _ => rfl] at h
  push_cast at h ⊢
  rw [eq_div_iff h0, mul_comm, h]
  rfl

end Coefficients

section Associated


variable [Fintype ι] [DecidableEq ι] {V : Type*} [Fintype V] [DecidableEq V] [Preorder V]
  {ν : V → ℝ}

/-- **Exponent one half, for all coefficients.** For `1/2 ≤ q ≤ 1` and nonnegative increasing
functions on a finite poset with an associated law all coefficients of `Z_q` are nonnegative. -/
theorem coeff_sahiSeries_nonneg {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hν : IsAssociated ν)
    (hν0 : 0 ≤ ν) (h1 : ∑ v, ν v = 1) {f : ι → V → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf : ∀ i, Monotone (f i)) (α : ι →₀ ℕ) : 0 ≤ coeff α (sahiSeries q ν f) := by
  obtain rfl | hα := eq_or_ne α 0
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_sahiSeries h1]
  rw [coeff_sahiSeries h1 q f hα]
  have : Nonempty (Σ j, Fin (α j)) := by
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hα
    exact ⟨j, ⟨0, Nat.pos_of_ne_zero hj⟩⟩
  exact div_nonneg (sahiPower_nonneg hq hq1 hν hν0 h1 (fun x => hf0 x.1) fun x => hf x.1)
    (Nat.cast_nonneg _)

end Associated

end PosetLaws.Sahi
