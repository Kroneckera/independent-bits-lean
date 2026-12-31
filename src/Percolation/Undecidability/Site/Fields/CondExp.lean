/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ConditionalMean
public import Percolation.Undecidability.Site.Fields.PortGuards

/-!
# The expectation conditional on all guards

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`σ.EH φ = E[σ.guards univ · φ] / E[σ.guards univ]` is the expectation conditional on the event that
all guards of a setup `σ` are on (`BernoulliCube.bernCondExp` for the weight `σ.guards univ`), a
positive linear functional, and `σ.covH X Y` the covariance under this expectation.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

variable (σ : Setup)

/-- The expectation conditional on all guards. -/
noncomputable def EH (φ : (Fin σ.n → Bool) → ℝ) : ℝ :=
  bernCondExp σ.p (σ.guards univ) φ

/-- The covariance under the expectation conditional on all guards. -/
noncomputable def covH (X Y : (Fin σ.n → Bool) → ℝ) : ℝ :=
  σ.EH (fun ω => X ω * Y ω) - σ.EH X * σ.EH Y

/-! ### A positive linear functional -/

variable (φ ψ : (Fin σ.n → Bool) → ℝ)

/-- The conditional expectation is additive. -/
theorem EH_add : σ.EH (fun ω => φ ω + ψ ω) = σ.EH φ + σ.EH ψ := bernCondExp_add _ _ φ ψ

/-- The conditional expectation of a difference. -/
theorem EH_sub : σ.EH (fun ω => φ ω - ψ ω) = σ.EH φ - σ.EH ψ := bernCondExp_sub _ _ φ ψ

/-- The conditional expectation of a negative. -/
theorem EH_neg : σ.EH (fun ω => -φ ω) = -σ.EH φ := bernCondExp_neg _ _ φ

/-- The conditional expectation is homogeneous. -/
theorem EH_const_mul (c : ℝ) : σ.EH (fun ω => c * φ ω) = c * σ.EH φ := bernCondExp_const_mul _ _ φ c

/-- The conditional expectation of a finite sum. -/
theorem EH_finset_sum {α : Type*} (S : Finset α) (φ : α → (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun ω => ∑ a ∈ S, φ a ω) = ∑ a ∈ S, σ.EH (φ a) :=
  bernCondExp_finset_sum _ _ S φ

variable {φ ψ}

/-- The conditional expectation depends only on the values where all guards are on. -/
theorem EH_congr (h : ∀ ω, σ.guards univ ω * φ ω = σ.guards univ ω * ψ ω) :
    σ.EH φ = σ.EH ψ := by
  rw [EH, EH, bernCondExp, bernCondExp, bernExp_congr _ h]

/-- The conditional expectation is monotone. -/
theorem EH_mono (h : ∀ ω, φ ω ≤ ψ ω) : σ.EH φ ≤ σ.EH ψ :=
  bernCondExp_mono σ.isBias (σ.guards_nonneg · univ) h

/-- A nonnegative function has a nonnegative conditional expectation. -/
theorem EH_nonneg (h : ∀ ω, 0 ≤ φ ω) : 0 ≤ σ.EH φ :=
  bernCondExp_nonneg σ.isBias (σ.guards_nonneg · univ) h

/-- The conditional expectation of a constant. -/
theorem EH_const (ht : σ.t ≤ 1 / 1000) (c : ℝ) : σ.EH (fun _ => c) = c :=
  bernCondExp_const (bernExp_guards_univ_pos ht) c

variable {σ}

/-- The conditional expectation of the complement `1 - φ`. -/
theorem EH_one_sub (ht : σ.t ≤ 1 / 1000) (φ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun ω => 1 - φ ω) = 1 - σ.EH φ :=
  bernCondExp_one_sub (bernExp_guards_univ_pos ht) φ

/-- An upper bound of the function bounds its conditional expectation. -/
theorem EH_le_of_le (ht : σ.t ≤ 1 / 1000) {c : ℝ} (h : ∀ ω, φ ω ≤ c) : σ.EH φ ≤ c :=
  (σ.EH_mono h).trans_eq (σ.EH_const ht c)

/-- The conditional mean of a function with values in `[0, 1]` lies in `[0, 1]`. -/
theorem EH_mem_Icc (ht : σ.t ≤ 1 / 1000) (h : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1) :
    σ.EH φ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨σ.EH_nonneg fun ω => (h ω).1, EH_le_of_le ht fun ω => (h ω).2⟩

/-- The triangle inequality for the conditional expectation. -/
theorem abs_EH_le (φ : (Fin σ.n → Bool) → ℝ) : |σ.EH φ| ≤ σ.EH fun ω => |φ ω| :=
  abs_bernCondExp_le σ.isBias (σ.guards_nonneg · univ) φ

/-- Means differ by at most the mean distance. -/
theorem abs_EH_sub_EH_le (φ ψ : (Fin σ.n → Bool) → ℝ) :
    |σ.EH φ - σ.EH ψ| ≤ σ.EH fun ω => |φ ω - ψ ω| :=
  abs_bernCondExp_sub_le σ.isBias (σ.guards_nonneg · univ) φ ψ

/-- A bound for the absolute value of the function bounds its conditional expectation. -/
theorem abs_EH_le_of_abs_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ ω, |φ ω| ≤ c) : |σ.EH φ| ≤ c :=
  abs_bernCondExp_le_of_abs_le σ.isBias (σ.guards_nonneg · univ) hc h

/-- The first moment is at most the root of the second. -/
theorem EH_abs_le_sqrt (φ : (Fin σ.n → Bool) → ℝ) :
    σ.EH (fun ω => |φ ω|) ≤ √(σ.EH fun ω => φ ω ^ 2) :=
  Real.le_sqrt_of_sq_le (bernCondExp_abs_sq_le σ.isBias (σ.guards_nonneg · univ) φ)

/-- A weighted first moment is at most the root of the weighted second moment. -/
theorem EH_mul_abs_le_sqrt {m f : (Fin σ.n → Bool) → ℝ} (hm : ∀ ω, m ω ∈ Set.Icc (0 : ℝ) 1) :
    σ.EH (fun ω => m ω * |f ω|) ≤ √(σ.EH fun ω => m ω * f ω ^ 2) := by
  refine le_of_eq_of_le (σ.EH_congr fun ω => ?_) ((EH_abs_le_sqrt fun ω => m ω * f ω).trans
    (Real.sqrt_le_sqrt (σ.EH_mono fun ω => ?_)))
  · rw [abs_mul, abs_of_nonneg (hm ω).1]
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (hm ω).1 (hm ω).2 two_ne_zero)
      (sq_nonneg _)

/-! ### The covariance -/

variable {X X' Y : (Fin σ.n → Bool) → ℝ}

/-- The covariance is symmetric. -/
theorem covH_comm (X Y : (Fin σ.n → Bool) → ℝ) : σ.covH X Y = σ.covH Y X := by
  simp only [covH, mul_comm]

/-- The covariance is additive in the first function. -/
theorem covH_finset_sum_left {I : Type*} (s : Finset I) (X : I → (Fin σ.n → Bool) → ℝ)
    (Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH (fun ω => ∑ i ∈ s, X i ω) Y = ∑ i ∈ s, σ.covH (X i) Y := by
  simp only [covH, sum_mul, EH_finset_sum, sum_sub_distrib]

/-- The covariance is additive in the first function. -/
theorem covH_add_left (X X' Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH (fun ω => X ω + X' ω) Y = σ.covH X Y + σ.covH X' Y := by
  simp only [covH, add_mul, EH_add]
  ring

/-- The covariance is homogeneous in the first function. -/
theorem covH_const_mul_left (c : ℝ) (X Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH (fun ω => c * X ω) Y = c * σ.covH X Y := by
  simp only [covH, mul_assoc, EH_const_mul]
  ring

/-- The covariance with a negative in the first argument. -/
theorem covH_neg_left (X Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH (fun ω => -X ω) Y = -σ.covH X Y := by
  simp only [covH, neg_mul, EH_neg]
  ring

/-- Constants do not change the covariance. -/
theorem covH_const_add_left (ht : σ.t ≤ 1 / 1000) (c : ℝ) (X Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH (fun ω => c + X ω) Y = σ.covH X Y := by
  simp only [covH, add_mul, EH_add, EH_const_mul, σ.EH_const ht]
  ring

/-- The covariance is additive in the second function. -/
theorem covH_add_right (X Y Y' : (Fin σ.n → Bool) → ℝ) :
    σ.covH X (fun ω => Y ω + Y' ω) = σ.covH X Y + σ.covH X Y' := by
  simp only [covH_comm X, covH_add_left]

/-- The covariance is homogeneous in the second function. -/
theorem covH_const_mul_right (c : ℝ) (X Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH X (fun ω => c * Y ω) = c * σ.covH X Y := by
  simp only [covH_comm X, covH_const_mul_left]

/-- The covariance with a negative in the second argument. -/
theorem covH_neg_right (X Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH X (fun ω => -Y ω) = -σ.covH X Y := by
  simp only [covH_comm X, covH_neg_left]

/-- Constants in the second function do not change the covariance. -/
theorem covH_const_add_right (ht : σ.t ≤ 1 / 1000) (c : ℝ) (X Y : (Fin σ.n → Bool) → ℝ) :
    σ.covH X (fun ω => c + Y ω) = σ.covH X Y := by
  simp only [covH_comm X, covH_const_add_left ht]

/-- Close functions have close covariances with a bounded function. -/
theorem abs_covH_sub_le {ε : ℝ} (hY : ∀ ω, |Y ω| ≤ 1)
    (hX : σ.EH (fun ω => |X ω - X' ω|) ≤ ε) : |σ.covH X Y - σ.covH X' Y| ≤ 2 * ε := by
  have h₁ : |σ.EH fun ω => (X ω - X' ω) * Y ω| ≤ ε := (abs_EH_le _).trans <|
    (σ.EH_mono fun ω => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hY ω)).trans hX
  have h₂ : |(σ.EH X - σ.EH X') * σ.EH Y| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_EH_le_of_abs_le zero_le_one hY)).trans
      ((abs_EH_sub_EH_le X X').trans hX)
  simp only [sub_mul, EH_sub] at h₁
  rw [covH, covH, sub_sub_sub_comm, ← sub_mul, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

end Percolation.SiteRegister.Setup
