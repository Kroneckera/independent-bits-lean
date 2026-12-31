/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.NearZero
public import Percolation.Undecidability.Reduction.Register
public import Percolation.Undecidability.Reduction.Scale

/-!
# From the readings of registers to a solution of an equation

Let `r` be a register for a class of laws, and let `P` be an equation of degree at most `g` in `b`
unknowns. The tests read a number `x`, the scale, and numbers `s₀, …, s_{b - 1}`, the parameters of
`b` registers, whose scale is `T = x ^ r.scaleExp g`.

`RegisterData.IsFor.solvable_of_readings`: if `N x ≤ 2` for the explicit natural number
`N = r.scaleFactor g (‖P‖₁ + 1)`, if `∏ sᵢ ≥ x / 2`, if all rows of the registers are small, and if
the polynomial `(∏ sᵢ) ^ g P(1 / s₀, …)` is at most `(‖P‖₁ + 1) x ^ (g + 2)`, then the equation is
solvable in positive integers. Both explicit tests, the polynomial and the quadratic one, end with
this lemma.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation.RegisterData

variable (r : RegisterData)

/-- The scale `T` of the registers is `x ^ scaleExp g`. -/
def scaleExp (g : ℕ) : ℕ :=
  r.loss + g + 2

/-- The error of a register in terms of the scale `x` is at most `errorConst * x ^ (g + 2)`. -/
def errorConst : ℕ :=
  r.const * 2 ^ r.loss

/-- The number `N` of the first residual, for an equation of degree at most `g` with `N₀` as a bound
for one plus the sum of the absolute values of the coefficients. -/
def scaleFactor (g N₀ : ℕ) : ℕ :=
  zeroConst g r.errorConst N₀ + 2 * r.threshold + 8

variable {r} {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ} {b g n : ℕ} {P : PolyList ℕ}
  {x : ℝ}

/-- The consequences of a small scale: `N x ≤ 2` for `N = scaleFactor g N₀`. -/
theorem scaleFactor_mul_le {g N₀ : ℕ} (hx : 0 < x) (h : r.scaleFactor g N₀ * x ≤ 2) :
    zeroConst g r.errorConst N₀ * x ≤ 2 ∧ r.threshold * x ≤ 1 ∧ x ≤ 1 / 4 := by
  rw [scaleFactor] at h
  push_cast at h
  have h₁ : 0 ≤ (zeroConst g r.errorConst N₀ : ℝ) * x := by positivity
  have h₂ : 0 ≤ (r.threshold : ℝ) * x := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The error of a register in terms of the scale**: for `s ≥ x / 2` and `T = x ^ scaleExp g` the
error `C T s ^ (-p)` is at most `errorConst * x ^ (g + 2)`. -/
theorem error_le {s : ℝ} (hx : 0 < x) (hs : x / 2 ≤ s) :
    r.const * x ^ r.scaleExp g * s⁻¹ ^ r.loss ≤ r.errorConst * x ^ (g + 2) := by
  have h₁ : s⁻¹ ≤ 2 / x := by
    rw [← inv_div]
    exact inv_anti₀ (half_pos hx) hs
  have h₀ : 0 ≤ s⁻¹ := inv_nonneg.2 ((half_pos hx).le.trans hs)
  calc r.const * x ^ r.scaleExp g * s⁻¹ ^ r.loss
      ≤ r.const * x ^ r.scaleExp g * (2 / x) ^ r.loss := by gcongr
    _ = r.errorConst * x ^ (g + 2) := by
        rw [scaleExp, errorConst, add_assoc, pow_add x r.loss, div_pow]
        push_cast
        field_simp

/-- **A solution from the readings of registers.** -/
theorem IsFor.solvable_of_readings (h : r.IsFor V outer) (hP : P.UsesOnly {i | i < b})
    (hg₁ : 1 ≤ g) (hg : P.degree ≤ g) (hn : r.size * b ≤ n) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ closure (V n)) {s : ℕ → ℝ} (hx : 0 < x)
    (hN : r.scaleFactor g (P.coeffSum + 1) * x ≤ 2) (hs₀ : ∀ i < b, 0 ≤ s i)
    (hs₁ : ∀ i < b, s i ≤ 1) (hprod : x / 2 ≤ ∏ i ∈ range b, s i)
    (hleak : ∀ i < b, leak (outer n) (r.size * i) r.size μ ≤ (x ^ r.scaleExp g) ^ r.order)
    (hrows : ∀ i < b, ∀ q ∈ r.rows, |q.1.value (s i) (x ^ r.scaleExp g) fun l =>
      connReading μ (shiftPairs (r.size * i) l)| ≤ (x ^ r.scaleExp g) ^ q.2)
    (heq : |recipValue b g P s| ≤ (P.coeffSum + 1) * x ^ (g + 2)) : P.HasPosRoot := by
  obtain ⟨hzero, hthr, hx4⟩ := scaleFactor_mul_le (r := r) hx hN
  have hx₁ : x ≤ 1 := by linarith
  have ha : r.scaleExp g ≠ 0 := by
    rw [scaleExp]
    omega
  -- the parameters
  have hsx (i : ℕ) (hi : i < b) : x / 2 ≤ s i := by
    refine hprod.trans ?_
    rw [← mul_prod_erase _ _ (mem_range.2 hi)]
    exact mul_le_of_le_one_right (hs₀ i hi)
      (prod_le_one₀ (fun j hj => hs₀ j (mem_range.1 (mem_of_mem_erase hj)))
        fun j hj => hs₁ j (mem_range.1 (mem_of_mem_erase hj)))
  have hs (i : ℕ) (hi : i < b) : 0 < s i := (half_pos hx).trans_le (hsx i hi)
  have hC : 1 ≤ r.errorConst := Nat.mul_pos h.const_pos (by positivity)
  refine solvable_of_abs_recipValue_le hP hg₁ hg hC hx hzero hs hs₁ hprod (fun i hi => ?_)
    (heq.trans ?_)
  · -- the register `i` gives an integer
    have hin : r.size * i + r.size ≤ n := by
      have := Nat.mul_le_mul_left r.size (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at this
      omega
    have hthr' : r.threshold * x ^ r.scaleExp g ≤ 1 := by
      refine le_trans ?_ hthr
      gcongr
      exact pow_le_of_le_one hx.le hx₁ ha
    obtain ⟨k, hk⟩ := h.sound hμ (r.size * i) hin (pow_pos hx _) hthr' (hs i hi) (hs₁ i hi)
      (hleak i hi) (hrows i hi)
    exact ⟨k, hk.trans (error_le hx (hsx i hi))⟩
  · have h₁ : (1 : ℝ) ≤ r.errorConst := by exact_mod_cast hC
    have h₂ : 0 ≤ ((P.coeffSum : ℝ) + 1) * x ^ (g + 2) := by positivity
    rw [mul_assoc]
    exact le_mul_of_one_le_left h₂ h₁

end Percolation.RegisterData
