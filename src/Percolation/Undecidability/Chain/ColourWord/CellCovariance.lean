/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.CellRestriction

/-!
# Increment bounds within one cell

See `GUIDE.md` §10. Two independent samples turn the covariance into the expectation of
the product of their positive increments. Those increments are increasing in the second
sample and decreasing in the first, so two applications of positive correlation suffice.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord.Cell

open Finset

variable {n : ℕ} (a : Cell n)

/-- Averaging a sum of two readings. -/
theorem avg_add (f g : Fin n → ℝ) : lawExp a.wt (fun p => f p + g p) =
    lawExp a.wt f + lawExp a.wt g := map_add (lawExp a.wt) f g

/-- Averaging a difference of readings. -/
theorem avg_sub (f g : Fin n → ℝ) : lawExp a.wt (fun p => f p - g p) =
    lawExp a.wt f - lawExp a.wt g := map_sub (lawExp a.wt) f g

/-- Extract a common left factor from a cell average. -/
theorem avg_const_mul (z : ℝ) (f : Fin n → ℝ) :
    lawExp a.wt (fun p => z * f p) = z * lawExp a.wt f := map_smul (lawExp a.wt) z f

/-- Extract a common right factor from a cell average. -/
theorem avg_mul_const (f : Fin n → ℝ) (z : ℝ) :
    lawExp a.wt (fun p => f p * z) = lawExp a.wt f * z := by
  simp only [lawExp_apply, sum_mul, mul_assoc]

/-- Swap two independent draws from the cell. -/
theorem avg_swap (f : Fin n → Fin n → ℝ) :
    lawExp a.wt (fun p => lawExp a.wt (f p)) =
      lawExp a.wt (fun q => lawExp a.wt (fun p => f p q)) := by
  simp only [lawExp_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

/-- Symmetrising the covariance uses two independent samples. -/
theorem double_cov (f g : Fin n → ℝ) :
    lawExp a.wt (fun p => lawExp a.wt fun q => (f q - f p) * (g q - g p)) =
      2 * (lawExp a.wt (fun p => f p * g p) - lawExp a.wt f * lawExp a.wt g) := by
  simp only [sub_mul, mul_sub, avg_sub, avg_const, avg_const_mul, avg_mul_const]
  ring

private theorem correlated {f g : Fin n → ℝ} (h : ∀ p q, 0 ≤ (f q - f p) * (g q - g p)) :
    lawExp a.wt f * lawExp a.wt g ≤ lawExp a.wt (fun p => f p * g p) := by
  have h' := a.le_avg (fun p => a.le_avg (h p))
  rw [a.double_cov] at h'
  linarith only [h']

private theorem correlated_rises (i j : Fin 4) :
    a.inc i * a.inc j ≤ lawExp a.wt fun p => lawExp a.wt fun q => a.rise i p q * a.rise j p q := by
  have hanti (i) : Antitone fun p => lawExp a.wt (a.rise i p) := fun p q hpq =>
    lawExp_mono a.nn fun r => max_le_max (sub_le_sub_left (a.mono i hpq) _) le_rfl
  have hmono (i p) : Monotone (a.rise i p) := fun q r hqr =>
    max_le_max (sub_le_sub (a.mono i hqr) le_rfl) le_rfl
  have outer := a.correlated (f := fun p => lawExp a.wt (a.rise i p))
    (g := fun p => lawExp a.wt (a.rise j p)) (fun p q => by
      rcases le_total p q with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti i h))
          (sub_nonpos.mpr (hanti j h))
      · exact mul_nonneg (sub_nonneg.mpr (hanti i h)) (sub_nonneg.mpr (hanti j h)))
  refine outer.trans (lawExp_mono a.nn fun p => a.correlated ?_)
  intro q r
  rcases le_total q r with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hmono i p h)) (sub_nonneg.mpr (hmono j p h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono i p h))
      (sub_nonpos.mpr (hmono j p h))

/-- A pair of channels cannot both have large increments and small covariance. -/
theorem inc_mul_le_cov (i j : Fin 4) :
    a.inc i * a.inc j ≤ lawExp a.wt (fun p => a.v i p * a.v j p) - a.mean i * a.mean j := by
  let F (p q) := a.rise i p q * a.rise j p q
  have he (p q) : (a.v i q - a.v i p) * (a.v j q - a.v j p) = F p q + F q p := by
    rcases le_total p q with h | h
    · simp only [F, rise, max_eq_left (sub_nonneg.mpr (a.mono i h)),
        max_eq_left (sub_nonneg.mpr (a.mono j h)), max_eq_right (sub_nonpos.mpr (a.mono i h)),
        zero_mul, add_zero]
    · simp only [F, rise, max_eq_left (sub_nonneg.mpr (a.mono i h)),
        max_eq_left (sub_nonneg.mpr (a.mono j h)), max_eq_right (sub_nonpos.mpr (a.mono i h)),
        zero_mul, zero_add]
      ring
  have h := a.double_cov (a.v i) (a.v j)
  simp only [he, avg_add] at h
  rw [← a.avg_swap F] at h
  unfold mean
  exact (a.correlated_rises i j).trans (le_of_eq (by
    unfold F at h
    linarith only [h]))

/-- The mean absolute deviation is bounded by twice the ordered increment. -/
theorem mad_le (i : Fin 4) : lawExp a.wt (fun p => |a.v i p - a.mean i|) ≤ 2 * a.inc i := by
  have h (p q : Fin n) : |a.v i p - a.v i q| = a.rise i p q + a.rise i q p := by
    unfold rise
    rcases le_total (a.v i p) (a.v i q) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h), add_zero, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h), zero_add]
  have h' (p : Fin n) : |a.v i p - a.mean i| ≤
      lawExp a.wt (fun q => |a.v i p - a.v i q|) := by
    simpa only [avg_sub, avg_const, mean] using
      abs_lawExp_le a.nn (fun q => a.v i p - a.v i q)
  refine (lawExp_mono a.nn h').trans_eq ?_
  simp only [h, avg_add]
  rw [← a.avg_swap (a.rise i), two_mul]
  rfl

/-- A two-point law at the ends of an interval maximises the increment at fixed mean. -/
theorem inc_interval (i : Fin 4) {A B : ℝ}
    (h : ∀ p, a.v i p ∈ Set.Icc A B) :
    a.inc i * (B - A) ≤ (a.mean i - A) * (B - a.mean i) := by
  have bound (p q) : a.rise i p q * (B - A) ≤ (a.v i q - A) * (B - a.v i p) := by
    unfold rise
    rcases le_total (a.v i p) (a.v i q) with hp | hp
    · rw [max_eq_left (sub_nonneg.mpr hp)]
      linarith only [mul_nonneg (sub_nonneg.mpr (h p).1) (sub_nonneg.mpr (h q).2)]
    · rw [max_eq_right (sub_nonpos.mpr hp), zero_mul]
      exact mul_nonneg (sub_nonneg.mpr (h q).1) (sub_nonneg.mpr (h p).2)
  have H := lawExp_mono a.nn (fun p => lawExp_mono a.nn (bound p))
  simpa only [avg_mul_const, avg_const_mul, avg_sub, avg_const, inc, mean] using H

end Percolation.BondChain.ColourWord.Cell
