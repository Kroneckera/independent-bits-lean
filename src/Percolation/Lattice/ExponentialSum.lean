/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Norms
public import Percolation.Tools.Analysis.ExpSum

/-!
# Exponential sums over the lattice `ℤ^d`

Outline: `GUIDE.md` §12.5, §12.12.

* `Lattice.stepSum d s = ∑ exp (-s ‖δ‖₁)` over all `δ ∈ ℤ^d`, with values in `[0, ∞]`;
  `Lattice.stepSum_le`: it is at most `(1 + 2 / s) ^ d`.
* `Lattice.tsum_exp_neg_mul_supNorm_le`: the sum of `exp (-κ ‖v‖)` in the sup norm is at most
  `(1 + 2 d / κ) ^ d`.
-/

@[expose] public section

open scoped ENNReal

namespace Percolation.Lattice

/-- The sum of `exp (-s ‖δ‖₁)` over all `δ ∈ ℤ^d`. -/
noncomputable def stepSum (d : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' δ : Site d, ENNReal.ofReal (Real.exp (-(s * oneNorm δ)))

/-- The sum of `exp (-s ‖δ‖₁)` over `ℤ^d` is at most `(1 + 2 / s) ^ d`. -/
theorem stepSum_le (d : ℕ) {s : ℝ} (hs : 0 < s) :
    stepSum d s ≤ ENNReal.ofReal ((1 + 2 / s) ^ d) := by
  have h0 : 0 ≤ 1 + 2 / s := by positivity
  induction d with
  | zero => simp [stepSum, tsum_fintype, oneNorm]
  | succ d ih =>
    have hexp : ∀ (a : ℤ) (δ : Site d),
        ENNReal.ofReal (Real.exp (-(s * oneNorm (Fin.cons a δ : Site (d + 1))))) =
          ENNReal.ofReal (Real.exp (-(s * a.natAbs))) *
            ENNReal.ofReal (Real.exp (-(s * oneNorm δ))) := fun a δ => by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [oneNorm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_add]
      congr 2
      ring
    calc stepSum (d + 1) s
        = (∑' a : ℤ, ENNReal.ofReal (Real.exp (-(s * a.natAbs)))) * stepSum d s := by
          rw [stepSum, ← (Fin.consEquiv fun _ : Fin (d + 1) => ℤ).tsum_eq, tsum_prod',
            ← ENNReal.tsum_mul_right]
          refine tsum_congr fun a => ?_
          rw [stepSum, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun δ => hexp a δ
      _ ≤ ENNReal.ofReal (1 + 2 / s) * ENNReal.ofReal ((1 + 2 / s) ^ d) := by
          refine mul_le_mul' ?_ ih
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
            (Real.hasSum_exp_neg_mul_natAbs hs).summable]
          exact ENNReal.ofReal_le_ofReal (Real.tsum_exp_neg_mul_natAbs_le hs)
      _ = ENNReal.ofReal ((1 + 2 / s) ^ (d + 1)) := by
          rw [← ENNReal.ofReal_mul h0, pow_succ']

/-- The sum of `exp (-κ ‖v‖)` over `ℤ^d`, in the sup norm, is at most `(1 + 2 d / κ) ^ d`. -/
theorem tsum_exp_neg_mul_supNorm_le (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∑' v : Site d, ENNReal.ofReal (Real.exp (-(κ * supNorm v))) ≤
      ENNReal.ofReal ((1 + 2 * d / κ) ^ d) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have h (v : Site 0) : supNorm v = 0 := supNorm_eq_zero.2 (Subsingleton.elim v 0)
    simp [tsum_fintype, h]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [← div_div_eq_mul_div]
  refine (tsum_le_tsum fun v => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (neg_le_neg ?_))).trans (stepSum_le d (div_pos hκ hd'))
  have h : (oneNorm v : ℝ) ≤ d * supNorm v := by exact_mod_cast oneNorm_le_mul_supNorm v
  calc κ / d * oneNorm v ≤ κ / d * (d * supNorm v) := by gcongr
    _ = κ * supNorm v := by field_simp

end Percolation.Lattice
