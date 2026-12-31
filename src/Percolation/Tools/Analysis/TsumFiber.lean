/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums along maps with small fibres

Mathlib-only tool. Outline: `GUIDE.md` §12.12.

* `ENNReal.tsum_le_mul_tsum_of_encard_preimage_le`: if `w a ≤ K w' (φ a)` and the fibres of `φ` have
  at most `n` points, then `∑ w ≤ n K ∑ w'`.
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- **Counting with multiplicity.** If `w a ≤ K w' (φ a)` for all `a`, and at most `n` points `a`
are mapped by `φ` to one point, then `∑ w ≤ n K ∑ w'`. -/
theorem tsum_le_mul_tsum_of_encard_preimage_le {α β : Type*} {w : α → ℝ≥0∞}
    {w' : β → ℝ≥0∞} {K : ℝ≥0∞} {n : ℕ} (φ : α → β) (hw : ∀ a, w a ≤ K * w' (φ a))
    (hφ : ∀ b, (φ ⁻¹' {b}).encard ≤ n) : ∑' a, w a ≤ n * K * ∑' b, w' b := calc
  ∑' a, w a ≤ ∑' a, K * w' (φ a) := tsum_le_tsum hw
  _ = ∑' b, ∑' a : φ ⁻¹' {b}, K * w' (φ a) := (tsum_fiberwise _ φ).symm
  _ ≤ ∑' b, n * (K * w' b) := tsum_le_tsum fun b => by
    rw [tsum_congr fun a : φ ⁻¹' {b} => by rw [show φ a = b from a.property], ENNReal.tsum_const]
    gcongr
    exact (ENat.toENNReal_mono (hφ b)).trans_eq (ENat.toENNReal_coe n)
  _ = n * K * ∑' b, w' b := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_assoc]

end ENNReal
