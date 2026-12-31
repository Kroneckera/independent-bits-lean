/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.DecayRate

/-!
# The scale of the uniform subcritical estimates

Outline: `GUIDE.md` §12.6.

The uniform estimates below the critical bias are stated for a positive inverse correlation length
`λ` (`Lattice.invCorrLength`), and their constants are functions of the dimension and of the scale
`B = 2 + 1 / p + 1 / λ` (`Lattice.subcriticalScale`). The bounds `1 / p ≤ B` and `1 / λ ≤ B` are in
`Percolation.Lattice.DecayRate`. Here are the bounds that use `λ > 0`.

* `Lattice.lt_one_of_invCorrLength_pos`: if `λ > 0`, then `p < 1`.
* `Lattice.three_le_subcriticalScale`: `3 ≤ B`. The estimates of the renewal structure use the
  integer `⌈B⌉ ≥ 4` (`Lattice.four_le_ceil_subcriticalScale`, `Lattice.inv_ceil_le_invCorrLength`).
* `Lattice.neg_log_le_log_subcriticalScale`, `Lattice.invCorrLength_le_subcriticalScale`:
  `log (1 / p) ≤ log B` and `λ ≤ B`.
* `Lattice.one_div_subcriticalScale_le_one_sub`: `1 / B ≤ 1 - p`, so a positive inverse correlation
  length also keeps the bias away from `1`.
* `Lattice.correctionExponent d = 12 d ^ 3`: the exponent of the polynomial correction to the
  exponential decay of the two-point function (`Percolation.Lattice.Subcritical.Halving`).
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- The inverse correlation length vanishes at `p = 1`, since all sites are connected. -/
theorem lt_one_of_invCorrLength_pos (h : 0 < invCorrLength d p) : p < 1 := by
  refine lt_of_le_of_ne p.property.2 fun hp => ?_
  have := h.trans_le (invCorrLength_le_neg_log d p)
  simp [hp] at this

/-- The parameter `B` is at least `3` for a positive bias. -/
theorem three_le_subcriticalScale (d : ℕ) (hp : 0 < p) : 3 ≤ subcriticalScale d p := by
  have h1 := one_div_nonneg.2 (invCorrLength_nonneg d p)
  have h2 := one_le_one_div (show (0 : ℝ) < p from hp) p.property.2
  rw [subcriticalScale]
  linarith

/-- Below criticality `B > 3`, because `1 / p ≥ 1` and `1 / λ > 0`. -/
theorem four_le_ceil_subcriticalScale (hl : 0 < invCorrLength d p) :
    4 ≤ ⌈subcriticalScale d p⌉₊ := by
  have h1 : 0 < 1 / invCorrLength d p := one_div_pos.2 hl
  have h2 : 1 ≤ 1 / (p : ℝ) :=
    one_le_one_div (show (0 : ℝ) < p from pos_of_invCorrLength_pos hl) p.property.2
  have h3 : (3 : ℝ) < subcriticalScale d p := by rw [subcriticalScale]; linarith
  exact Nat.lt_ceil.2 (by exact_mod_cast h3)

/-- The reciprocal of `⌈B⌉` is at most `1 / B`. -/
theorem inv_ceil_le_one_div (d : ℕ) (p : unitInterval) :
    (⌈subcriticalScale d p⌉₊ : ℝ)⁻¹ ≤ 1 / subcriticalScale d p := by
  rw [one_div]
  exact inv_anti₀ (subcriticalScale_pos d p) (Nat.le_ceil _)

/-- The reciprocal of `⌈B⌉` is at most the inverse correlation length. -/
theorem inv_ceil_le_invCorrLength (hl : 0 < invCorrLength d p) :
    (⌈subcriticalScale d p⌉₊ : ℝ)⁻¹ ≤ invCorrLength d p :=
  (inv_ceil_le_one_div d p).trans (one_div_subcriticalScale_le_invCorrLength hl)

/-- The number `log (1 / p)` is at most `log B`. -/
theorem neg_log_le_log_subcriticalScale (d : ℕ) (hp : 0 < p) :
    -Real.log p ≤ Real.log (subcriticalScale d p) := by
  rw [← Real.log_inv, ← one_div]
  exact Real.log_le_log (one_div_pos.2 hp) (one_div_le_subcriticalScale d p)

/-- The inverse correlation length is at most the parameter `B`. -/
theorem invCorrLength_le_subcriticalScale (d : ℕ) (p : unitInterval) :
    invCorrLength d p ≤ subcriticalScale d p := by
  rcases (invCorrLength_nonneg d p).eq_or_lt with h | h
  · exact h ▸ (subcriticalScale_pos d p).le
  · exact ((invCorrLength_le_neg_log d p).trans
      (neg_log_le_log_subcriticalScale d (pos_of_invCorrLength_pos h))).trans
        (Real.log_le_self (subcriticalScale_pos d p).le)

/-- If the inverse correlation length is positive, then the bias differs from `1` by at least
`1 / B`. This follows from `λ ≤ log (1 / p) ≤ (1 - p) / p`. -/
theorem one_div_subcriticalScale_le_one_sub (h : 0 < invCorrLength d p) :
    1 / subcriticalScale d p ≤ 1 - p := by
  have hp : (0 : ℝ) < p := pos_of_invCorrLength_pos h
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 (lt_one_of_invCorrLength_pos h)
  have h1 : invCorrLength d p ≤ (1 - p) / p := by
    have := Real.one_sub_inv_le_log_of_pos hp
    rw [sub_div, div_self hp.ne', one_div]
    linarith [invCorrLength_le_neg_log d p]
  have h2 : p / (1 - p) ≤ 1 / invCorrLength d p := by
    rw [← one_div_div]
    exact one_div_le_one_div_of_le h h1
  refine (one_div_le (subcriticalScale_pos d p) hp1).2 ?_
  have h3 : 1 / (1 - p : ℝ) = 1 + p / (1 - p) := by
    field_simp
    ring
  rw [h3, subcriticalScale]
  linarith [one_div_pos.2 hp]

/-- The exponent `12 d ^ 3` of the polynomial correction to the exponential decay: if the inverse
correlation length is positive, then `τ(0, x) ≥ exp (-ξ(x)) (B (1 + ‖x‖)) ^ (-12 d ^ 3)`. -/
def correctionExponent (d : ℕ) : ℕ := 12 * d ^ 3

/-- Unfolding of `Lattice.correctionExponent`. -/
theorem correctionExponent_def (d : ℕ) : correctionExponent d = 12 * d ^ 3 :=
  rfl

end Percolation.Lattice
