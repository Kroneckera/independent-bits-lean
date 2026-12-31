/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Soundness.Unknowns

/-!
# Soundness of the reader

Outline: `GUIDE.md` §10.13.

Let `p` be a bias with a positive inverse correlation length, and let `1 / w` be an upper bound for
the parameter `B(p) = subcriticalScale d p`. Suppose that a reader is accepted at `p`
(`Reader.Accepts`) with the constants of
`Percolation.Undecidability.Lattice.Soundness.Constants`, and that its steps have length at most `L`
(`Reader.IsShort`).

* `Reader.Accepts.exists_value_approx`: the values that the reader assigns to the unknowns are close
  to numbers `y_j` with the common denominator `denom d L`. The error is so small that an integer
  polynomial of degree at most `r` with coefficients of absolute sum at most `H` changes by at most
  `1 / 2` between the two points.

So an integer polynomial that has integral values at the points with the denominator `denom d L` and
is less than `1 / 2` in absolute value at the values of the reader vanishes at `y`; the arithmetic
test uses this (`exists_pos_zero_of_abs_eval_zeroTest_lt_one` in
`Percolation.Undecidability.Syntax.ZeroTest`).

The numbers `y_j` are the first coordinates of the labels of the unknowns in a basis of `ℚ^d` that
consists of the most frequent steps of the grid of the reader. The constants do not depend on the
bias, and `H` enters only the comparison of the scales in `Reader.Accepts`.
-/

@[expose] public section

namespace Percolation.Lattice.Reader

variable {d : ℕ} {σ : Type*} [NeZero d] {p : unitInterval} {a : Reader d σ} {w : ℝ} {L r H : ℕ}

/-- The error of the values of the reader is at most a power of `Z` times an exponential of the
time. The vector `v` contains the coordinates of a label in the basis of the frequent steps. -/
private theorem Accepts.abs_value_sub_le {M : ℕ} {Z : ℝ} (hZ : 2 ≤ Z)
    (h : a.Accepts p w (clockSide d) (gridSide d L) M H) {j : σ} {v : Fin d → ℝ}
    (hv : ∀ i, |a.ratio p i (a.var j) - a.ratio p i a.origin - ∑ k, a.slope p i k * v k| ≤
      Real.exp (2 * rangeRate d * a.time p) *
        (Z ^ fitExp d L * Real.exp (-(fitRate d * a.time p)))) :
    |a.value p j - v 0| ≤ Z ^ (fitExp d L + d) *
      Real.exp (-((fitRate d - slopeRate d - 2 * rangeRate d) * a.time p)) := by
  have hexp : Real.exp (-((fitRate d - slopeRate d - 2 * rangeRate d) * a.time p)) =
      Real.exp (slopeRate d * a.time p) * (Real.exp (2 * rangeRate d * a.time p) *
        Real.exp (-(fitRate d * a.time p))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hZd := natCast_add_one_le_pow hZ d
  calc |a.value p j - v 0| ≤ d * (Real.exp (slopeRate d * a.time p) *
        (Real.exp (2 * rangeRate d * a.time p) *
          (Z ^ fitExp d L * Real.exp (-(fitRate d * a.time p))))) :=
        abs_inv_mulVec_sub_le h.det_slope_ne_zero (fun i => (h.abs_inv_slope_lt 0 i).le) hv
    _ ≤ Z ^ d * _ := by
        gcongr
        linarith
    _ = _ := by
        rw [hexp]
        ring

/-- The numerical estimate: a polynomial of degree at most `r` with coefficients of absolute sum at
most `H` changes little. -/
private theorem error_numeric {Z E : ℝ} {k e : ℕ} (hZ : 2 ≤ Z) (hH : (H : ℝ) ≤ Z) (hE : 0 ≤ E)
    (h : Z ^ (e + k * r + r + 2) * E ≤ 1) :
    H * r * (Z ^ k) ^ (r - 1) * (Z ^ e * E) ≤ 1 / 2 := by
  have hr := natCast_add_one_le_pow hZ r
  have hZ1 : 1 ≤ Z := one_le_two.trans hZ
  have h1 : 2 * (H * r * (Z ^ k) ^ (r - 1) * (Z ^ e * E)) ≤
      Z * (Z * Z ^ r * (Z ^ k) ^ r * (Z ^ e * E)) := by
    gcongr
    · linarith
    · exact one_le_pow₀ hZ1
    · exact Nat.sub_le r 1
  have h2 : Z * (Z * Z ^ r * (Z ^ k) ^ r * (Z ^ e * E)) = Z ^ (e + k * r + r + 2) * E := by ring
  linarith

/-- **The values of an accepted reader are nearly rational with the denominator `denom d L`.** The
error is so small that an integer polynomial of degree at most `r`, with coefficients of absolute
sum at most `H`, changes by at most `1 / 2`. -/
theorem Accepts.exists_value_approx (hd : 2 ≤ d) (hl : 0 < invCorrLength d p)
    (hB : subcriticalScale d p ≤ 1 / w) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (h : a.Accepts p w (clockSide d) (gridSide d L) (margin d L r) H)
    (hsh : a.IsShort (gridSide d L) L) :
    ∃ (y : σ → ℝ) (T ε : ℝ), (∀ j, ∃ n : ℤ, (n : ℝ) = denom d L * y j) ∧ 1 ≤ T ∧ 0 ≤ ε ∧
      (∀ j, |a.value p j| ≤ T) ∧ (∀ j, |y j| ≤ T) ∧ (∀ j, |a.value p j - y j| ≤ ε) ∧
      H * r * T ^ (r - 1) * ε ≤ 1 / 2 := by
  obtain ⟨Z, hs⟩ := h.exists_scaleBounds hl hB hH
  obtain ⟨U, hUL, hU, hwalk⟩ := h.exists_frequentSteps hd hl hL hsh hs
  have hZ1 := hs.one_le
  have hZ0 := hs.pos.le
  set y : σ → ℝ := fun j =>
    (U.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun k => ((a.var j - a.origin) k : ℝ)) 0
  have hyT : ∀ j, |y j| ≤ Z ^ (rowConst d L + 1) := fun j =>
    hs.abs_inv_mulVec_le hUL hU (h.supNorm_var_le hd hl hs.time_pos j) 0
  set E := Real.exp (-((fitRate d - slopeRate d - 2 * rangeRate d) * a.time p))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have herr : ∀ j, |a.value p j - y j| ≤ Z ^ (fitExp d L + d) * E := fun j =>
    h.abs_value_sub_le hs.two_le (h.abs_ratio_var_sub_le hd hl hL hsh hs hUL hU hwalk j)
  have hsmall : ∀ n ≤ totalExp d L r, Z ^ n * E ≤ 1 := fun n hn =>
    hs.pow_mul_exp_le_one hn (one_div_le_rate hd)
  have hT : Z ^ (rowConst d L + 1) + 1 ≤ Z ^ (rowConst d L + 2) := by
    simpa using pow_add_pow_le_pow hs.two_le (rowConst d L + 1) 0
  refine ⟨y, Z ^ (rowConst d L + 2), Z ^ (fitExp d L + d) * E, fun j => ?_, one_le_pow₀ hZ1,
    by positivity, fun j => ?_, fun j => ?_, herr, ?_⟩
  · have h1 := Matrix.exists_intCast_eq_mul_inv_mulVec (K := ℝ) hUL hU (a.var j - a.origin) 0
    rwa [Fintype.card_fin] at h1
  · linarith [abs_sub_abs_le_abs_sub (a.value p j) (y j), herr j, hyT j,
      hsmall (fitExp d L + d) (by rw [totalExp]; lia)]
  · linarith [hyT j]
  · exact error_numeric hs.two_le hs.height_le hE0 (hsmall _ (by rw [totalExp]; lia))

end Percolation.Lattice.Reader
