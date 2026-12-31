/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ArmEvent
public import Percolation.Lattice.Subcritical.CorrelationLength

/-!
# A lower bound for the one-arm probability at the critical point

Source: *Monotone Functions of Independent Bits*, the chapter on sharpness.

For `p ≥ p_c`, in particular at the critical point, the one-arm probability of bond percolation on
`ℤ^d` is at least `(2 d) ^ (-1/2) (7 m) ^ (-(d - 1) / 2)`. A connection from `0` to a site at the
distance `2 m + 1` contains an arm of length `m` at each end, and these two arms are independent
(`Lattice.twoPoint_le_armProb_sq`). The two-point function sums to at least `1` over the sphere.

* `Lattice.one_le_mul_armProb_sq`: `1 ≤ 2 d (7 m) ^ (d - 1) π(m) ²`.
* `Lattice.le_armProb_of_criticalBias_le`: the bound for `π(m)`.
-/

@[expose] public section

open MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- **Two arms**: a site at a distance larger than `2 m` is joined to `0` with probability at most
the square of the one-arm probability at the distance `m`. -/
theorem twoPoint_le_armProb_sq (p : unitInterval) {m : ℕ} {x : Site d}
    (hx : 2 * m < supNorm x) : twoPoint p 0 x ≤ armProb d p m ^ 2 := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_armEvent_inter_le p (x := x) (y := 0) (n := m) (q := m) le_rfl (by simpa using hx))
  intro ω hω
  have hω : (network d).conn ω 0 x := hω
  obtain ⟨y, hy, h⟩ := exists_conn_inside_of_le_supNorm (n := m)
    (((network d).conn ω).symm' hω) (by rw [zero_sub, supNorm_neg]; omega)
  obtain ⟨z, hz, h'⟩ := exists_conn_inside_of_le_supNorm (n := m) hω (by rw [sub_zero]; omega)
  exact ⟨⟨y, hy, Network.conn_of_conn_inside _ h⟩, ⟨z, hz, Network.conn_of_conn_inside _ h'⟩⟩

/-- From the critical point on, `1 ≤ 2 d (7 m) ^ (d - 1) π(m) ²` for the one-arm probability `π`. -/
theorem one_le_mul_armProb_sq (hd : 0 < d) (h : criticalBias d ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ 2 * d * (7 * m : ℝ) ^ (d - 1) * armProb d p m ^ 2 := by
  have h1 := (one_le_sphereMean hd h (2 * m + 1)).trans (sphereMean_le_sum_twoPoint d p _)
  have h2 := Finset.sum_le_card_nsmul (sphere d (2 * m + 1)) (twoPoint p 0) (armProb d p m ^ 2)
    fun x hx => twoPoint_le_armProb_sq p (by rw [mem_sphere.1 hx]; omega)
  rw [nsmul_eq_mul] at h2
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  have h3 : (sphere d (2 * m + 1)).card ≤ 2 * d * (7 * m) ^ (d - 1) :=
    (card_sphere_le_mul hd _).trans (by gcongr; omega)
  exact_mod_cast h3

/-- **At the critical point long arms are at most polynomially rare**: for `p ≥ p_c` and `m ≥ 1` the
one-arm probability is at least `(2 d) ^ (-1/2) (7 m) ^ (-(d - 1) / 2)`. -/
theorem le_armProb_of_criticalBias_le (hd : 0 < d) (h : criticalBias d ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    1 / √(2 * d) * (7 * m : ℝ) ^ (-((d - 1) / 2) : ℝ) ≤ armProb d p m := by
  have h7 : (0 : ℝ) < 7 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hd' : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine le_of_sq_le_sq ?_ (armProb_nonneg d p m)
  have hsq : ((7 * m : ℝ) ^ (-((d - 1) / 2) : ℝ)) ^ 2 = ((7 * m : ℝ) ^ (d - 1))⁻¹ := by
    rw [← Real.rpow_mul_natCast h7.le, ← Real.rpow_natCast, ← Real.rpow_neg h7.le,
      Nat.cast_sub (show 1 ≤ d from hd)]
    congr 1
    push_cast
    ring
  rw [mul_pow, div_pow, Real.sq_sqrt hd'.le, one_pow, hsq, one_div, ← mul_inv,
    inv_le_iff_one_le_mul₀' (by positivity)]
  exact one_le_mul_armProb_sq hd h hm

end Percolation.Lattice
