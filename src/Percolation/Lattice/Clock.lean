/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Scale

/-!
# Clocks: a scale read off from the two-point function

Outline: `GUIDE.md` §10.13.

The function `logDist p x y = -ln τ_p(x, y)` is a pseudo-metric on `ℤ^d`, by Harris' inequality. It
is at least the rate of decay `ξ_p(y - x)`, and if the inverse correlation length is positive, it is
comparable to the sup norm (`supNorm_sub_le_mul_logDist`, `logDist_le_mul_supNorm`).

A *clock* consists of labels `X_z`, one for each point `z` of the grid `{0, …, m}^d`, and of `2 d`
labels `T_i^±`, its sensors, on the lattice. No label is tied to a prescribed site. The clock is
*accepted* (`Clock.Accepts`) if the distances from the sensors `T_i^±` to `X_z` are affine functions
of `z` with the slopes `± R` in the direction `i` and `0` in the other directions, up to an error
`1`, and the labels `X_z` are at distance less than `2 d m R` from `X_0`. The unit `R` is itself
read off from the labels (`Clock.unit`). This is the picture for the equally spaced grid `X_z = h z`
and distant sensors on the axes.

The *time* `S = 2 ℓ(X_0, X_e) - ℓ(X_0, X_{2 e})`, `ℓ = logDist p`, is the defect of homogeneity of
`ℓ` under doubling (`Clock.time`). On an equally spaced grid it grows like the logarithm of the
spacing. The converse holds for every accepted clock: the time is at most a multiple of the
logarithm of the distances in the clock (`Clock.Accepts.time_le` in
`Percolation.Undecidability.Lattice.Soundness.ClockTime`).
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### The logarithmic distance -/

/-- The logarithmic distance `-ln τ_p(x, y)` of two sites. -/
noncomputable def logDist (p : unitInterval) (x y : Site d) : ℝ :=
  -Real.log (twoPoint p x y)

section LogDist

variable (p : unitInterval) (x y z : Site d)

/-- Unfolding of `Lattice.logDist`. -/
theorem logDist_def : logDist p x y = -Real.log (twoPoint p x y) :=
  rfl

/-- The logarithmic distance is nonnegative. -/
theorem logDist_nonneg : 0 ≤ logDist p x y :=
  neg_log_twoPoint_nonneg p x y

/-- The logarithmic distance vanishes on the diagonal. -/
@[simp]
theorem logDist_self : logDist p x x = 0 := by
  simp [logDist]

/-- The logarithmic distance grows at most linearly along multiples. -/
theorem logDist_zero_nsmul_le {p : unitInterval} (hp : 0 < p) (n : ℕ) (x : Site d) :
    logDist p 0 (n • x) ≤ n * logDist p 0 x := by
  have h := Real.log_le_log (pow_pos (twoPoint_pos hp 0 x) n) (twoPoint_pow_le_nsmul p x n)
  rw [Real.log_pow] at h
  rw [logDist, logDist]
  linarith

/-- The logarithmic distance is symmetric. -/
theorem logDist_comm : logDist p x y = logDist p y x := by
  rw [logDist, logDist, twoPoint_comm]

/-- The logarithmic distance is invariant under translations. -/
theorem logDist_eq_zero_sub : logDist p x y = logDist p 0 (y - x) := by
  rw [logDist, logDist, twoPoint_eq_zero_sub]

/-- **The triangle inequality** for the logarithmic distance is Harris' inequality. -/
theorem logDist_triangle : logDist p x z ≤ logDist p x y + logDist p y z := by
  rw [logDist_eq_zero_sub p x z, logDist_eq_zero_sub p x y, logDist_eq_zero_sub p y z]
  simpa [logDist] using neg_log_twoPoint_add_le p (y - x) (z - y)

/-- The rate of decay is at most the logarithmic distance. -/
theorem decayRate_sub_le_logDist : decayRate p (y - x) ≤ logDist p x y := by
  rw [logDist_eq_zero_sub]
  exact decayRate_le_neg_log p _

variable {p}

/-- The two-point function as a function of the logarithmic distance. -/
theorem exp_neg_logDist (hp : 0 < p) : Real.exp (-logDist p x y) = twoPoint p x y := by
  rw [logDist, neg_neg, Real.exp_log (twoPoint_pos hp x y)]

/-- The distance of two sites is at most `B` times the logarithmic distance. -/
theorem supNorm_sub_le_mul_logDist (hl : 0 < invCorrLength d p) :
    (supNorm (y - x) : ℝ) ≤ subcriticalScale d p * logDist p x y := by
  have h1 := (invCorrLength_mul_supNorm_le p (y - x)).trans (decayRate_sub_le_logDist p x y)
  have h2 := one_div_invCorrLength_le_subcriticalScale d p
  calc (supNorm (y - x) : ℝ) = 1 / invCorrLength d p * (invCorrLength d p * supNorm (y - x)) := by
        field_simp
    _ ≤ subcriticalScale d p * logDist p x y :=
        mul_le_mul h2 h1 (by positivity) (subcriticalScale_pos d p).le

/-- The logarithmic distance is at most `d B` times the distance of the sites. -/
theorem logDist_le_mul_supNorm (hp : 0 < p) :
    logDist p x y ≤ d * subcriticalScale d p * supNorm (y - x) := by
  have hB := two_le_subcriticalScale d p
  have h1 : logDist p x y ≤ oneNorm (y - x) * -Real.log p := by
    have h := Real.log_le_log (pow_pos (show (0 : ℝ) < p from hp) _)
      (pow_oneNorm_le_twoPoint p (y - x))
    rw [Real.log_pow] at h
    rw [logDist_eq_zero_sub, logDist]
    linarith
  have h2 : -Real.log p ≤ subcriticalScale d p :=
    (neg_log_le_log_subcriticalScale d hp).trans (Real.log_le_self (by linarith))
  calc logDist p x y ≤ oneNorm (y - x) * -Real.log p := h1
    _ ≤ oneNorm (y - x) * subcriticalScale d p := by gcongr
    _ ≤ (d * supNorm (y - x) : ℕ) * subcriticalScale d p := by
        gcongr
        exact oneNorm_le_mul_supNorm _
    _ = d * subcriticalScale d p * supNorm (y - x) := by
        push_cast
        ring

end LogDist

/-! ### Clocks -/

/-- The labels of a clock on `ℤ^d`. -/
structure Clock (d : ℕ) where
  /-- The labels `X_z` of the grid; only the points `z ∈ {0, …, m}^d` are used. -/
  grid : (Fin d → ℕ) → Site d
  /-- The sensors `T_i^+ = sensor i 1` and `T_i^- = sensor i (-1)`. -/
  sensor : Fin d → ℤˣ → Site d

namespace Clock

variable [NeZero d] (p : unitInterval) (c : Clock d)

/-- The unit `R = ℓ(T_0^+, X_e) - ℓ(T_0^+, X_0)` of a clock, with `e` the first unit vector. -/
noncomputable def unit : ℝ :=
  logDist p (c.sensor 0 1) (c.grid (Pi.single 0 1)) - logDist p (c.sensor 0 1) (c.grid 0)

/-- The time `S = 2 ℓ(X_0, X_e) - ℓ(X_0, X_{2 e})` of a clock, with `e` the first unit vector. -/
noncomputable def time : ℝ :=
  2 * logDist p (c.grid 0) (c.grid (Pi.single 0 1)) - logDist p (c.grid 0) (c.grid (Pi.single 0 2))

/-- Unfolding of `Clock.unit`. -/
theorem unit_def : c.unit p =
    logDist p (c.sensor 0 1) (c.grid (Pi.single 0 1)) - logDist p (c.sensor 0 1) (c.grid 0) :=
  rfl

/-- Unfolding of `Clock.time`. -/
theorem time_def : c.time p = 2 * logDist p (c.grid 0) (c.grid (Pi.single 0 1)) -
    logDist p (c.grid 0) (c.grid (Pi.single 0 2)) :=
  rfl

/-- The clock with the grid `{0, …, m}^d` is accepted at the bias `p`: the logarithmic distances
from its sensors are affine on the grid up to an error `1`, and the grid is not too wide. -/
structure Accepts (m : ℕ) : Prop where
  /-- The unit is positive. -/
  unit_pos : 0 < c.unit p
  /-- The grid labels are close to `X_0` in comparison with the unit. -/
  logDist_grid_lt : ∀ z : Fin d → ℕ, (∀ i, z i ≤ m) →
    logDist p (c.grid 0) (c.grid z) < 2 * d * m * c.unit p
  /-- The distances from the sensor `T_i^s` are affine with the slope `s R` in the direction `i`. -/
  abs_logDist_sensor_lt : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ m) →
    |logDist p (c.sensor i s) (c.grid z) - logDist p (c.sensor i s) (c.grid 0) -
      ((s : ℤ) : ℝ) * c.unit p * z i| < 1

end Clock

end Percolation.Lattice
