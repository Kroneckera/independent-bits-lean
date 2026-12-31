/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Clock
public import Percolation.Lattice.Subcritical.DecayNorm
public import Percolation.Lattice.Subcritical.Halving
public import Percolation.Undecidability.Lattice.Soundness.Constants

/-!
# The time of a clock is at most logarithmic in its distances

Outline: `GUIDE.md` §10.13.

Let `ℓ = logDist p`, let `B = subcriticalScale d p`, and suppose that the inverse correlation length
is positive. If a clock with the grid `{0, …, m}^d`, `m = clockSide d`, is accepted and the
logarithmic distances from its sensors to its grid are at most `D`, then its time is at most
`C₁ ln (B (1 + D))` with `C₁ = timeConst d` (`Clock.Accepts.time_le`).

The logarithmic distance differs from the norm `ξ` of the decay by at most a multiple of
`ln (B (1 + D))`. In units of the clock, the distances from the sensors measured in `ξ` are
therefore nearly affine on the grid. By the rigidity of clocks (`abs_clock_two_sub_two_mul_le`) the
grid itself is nearly affine in the norm `ξ`, so `ξ (X_{2 e} - X_0)` is nearly `2 ξ (X_e - X_0)`.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-! ### The logarithmic distance and the norm of the decay -/

/-- If `ℓ(x, y) ≤ 2 D`, then `ℓ(x, y)` exceeds the norm `ξ (y - x)` by at most a multiple of
`ln (B (1 + D))`. -/
theorem logDist_sub_decayRate_le (hl : 0 < invCorrLength d p) {x y : Site d} {D : ℝ} (hD : 0 ≤ D)
    (h : logDist p x y ≤ 2 * D) : logDist p x y - decayRate p (y - x) ≤
      2 * correctionExponent d * Real.log (subcriticalScale d p * (1 + D)) := by
  have hB := two_le_subcriticalScale d p
  set B := subcriticalScale d p
  have hBD : 0 ≤ B * (2 * D) := mul_nonneg (by linarith) (mul_nonneg two_pos.le hD)
  have h1 : (supNorm (y - x) : ℝ) ≤ B * (2 * D) :=
    (supNorm_sub_le_mul_logDist x y hl).trans (mul_le_mul_of_nonneg_left h (by linarith))
  have h2 : B * (1 + supNorm (y - x)) ≤ (B * (1 + D)) ^ 2 := by
    calc B * (1 + supNorm (y - x)) ≤ B * (1 + B * (2 * D)) := by gcongr
      _ ≤ B * (1 + B * (2 * D)) + (B * (B - 1) + (B * D) ^ 2) := by
          exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by linarith) (by linarith))
            (sq_nonneg _))
      _ = (B * (1 + D)) ^ 2 := by ring
  rw [logDist_eq_zero_sub]
  calc _ ≤ correctionExponent d * Real.log (B * (1 + supNorm (y - x))) :=
        neg_log_twoPoint_sub_decayRate_le hl (y - x)
    _ ≤ correctionExponent d * Real.log ((B * (1 + D)) ^ 2) := by gcongr
    _ = 2 * correctionExponent d * Real.log (B * (1 + D)) := by
        rw [Real.log_pow]
        push_cast
        ring

namespace Clock

variable [NeZero d] {c : Clock d} {D : ℝ}

/-- The norm of the decay from a sensor is nearly affine on the grid of an accepted clock. -/
private theorem Accepts.abs_decayRate_sensor_le (hl : 0 < invCorrLength d p)
    (h : c.Accepts p (clockSide d)) (hD0 : 0 ≤ D)
    (hD : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ clockSide d) →
      logDist p (c.sensor i s) (c.grid z) ≤ D)
    (i : Fin d) (s : ℤˣ) {z : Fin d → ℕ} (hz : ∀ j, z j ≤ clockSide d) :
    |decayRate p (c.grid z - c.sensor i s) - decayRate p (c.grid 0 - c.sensor i s) -
      ((s : ℤ) : ℝ) * c.unit p * z i| ≤
        1 + 2 * correctionExponent d * Real.log (subcriticalScale d p * (1 + D)) := by
  have h1 := abs_lt.1 (h.abs_logDist_sensor_lt i s z hz)
  have h0 : ∀ j, (0 : Fin d → ℕ) j ≤ clockSide d := fun _ => Nat.zero_le _
  have hz1 := logDist_sub_decayRate_le hl hD0 ((hD i s z hz).trans (by linarith))
  have hz2 := decayRate_sub_le_logDist p (c.sensor i s) (c.grid z)
  have h01 := logDist_sub_decayRate_le hl hD0 ((hD i s 0 h0).trans (by linarith))
  have h02 := decayRate_sub_le_logDist p (c.sensor i s) (c.grid 0)
  rw [abs_le]
  constructor <;> linarith

/-- The norm of the decay is nearly homogeneous under doubling on the grid of an accepted clock. -/
private theorem Accepts.abs_decayRate_two_sub_le (hl : 0 < invCorrLength d p)
    (h : c.Accepts p (clockSide d)) (hD0 : 0 ≤ D)
    (hD : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ clockSide d) →
      logDist p (c.sensor i s) (c.grid z) ≤ D) :
    |decayRate p (c.grid (Pi.single 0 2) - c.grid 0) -
        2 * decayRate p (c.grid (Pi.single 0 1) - c.grid 0)| ≤ clockConst d (clockSide d) *
      (1 + 2 * correctionExponent d * Real.log (subcriticalScale d p * (1 + D))) := by
  have hR := h.unit_pos
  set R := c.unit p
  set l := invCorrLength d p
  set ε := 1 + 2 * correctionExponent d * Real.log (subcriticalScale d p * (1 + D))
  -- all displacements are measured in the unit of the clock
  let u : Site d → Fin d → ℝ := fun x k => l / R * x k
  let N : Seminorm ℝ (Fin d → ℝ) := (1 / l).toNNReal • decayNorm p
  have hNdef : ∀ x, N x = 1 / l * decayNorm p x := fun x => by
    rw [smul_apply, NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul]
  have hu : ∀ x : Site d, u x = (l / R) • fun k => (x k : ℝ) := fun x => rfl
  have hN : ∀ x : Site d, N (u x) = decayRate p x / R := fun x => by
    rw [hNdef, hu, map_smul_eq_mul, decayNorm_intCast, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hsub : ∀ x y : Site d, u x - u y = u (x - y) := fun x y => by
    ext k
    simp [u, mul_sub]
  have hsens : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ clockSide d) →
      |N (u (c.grid z - c.grid 0) - u (c.sensor i s - c.grid 0)) - N (u (c.sensor i s - c.grid 0)) -
        ((s : ℤ) : ℝ) * z i| ≤ ε / R := fun i s z hz => by
    rw [hsub, sub_sub_sub_cancel_right, hN, hN, ← decayRate_neg p (c.sensor i s - c.grid 0),
      neg_sub, ← sub_div, ← mul_div_cancel_left₀ (((s : ℤ) : ℝ) * z i) hR.ne', ← sub_div, abs_div,
      abs_of_pos hR, ← mul_assoc, mul_comm R]
    exact div_le_div_of_nonneg_right (h.abs_decayRate_sensor_le hl hD0 hD i s hz) hR.le
  have key := abs_clock_two_sub_two_mul_le (N := N) (m := clockSide d) (ε := ε / R)
    (y := fun z => u (c.grid z - c.grid 0)) (t := fun i => u (c.sensor i 1 - c.grid 0))
    (t' := fun i => u (c.sensor i (-1) - c.grid 0)) (Nat.lt_succ_self _) (fun x => ?_) ?_
    (fun z hz => ?_) (fun z hz i => by simpa using hsens i 1 z hz)
    (fun z hz i => by simpa using hsens i (-1) z hz) 0
  · rw [hN, hN, mul_div_assoc', ← sub_div, abs_div, abs_of_pos hR, mul_div_assoc',
      div_le_div_iff_of_pos_right hR] at key
    exact key
  · calc N x ≤ 1 / l * (d * l * ‖x‖) := (hNdef x).trans_le
          (mul_le_mul_of_nonneg_left (decayNorm_le_mul_norm p x) (one_div_pos.2 hl).le)
      _ = d * ‖x‖ := by field_simp
  · ext k
    simp [u]
  · have h1 := ((invCorrLength_mul_supNorm_le p _).trans (decayRate_sub_le_logDist p _ _)).trans
      (h.logDist_grid_lt z hz).le
    rw [hu, norm_smul, norm_intCast, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hR]
    exact h1

/-- **The time of a clock is at most logarithmic in its distances.** -/
theorem Accepts.time_le (hl : 0 < invCorrLength d p) (h : c.Accepts p (clockSide d))
    (hD : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ clockSide d) →
      logDist p (c.sensor i s) (c.grid z) ≤ D) :
    c.time p ≤ timeConst d * Real.log (subcriticalScale d p * (1 + D)) := by
  have h0 : ∀ j, (0 : Fin d → ℕ) j ≤ clockSide d := fun _ => Nat.zero_le _
  have hD0 : 0 ≤ D := (logDist_nonneg p _ _).trans (hD 0 1 0 h0)
  have hsingle : ∀ n ≤ 2, ∀ j, (Pi.single 0 n : Fin d → ℕ) j ≤ clockSide d := fun n hn j => by
    have := two_le_clockSide (NeZero.pos d)
    rw [Pi.single_apply]
    split_ifs <;> lia
  have h2 := abs_le.1 (h.abs_decayRate_two_sub_le hl hD0 hD)
  have hgrid : ∀ z : Fin d → ℕ, (∀ j, z j ≤ clockSide d) →
      logDist p (c.grid 0) (c.grid z) ≤ 2 * D := fun z hz => by
    have h1 := logDist_triangle p (c.grid 0) (c.sensor 0 1) (c.grid z)
    rw [logDist_comm p (c.grid 0) (c.sensor 0 1)] at h1
    linarith [hD 0 1 0 h0, hD 0 1 z hz]
  have h3 := logDist_sub_decayRate_le hl hD0 (hgrid _ (hsingle 1 one_le_two))
  have h4 := decayRate_sub_le_logDist p (c.grid 0) (c.grid (Pi.single 0 2))
  have hG : 1 / 2 ≤ Real.log (subcriticalScale d p * (1 + D)) := by
    have hB := two_le_subcriticalScale d p
    have : (2 : ℝ) ≤ subcriticalScale d p * (1 + D) :=
      hB.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    linarith [Real.one_sub_inv_le_log_of_pos two_pos, Real.log_le_log two_pos this]
  set G := Real.log (subcriticalScale d p * (1 + D))
  set κ := ((clockConst d (clockSide d) : ℕ) : ℝ)
  set C := ((correctionExponent d : ℕ) : ℝ)
  have hκ : 0 ≤ κ := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  rw [time_def]
  calc 2 * logDist p (c.grid 0) (c.grid (Pi.single 0 1)) -
        logDist p (c.grid 0) (c.grid (Pi.single 0 2))
      ≤ κ * (1 + 2 * C * G) + 2 * (2 * C * G) := by linarith
    _ ≤ κ * (2 * G + 2 * C * G) + 2 * (2 * G + 2 * C * G) := by
        have h5 : 1 ≤ 2 * G := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 hκ
        linarith
    _ = timeConst d * G := by
        rw [timeConst]
        push_cast
        ring

end Clock

end Percolation.Lattice
