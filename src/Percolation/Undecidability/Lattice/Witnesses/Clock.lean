/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.AxisAsymptotics
public import Percolation.Undecidability.Lattice.Witnesses.Defs

/-!
# Equally spaced clocks

Outline: `GUIDE.md` §10.14.

Let `d ≥ 2` and `0 < p < p_c(ℤ^d)`. For the clock `Clock.ofSpacing d h` with the grid `X_z = h z`
and the sensors `T_i^± = ∓ h³ eᵢ`, all tests of `Clock.Accepts` hold with room to spare as the
spacing `h` tends to infinity.

* `Clock.tendsto_unit_ofSpacing`: the unit `R` tends to infinity; more precisely `R - λ h → 0`
  (`Clock.tendsto_unit_sub_ofSpacing`).
* `Clock.tendsto_mul_unit_sub_logDist_ofSpacing`: so does `2 d m R - ℓ(X_0, X_z)`.
* `Clock.tendsto_logDist_sensor_ofSpacing`: the errors of the affine approximation of the distances
  from the sensors tend to `0`.
* `Clock.tendsto_time_ofSpacing`: the time `S` tends to infinity; more precisely
  `S - (d - 1) / 2 ln h` converges (`Clock.exists_tendsto_time_sub_ofSpacing`).

The reason is the logarithmic asymptotics of the two-point function near the axes. The displacements
from a sensor to the grid have the length of order `h³` and a transverse part of order `h`, which is
negligible on the parabolic scale.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

namespace Clock

/-! ### Displacements -/

/-- The label `X_0` of an equally spaced clock is the site `0`. -/
@[simp]
theorem ofSpacing_grid_zero (d h : ℕ) : (ofSpacing d h).grid 0 = 0 := by
  ext i
  simp [ofSpacing]

/-- The grid of an equally spaced clock consists of the multiples of the spacing. -/
theorem ofSpacing_grid (d h : ℕ) (z : Fin d → ℕ) :
    (ofSpacing d h).grid z = h • fun i => (z i : ℤ) := by
  ext i
  simp [ofSpacing]

/-- The height `h³ + s h z_i` of the displacement `s (X_z - T_i^s)` over the axis `i`. -/
private def height (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) (h : ℕ) : ℕ :=
  ((h : ℤ) ^ 3 + s * (h * z i)).toNat

/-- The part of the displacement `s (X_z - T_i^s)` transverse to the axis `i`. -/
private def shift (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) (h : ℕ) : Site d :=
  fun j => if j = i then 0 else s * (h * z j)

private theorem height_spec (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) {h : ℕ} (hz : 2 * z i ≤ h) :
    ((height i s z h : ℕ) : ℤ) = h ^ 3 + s * (h * z i) ∧ (h : ℤ) ^ 3 ≤ 2 * height i s z h := by
  have h1 : (2 * (h * z i) : ℤ) ≤ h ^ 3 := by
    have h2 : (2 * z i : ℤ) ≤ h ^ 2 := by exact_mod_cast hz.trans (Nat.le_self_pow two_ne_zero h)
    calc (2 * (h * z i) : ℤ) = h * (2 * z i) := by ring
      _ ≤ h * h ^ 2 := by gcongr
      _ = _ := by ring
  have h2 : (0 : ℤ) ≤ h * z i := by positivity
  have h3 : ((height i s z h : ℕ) : ℤ) = h ^ 3 + s * (h * z i) := Int.toNat_of_nonneg <| by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> omega
  refine ⟨h3, h3 ▸ ?_⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> omega

private theorem sum_sq_shift_le (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) (h : ℕ) :
    ∑ j, (shift i s z h j : ℝ) ^ 2 ≤ h ^ 2 * ∑ j, (z j : ℝ) ^ 2 := by
  have hs : ((s : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · simpa [shift, hj] using mul_nonneg (sq_nonneg (h : ℝ)) (sq_nonneg (z i : ℝ))
  · simp only [shift, hj, ite_false]
    push_cast
    rw [mul_pow, mul_pow, hs, one_mul]

/-- The displacement from a sensor to a grid label is, up to the sign, near a positive axis. -/
private theorem logDist_sensor_ofSpacing_eq (p : unitInterval) {h : ℕ} (i : Fin d) (s : ℤˣ)
    (z : Fin d → ℕ) (hz : 2 * z i ≤ h) :
    logDist p ((ofSpacing d h).sensor i s) ((ofSpacing d h).grid z) =
      -Real.log (twoPoint p 0 (height i s z h • step i + shift i s z h)) := by
  have hsite : height i s z h • step i + shift i s z h =
      (s : ℤ) • ((ofSpacing d h).grid z - (ofSpacing d h).sensor i s) := by
    have hs : (s : ℤ) * s = 1 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [ofSpacing, shift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, step_self, nsmul_one,
        ite_true, smul_eq_mul, (height_spec j s z hz).1]
      linear_combination -(h : ℤ) ^ 3 * hs
    · simp [ofSpacing, shift, step_of_ne hj, hj]
  rw [hsite, logDist_eq_zero_sub, logDist]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [Units.val_neg, Units.val_one, neg_one_smul, twoPoint_zero_neg]

/-! ### Distances along the axes and from the sensors -/

/-- The height is `h³ (1 + o(1))`. -/
private theorem eventually_height (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) :
    ∀ᶠ h : ℕ in atTop, ((height i s z h : ℕ) : ℝ) = h ^ 3 + s * (h * z i) ∧
      (h : ℝ) ^ 3 / 2 ≤ height i s z h ∧ 0 < (h : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 * z i + 1)] with h hh
  obtain ⟨h1, h2⟩ := height_spec i s z (by omega : 2 * z i ≤ h)
  refine ⟨by exact_mod_cast h1, ?_, by exact_mod_cast (by omega : 0 < h)⟩
  rw [div_le_iff₀' two_pos]
  exact_mod_cast h2

private theorem tendsto_height (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) :
    Tendsto (height i s z) atTop atTop := by
  refine tendsto_natCast_atTop_iff.1
    (tendsto_atTop_mono' _ ((eventually_height i s z).mono fun h hh => hh.2.1) ?_)
  exact ((tendsto_pow_atTop three_ne_zero).comp
    tendsto_natCast_atTop_atTop).atTop_div_const two_pos

/-- The transverse displacement is negligible on the parabolic scale. -/
private theorem tendsto_sum_sq_shift_div (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) :
    Tendsto (fun h => (∑ j, (shift i s z h j : ℝ) ^ 2) / height i s z h) atTop (𝓝 0) := by
  have h0 : Tendsto (fun h : ℕ => 2 * (∑ j, (z j : ℝ) ^ 2) / (h : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun h => by positivity)
    ((eventually_height i s z).mono fun h hh => ?_) h0
  obtain ⟨-, h1, h2⟩ := hh
  calc (∑ j, (shift i s z h j : ℝ) ^ 2) / height i s z h
      ≤ h ^ 2 * (∑ j, (z j : ℝ) ^ 2) / (h ^ 3 / 2) := by
        gcongr
        exact sum_sq_shift_le i s z h
    _ = _ := by field_simp

/-- The logarithm of the height is `ln h³ + o(1)`. -/
private theorem tendsto_log_height_sub (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) :
    Tendsto (fun h : ℕ => Real.log (height i s z h) - Real.log ((h : ℝ) ^ 3)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun h : ℕ => 1 + ((s : ℤ) : ℝ) * z i / (h : ℝ) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := ((s : ℤ) : ℝ) * z i)).div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop) |>.const_add 1
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ((eventually_height i s z).mono fun h hh => ?_)
  obtain ⟨h3, h4, h5⟩ := hh
  have h6 : (0 : ℝ) < height i s z h := lt_of_lt_of_le (by positivity) h4
  simp only [Function.comp_apply]
  rw [← Real.log_div h6.ne' (by positivity), h3]
  congr 1
  field_simp

/-- Logarithmic asymptotics for an equally spaced clock: up to `o(1)`, the distances from the
sensors to the grid and the distances on the axes are affine functions plus a logarithm. The
constant is the same in all cases. -/
private theorem exists_tendsto_logDist (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ c : ℝ, (∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), Tendsto (fun h : ℕ =>
        logDist p ((ofSpacing d h).sensor i s) ((ofSpacing d h).grid z) -
          invCorrLength d p * (h ^ 3 + s * (h * z i)) - ((d : ℝ) - 1) / 2 * Real.log (h ^ 3))
        atTop (𝓝 c)) ∧
      ∀ (i : Fin d) (n : ℕ), 0 < n → Tendsto (fun h : ℕ =>
        logDist p 0 ((h * n) • step i) - invCorrLength d p * (h * n) -
          ((d : ℝ) - 1) / 2 * Real.log (h * n)) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_tendsto_neg_log_twoPoint_sub hd hp hpc
  refine ⟨c, fun i s z => ?_, fun i n hn => ?_⟩
  · have h := (hc i (height i s z) (shift i s z) (tendsto_height i s z)
      (fun h => by simp [shift]) (tendsto_sum_sq_shift_div i s z)).add
        ((tendsto_log_height_sub i s z).const_mul (((d : ℝ) - 1) / 2))
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_height i s z, eventually_ge_atTop (2 * z i)] with h hh hz
    rw [logDist_sensor_ofSpacing_eq p i s z hz, hh.1]
    ring
  · have h := hc i (fun h => h * n) (fun _ => 0) (tendsto_id.atTop_mul_const' hn) (fun _ => rfl)
      (by simp)
    simpa [logDist] using h

/-! ### The limits of the tests -/

variable [NeZero d]

/-- The unit of an equally spaced clock is `λ h + o(1)`. -/
theorem tendsto_unit_sub_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    Tendsto (fun h : ℕ => (ofSpacing d h).unit p - invCorrLength d p * h) atTop (𝓝 0) := by
  obtain ⟨c, hc, -⟩ := exists_tendsto_logDist hd hp hpc
  have h := (hc 0 1 (Pi.single 0 1)).sub (hc 0 1 0)
  rw [sub_self] at h
  refine h.congr fun h => ?_
  rw [unit_def]
  simp only [Pi.single_eq_same, Pi.zero_apply, Units.val_one, Int.cast_one, Nat.cast_one,
    Nat.cast_zero]
  ring

/-- The unit of an equally spaced clock tends to infinity with the spacing. -/
theorem tendsto_unit_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    Tendsto (fun h => (ofSpacing d h).unit p) atTop atTop := by
  have hl := invCorrLength_pos (by omega) hp hpc
  have h := (tendsto_unit_sub_ofSpacing hd hp hpc).add_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop hl)
  simpa using h

/-- The grid of an equally spaced clock is narrow in comparison with the unit. -/
theorem tendsto_mul_unit_sub_logDist_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    {m : ℕ} (hm : 0 < m) {z : Fin d → ℕ} (hz : ∀ i, z i ≤ m) :
    Tendsto (fun h => 2 * d * m * (ofSpacing d h).unit p -
      logDist p ((ofSpacing d h).grid 0) ((ofSpacing d h).grid z)) atTop atTop := by
  have hl := invCorrLength_pos (by omega) hp hpc
  set l := invCorrLength d p
  have hcast : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hξ : decayRate p (fun i => (z i : ℤ)) ≤ d * m * l := by
    refine (decayRate_le_invCorrLength_mul_oneNorm p _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    have h : oneNorm (fun i => (z i : ℤ)) ≤ d * m := by
      simpa [oneNorm] using Finset.sum_le_card_nsmul Finset.univ z m fun i _ => hz i
    exact_mod_cast h
  -- the slope in `h`
  have h1 : Tendsto (fun h : ℕ => (ofSpacing d h).unit p / h) atTop (𝓝 l) := by
    have h := ((tendsto_unit_sub_ofSpacing hd hp hpc).div_atTop hcast).add_const l
    rw [zero_add] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
    ring
  have h2 := (h1.const_mul (2 * d * m : ℝ)).sub (tendsto_decayRate p fun i => (z i : ℤ))
  simp only [← logDist_def] at h2
  have hpos : 0 < 2 * d * m * l - decayRate p (fun i => (z i : ℤ)) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : 0 < d * m * l := by positivity
    linarith
  refine (h2.pos_mul_atTop hpos hcast).congr' ((eventually_gt_atTop 0).mono fun h hh => ?_)
  have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  beta_reduce
  rw [ofSpacing_grid_zero, ofSpacing_grid]
  field_simp

/-- The distances from the sensors of an equally spaced clock are affine on the grid, up to
`o(1)`. -/
theorem tendsto_logDist_sensor_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ) :
    Tendsto (fun h => logDist p ((ofSpacing d h).sensor i s) ((ofSpacing d h).grid z) -
      logDist p ((ofSpacing d h).sensor i s) ((ofSpacing d h).grid 0) -
      ((s : ℤ) : ℝ) * (ofSpacing d h).unit p * z i) atTop (𝓝 0) := by
  obtain ⟨c, hc, -⟩ := exists_tendsto_logDist hd hp hpc
  have h := ((hc i s z).sub (hc i s 0)).sub
    ((tendsto_unit_sub_ofSpacing hd hp hpc).const_mul (((s : ℤ) : ℝ) * z i))
  rw [sub_self, mul_zero, sub_zero] at h
  refine h.congr fun h => ?_
  simp only [Pi.zero_apply, Nat.cast_zero]
  ring

/-- The time of an equally spaced clock is `(d - 1) / 2 ln h` plus a constant, up to `o(1)`. -/
theorem exists_tendsto_time_sub_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ c : ℝ, Tendsto (fun h : ℕ => (ofSpacing d h).time p - ((d : ℝ) - 1) / 2 * Real.log h) atTop
      (𝓝 c) := by
  obtain ⟨c, -, hc⟩ := exists_tendsto_logDist hd hp hpc
  have h := ((hc 0 1 one_pos).const_mul 2).sub (hc 0 2 two_pos)
  refine ⟨_, (h.sub_const (((d : ℝ) - 1) / 2 * Real.log 2)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with h hh
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hgrid : ∀ n : ℕ, (ofSpacing d h).grid (Pi.single 0 n) = (h * n) • step 0 := fun n => by
    ext j
    rcases eq_or_ne j 0 with rfl | hj
    · simp [ofSpacing]
    · simp [ofSpacing, step_of_ne hj, hj]
  rw [time_def, ofSpacing_grid_zero, hgrid, hgrid]
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, Real.log_mul hh' two_ne_zero]
  ring

/-- The time of an equally spaced clock tends to infinity with the spacing. -/
theorem tendsto_time_ofSpacing (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    Tendsto (fun h => (ofSpacing d h).time p) atTop atTop := by
  obtain ⟨c, hc⟩ := exists_tendsto_time_sub_ofSpacing hd hp hpc
  have ha : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := hc.add_atTop
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)
  simpa using h

end Clock

end Percolation.Lattice
