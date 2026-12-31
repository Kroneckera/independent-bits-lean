/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.DecayNorm
public import Percolation.Lattice.Subcritical.Renewal.NoCut
public import Percolation.Lattice.Subcritical.Scale

/-!
# The tilted weight of the clusters without a clean site

Outline: `GUIDE.md` §12.12.

Let `t` be a supporting tilt of the decay rate. The tilted weight `exp (t · v) D(v)` of the clusters
that connect `0` to `v` without a clean site between them decays exponentially in `v`. The rate
depends on the bias only through `B = 2 + 1 / p + 1 / λ`.

* `Lattice.tilted_direct_le_exp`: the bound with the scale `decayScale d ⌈B⌉`.
* `Lattice.tsum_exp_mul_tilted_direct_le`, `Lattice.tilted_direct_le`: the exponential moment, and
  the pointwise bound, with the scale `cutLength d p`.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

variable {x : Site d} {t : Fin d → ℝ}

/-- The scale of the renewal estimate is positive. -/
theorem cutLength_pos (d : ℕ) (p : unitInterval) : 0 < cutLength d p :=
  Real.exp_pos _

/-- A supporting tilt at a site `x ≠ 0` does not vanish below criticality. -/
theorem IsSupportingTilt.ne_zero (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) : t ≠ 0 := by
  rintro rfl
  simpa using hl.trans_le (ht.invCorrLength_le_mul_norm hx)

/-- **The tilted weight of the clusters without a clean site** strictly between `0` and `v` decays
exponentially in `v`, for every supporting tilt, on the explicit scale `decayScale d ⌈B⌉`. -/
theorem tilted_direct_le_exp (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) (v : Site d) :
    tilted t ((tiltHeight t).direct p c) v ≤
      6 * Real.exp (-(supNorm v / decayScale d ⌈subcriticalScale d p⌉₊)) := by
  have hp := pos_of_invCorrLength_pos hl
  set B := subcriticalScale d p with hB
  have hB0 : 0 < B := subcriticalScale_pos d p
  have hBle : B ≤ ⌈B⌉₊ := Nat.le_ceil B
  have hinv : (⌈B⌉₊ : ℝ)⁻¹ ≤ 1 / B := by
    rw [one_div]
    exact inv_anti₀ hB0 hBle
  have hβ : 4 ≤ ⌈B⌉₊ := four_le_ceil_subcriticalScale hl
  obtain ⟨i₀, σ, hr⟩ := exists_hasAxis_tiltHeight (ht.ne_zero hl hx)
  have h := exp_mul_direct_le hr hβ
    (hinv.trans (one_div_subcriticalScale_le d hp))
    (hinv.trans (one_div_subcriticalScale_le_one_sub hl))
    (hinv.trans (one_div_subcriticalScale_le_invCorrLength hl))
    ((invCorrLength_le_subcriticalScale d p).trans hBle) ht.norm_le
    (ht.invCorrLength_le_mul_norm hx)
    (fun y => by rw [norm_mul_tiltHeight]; exact ht.exp_sum_mul_twoPoint_le_one y)
    (twoPoint_le_exp_neg_mul_supNorm p) v
  rw [norm_mul_tiltHeight] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((mul_le_mul_right ((tiltHeight t).direct_le_direct_false p c v) _).trans h)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at h'

/-- Twice the decay scale is at most `cutLength d p`, and so is the total mass of an exponential
with this scale. -/
theorem two_mul_decayScale_le_cutLength (hl : 0 < invCorrLength d p) :
    2 * (decayScale d ⌈subcriticalScale d p⌉₊ : ℝ) ≤ cutLength d p ∧
      6 * (1 + 4 * (d : ℝ) * decayScale d ⌈subcriticalScale d p⌉₊) ^ d ≤ cutLength d p := by
  have hd : 1 ≤ d := dim_pos_of_invCorrLength_pos hl
  have h := (six_mul_pow_decayScale_le hd (four_le_ceil_subcriticalScale hl)).trans
    (exp_scaleBase_pow_le_cutLength (two_le_subcriticalScale d p))
  refine ⟨le_trans ?_ h, h⟩
  set M : ℝ := ((decayScale d ⌈subcriticalScale d p⌉₊ : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : M ≤ d * M := le_mul_of_one_le_left hM hd1
  have h2 : 1 + 4 * (d : ℝ) * M ≤ (1 + 4 * (d : ℝ) * M) ^ d :=
    le_self_pow₀ (by linarith [mul_nonneg (zero_le_one.trans hd1) hM]) (by omega)
  linarith

/-- **The renewal estimate**, in `ℝ≥0∞`. -/
theorem tsum_ofReal_exp_mul_tilted_direct_le (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) :
    ∑' v, ENNReal.ofReal (Real.exp (supNorm v / cutLength d p) *
      tilted t ((tiltHeight t).direct p c) v) ≤ ENNReal.ofReal (cutLength d p) := by
  obtain ⟨hME, hsum⟩ := two_mul_decayScale_le_cutLength hl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast dim_pos_of_invCorrLength_pos hl
  have hbound := tilted_direct_le_exp hl hx ht c
  have hM0 : 0 < (decayScale d ⌈subcriticalScale d p⌉₊ : ℝ) := by
    have hd := dim_pos_of_invCorrLength_pos hl
    have hβ := four_le_ceil_subcriticalScale hl
    have h1 := le_decayScale hd hβ
    have h2 : 0 < scaleBase d ⌈subcriticalScale d p⌉₊ ^ 4 :=
      pow_pos (by have := le_scaleBase hd hβ; omega) _
    exact_mod_cast (show 0 < decayScale d ⌈subcriticalScale d p⌉₊ by omega)
  set M : ℝ := ((decayScale d ⌈subcriticalScale d p⌉₊ : ℕ) : ℝ)
  have hterm : ∀ v : Site d, ENNReal.ofReal (Real.exp (supNorm v / cutLength d p) *
      tilted t ((tiltHeight t).direct p c) v) ≤
        ENNReal.ofReal 6 * ENNReal.ofReal (Real.exp (-(1 / (2 * d * M) * oneNorm v))) := by
    intro v
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (supNorm v / cutLength d p) * tilted t ((tiltHeight t).direct p c) v
        ≤ Real.exp (supNorm v / (2 * M)) * (6 * Real.exp (-(supNorm v / M))) := by
          gcongr
          · exact tilted_nonneg t _ v
          · exact hbound v
      _ = 6 * Real.exp (-(supNorm v / (2 * M))) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          field_simp
          ring
      _ ≤ 6 * Real.exp (-(1 / (2 * d * M) * oneNorm v)) := by
          gcongr
          have h : (oneNorm v : ℝ) ≤ d * supNorm v := by exact_mod_cast oneNorm_le_mul_supNorm v
          calc 1 / (2 * d * M) * oneNorm v ≤ 1 / (2 * d * M) * (d * supNorm v) := by gcongr
            _ = supNorm v / (2 * M) := by field_simp
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ← stepSum]
  refine (mul_le_mul_right (stepSum_le d (by positivity)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hsum)
  congr 2
  field_simp
  ring

/-- **The renewal estimate.** For a supporting tilt `t` at a site `x ≠ 0` let `D(v)` be the weight
of the finite clusters of `0` that contain `v` and have no clean site strictly between `0` and `v`.
Then `exp (t · v) D(v)` is summable against the weight `exp (‖v‖ / E)`, `E = cutLength d p`. -/
theorem summable_exp_mul_tilted_direct (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) :
    Summable fun v => Real.exp (supNorm v / cutLength d p) *
      tilted t ((tiltHeight t).direct p c) v := by
  have h := ENNReal.summable_toReal
    ((tsum_ofReal_exp_mul_tilted_direct_le hl hx ht c).trans_lt ENNReal.ofReal_lt_top).ne
  refine h.congr fun v => ENNReal.toReal_ofReal ?_
  exact mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ v)

/-- **The renewal estimate**: `∑ exp (‖v‖ / E) exp (t · v) D(v) ≤ E` with the explicit constant
`E = cutLength d p = exp (B ^ cutExponent d)`. -/
theorem tsum_exp_mul_tilted_direct_le (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (c : Bool) :
    ∑' v, Real.exp (supNorm v / cutLength d p) * tilted t ((tiltHeight t).direct p c) v ≤
      cutLength d p := by
  have h := tsum_ofReal_exp_mul_tilted_direct_le hl hx ht c
  rwa [← ENNReal.ofReal_tsum_of_nonneg
    (fun v => mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ v))
    (summable_exp_mul_tilted_direct hl hx ht c),
    ENNReal.ofReal_le_ofReal_iff (cutLength_pos d p).le] at h

/-- The pointwise form of the renewal estimate. -/
theorem tilted_direct_le (hl : 0 < invCorrLength d p) (hx : x ≠ 0) (ht : IsSupportingTilt p x t)
    (c : Bool) (v : Site d) : tilted t ((tiltHeight t).direct p c) v ≤
      cutLength d p * Real.exp (-(supNorm v / cutLength d p)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
  exact ((summable_exp_mul_tilted_direct hl hx ht c).le_tsum v fun w _ =>
    mul_nonneg (Real.exp_nonneg _) (tilted_nonneg t _ w)).trans
      (tsum_exp_mul_tilted_direct_le hl hx ht c)

end Percolation.Lattice
