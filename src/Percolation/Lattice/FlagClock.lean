/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Percolation.Lattice.Clock
public import Percolation.Lattice.SignedPermReal
public import Percolation.Lattice.Subcritical.AxisAsymptotics
public import Percolation.Lattice.Subcritical.Halving
public import Percolation.Tools.Analysis.FlagDefect

/-!
# A clock on `2 d + 1` sites

Outline: `GUIDE.md` §10.13.

Like the clocks of `Percolation.Lattice.Clock`, a *flag clock* reads off a scale from the
logarithmic distance `ℓ = logDist p`, but it has only `2 d + 1` labels: a center `O` and `d` pairs
of arms `X_i^±`, `i < d`. No label is tied to a prescribed site. Let `R = ℓ(O, X_{d-1}^+)` be the
*unit* and let `S_i = ℓ(O, X_i^+) + ℓ(O, X_i^-) - ℓ(X_i^+, X_i^-)` be the *defects*; they are
nonnegative by Harris' inequality. The clock is *accepted* (`FlagClock.Accepts`) if

* all arms are at distance more than `R / 2` from the center,
* all defects are less than `η R` with `η = flagEta d`, and
* `|ℓ(X_i^σ, X_j^τ) - ℓ(O, X_i^σ)| < 1` for `i < j` and all signs.

Its *time* is `S = 3 ^ (d - 1) S_{d-1}`, a multiple of the last defect.

**Soundness** (`FlagClock.Accepts.time_le`). If the inverse correlation length is positive, then the
time of an accepted clock with distances at most `L` is at most a multiple of `ln (B (1 + L))`,
`B = subcriticalScale d p`. Indeed `ℓ` differs from the norm of the decay by at most a multiple of
this logarithm, so the clock is an approximate flag for this norm (`ApproxFlag`), and the last
defect of an approximate flag is at most a multiple of the error (`flag_defect_le`).

**Witnesses** (`FlagClock.ofScale_asymptotics`). Let `d ≥ 2` and `0 < p < p_c(ℤ^d)`. The clock
`FlagClock.ofScale d h` has the center `0` and the arms `± ⌊h ^ (1 / 3 ^ i)⌋ eᵢ`. Its distances are
at most `2 d B h`, it is accepted for all large `h`, and `S - (d - 1) / 2 ln h` converges as
`h → ∞`. All tests hold with room to spare:

* `FlagClock.tendsto_unit_ofScale`: the unit `R` tends to infinity.
* `FlagClock.tendsto_logDist_sub_half_unit_ofScale`: so does `ℓ(O, X_i^σ) - R / 2`.
* `FlagClock.tendsto_mul_unit_sub_defect_ofScale`: so does `η R - S_i`.
* `FlagClock.tendsto_logDist_cross_sub_ofScale`: `ℓ(X_i^σ, X_j^τ) - ℓ(O, X_i^σ)` tends to `0`.

The factor `3` in the exponents makes the square of the length of a later arm negligible in
comparison with the length of an earlier one, so that a later arm is negligible on the parabolic
scale of the earlier one.
-/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace Percolation.Lattice

variable {d : ℕ}

/-- The labels of a flag clock on `ℤ^d`. -/
structure FlagClock (d : ℕ) where
  /-- The center `O`. -/
  center : Site d
  /-- The arms `X_i^+ = arm i 1` and `X_i^- = arm i (-1)`. -/
  arm : Fin d → ℤˣ → Site d

/-- The constant `2 * 3 ^ (d - 1) * flagDefectConst d * correctionExponent d` in the bound for the
time of a flag clock. -/
def flagClockTimeConst (d : ℕ) : ℕ :=
  2 * 3 ^ (d - 1) * flagDefectConst d * correctionExponent d

/-- Unfolding of `Lattice.flagClockTimeConst`. -/
theorem flagClockTimeConst_def (d : ℕ) :
    flagClockTimeConst d = 2 * 3 ^ (d - 1) * flagDefectConst d * correctionExponent d :=
  rfl

/-- The constant in the bound for the time of a flag clock is positive. -/
theorem flagClockTimeConst_pos (d : ℕ) [NeZero d] : 0 < flagClockTimeConst d := by
  have h1 := flagDefectConst_pos d
  have h2 := NeZero.pos d
  rw [flagClockTimeConst_def, correctionExponent_def]
  positivity

namespace FlagClock

/-! ### Units, defects, and accepted clocks -/

section Defs

variable (p : unitInterval) (c : FlagClock d)

/-- The defect `S_i = ℓ(O, X_i^+) + ℓ(O, X_i^-) - ℓ(X_i^+, X_i^-)` of a pair of arms. -/
noncomputable def defect (i : Fin d) : ℝ :=
  logDist p c.center (c.arm i 1) + logDist p c.center (c.arm i (-1)) -
    logDist p (c.arm i 1) (c.arm i (-1))

/-- Unfolding of `FlagClock.defect`. -/
theorem defect_def (i : Fin d) :
    c.defect p i = logDist p c.center (c.arm i 1) + logDist p c.center (c.arm i (-1)) -
      logDist p (c.arm i 1) (c.arm i (-1)) :=
  rfl

/-- The defects are nonnegative, by Harris' inequality. -/
theorem defect_nonneg (i : Fin d) : 0 ≤ c.defect p i := by
  have h := logDist_triangle p (c.arm i 1) c.center (c.arm i (-1))
  rw [logDist_comm p (c.arm i 1) c.center] at h
  exact sub_nonneg.2 h

/-- All distances of a flag clock that occur in its tests are at most `L`. -/
structure Bounded (L : ℝ) : Prop where
  /-- The distances from the center to the arms are at most `L`. -/
  arm_le : ∀ i σ, logDist p c.center (c.arm i σ) ≤ L
  /-- The distances of opposite arms are at most `L`. -/
  opp_le : ∀ i, logDist p (c.arm i 1) (c.arm i (-1)) ≤ L
  /-- The distances between different pairs of arms are at most `L`. -/
  cross_le : ∀ i j, i < j → ∀ σ τ, logDist p (c.arm i σ) (c.arm j τ) ≤ L

variable {p c}

/-- If the arms are at distance at most `L / 2` from the center, then all distances are at most
`L`. -/
theorem Bounded.of_arm_le {L : ℝ} (h : ∀ i σ, logDist p c.center (c.arm i σ) ≤ L / 2) :
    c.Bounded p L := by
  have key : ∀ i j σ τ, logDist p (c.arm i σ) (c.arm j τ) ≤ L := fun i j σ τ => by
    have h1 := logDist_triangle p (c.arm i σ) c.center (c.arm j τ)
    rw [logDist_comm p (c.arm i σ) c.center] at h1
    linarith [h i σ, h j τ]
  exact ⟨fun i σ => by linarith [h i σ, logDist_nonneg p c.center (c.arm i σ)],
    fun i => key i i 1 (-1), fun i j _ σ τ => key i j σ τ⟩

variable (p c) [NeZero d]

/-- The unit `R = ℓ(O, X_{d-1}^+)` of a flag clock. -/
noncomputable def unit : ℝ := logDist p c.center (c.arm ⊤ 1)

/-- The time `S = 3 ^ (d - 1) * S_{d-1}` of a flag clock, a multiple of its last defect. -/
noncomputable def time : ℝ := 3 ^ (d - 1) * c.defect p ⊤

/-- Unfolding of `FlagClock.unit`. -/
theorem unit_def : c.unit p = logDist p c.center (c.arm ⊤ 1) :=
  rfl

/-- Unfolding of `FlagClock.time`. -/
theorem time_def : c.time p = 3 ^ (d - 1) * c.defect p ⊤ :=
  rfl

/-- The time of a flag clock is nonnegative. -/
theorem time_nonneg : 0 ≤ c.time p :=
  mul_nonneg (by positivity) (c.defect_nonneg p ⊤)

/-- The flag clock is accepted at the bias `p`: its distances are those of a flag, up to an error
`1`. -/
structure Accepts : Prop where
  /-- All arms are at distance more than half the unit from the center. -/
  half_unit_lt : ∀ i σ, c.unit p / 2 < logDist p c.center (c.arm i σ)
  /-- The defects are small in comparison with the unit. -/
  defect_lt : ∀ i, c.defect p i < flagEta d * c.unit p
  /-- The arms of later pairs are as far from an arm as the center is, up to an error `1`. -/
  abs_logDist_cross_sub_lt : ∀ i j, i < j → ∀ σ τ,
    |logDist p (c.arm i σ) (c.arm j τ) - logDist p c.center (c.arm i σ)| < 1

variable {p c}

/-- The unit of an accepted flag clock is positive. -/
theorem Accepts.unit_pos (h : c.Accepts p) : 0 < c.unit p :=
  pos_of_mul_pos_right ((c.defect_nonneg p ⊤).trans_lt (h.defect_lt ⊤))
    (Rat.cast_nonneg.2 (flagEta_pos d).le)

/-! ### Soundness: the time of an accepted clock -/

/-- **The time of an accepted flag clock is at most logarithmic in its distances**: if the inverse
correlation length is positive and all distances are at most `L`, then
`S ≤ C ln (B (1 + L))` with `C = flagClockTimeConst d` and `B = subcriticalScale d p`. -/
theorem Accepts.time_le (h : c.Accepts p) (hl : 0 < invCorrLength d p) {L : ℝ}
    (hL : c.Bounded p L) :
    c.time p ≤ flagClockTimeConst d * Real.log (subcriticalScale d p * (1 + L)) := by
  have hL0 : 0 ≤ L := (logDist_nonneg p _ _).trans (hL.arm_le ⊤ 1)
  set M : ℝ := 2 * correctionExponent d * Real.log (subcriticalScale d p * (1 + L)) with hM
  have hM1 : 1 ≤ M := by
    have h1 : (2 : ℝ) ≤ subcriticalScale d p * (1 + L) :=
      (two_le_subcriticalScale d p).trans
        (le_mul_of_one_le_right (subcriticalScale_pos d p).le (by linarith))
    have h2 : 1 / 2 ≤ Real.log (subcriticalScale d p * (1 + L)) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log two_pos h1]
    have h3 : (1 : ℝ) ≤ correctionExponent d := by
      rw [correctionExponent_def]
      exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos (NeZero.pos d) 3)
    calc (1 : ℝ) = 2 * 1 * (1 / 2) := by norm_num
      _ ≤ M := by
          rw [hM]
          gcongr
  let v := siteVec (d := d)
  have key : ∀ x y, logDist p x y ≤ L → |logDist p x y - decayNorm p (v y - v x)| ≤ M :=
    fun x y hxy => by
      have h₁ : decayNorm p (v y - v x) = decayRate p (y - x) := by
        rw [show v y - v x = v (y - x) from (siteVec_sub y x).symm]
        exact decayNorm_intCast p _
      rw [h₁, abs_of_nonneg (sub_nonneg.2 (decayRate_sub_le_logDist p x y))]
      let B := subcriticalScale d p
      have hB : 1 ≤ B := one_le_two.trans (two_le_subcriticalScale d p)
      have hB0 : 0 < B := zero_lt_one.trans_le hB
      have hD : (supNorm (y - x) : ℝ) ≤ B * L :=
        (supNorm_sub_le_mul_logDist x y hl).trans (mul_le_mul_of_nonneg_left hxy
          (subcriticalScale_pos d p).le)
      have hstep : B * (1 + supNorm (y - x)) ≤ (B * (1 + L)) ^ 2 := by
        rw [sq]
        exact mul_le_mul (le_mul_of_one_le_right hB0.le (le_add_of_nonneg_right hL0))
          (by rw [mul_add, mul_one]; exact add_le_add hB hD) (by positivity) (by positivity)
      rw [logDist_eq_zero_sub]
      refine (neg_log_twoPoint_sub_decayRate_le hl (y - x)).trans ?_
      calc _ ≤ correctionExponent d * Real.log ((B * (1 + L)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hstep) (Nat.cast_nonneg _)
        _ = M := by rw [hM, Real.log_pow]; push_cast; dsimp only [B]; ring
  have key' : ∀ x y, logDist p x y ≤ L → |logDist p x y - decayNorm p (v x - v y)| ≤ M :=
    fun x y hxy => by
      rw [logDist_comm] at hxy ⊢
      exact key y x hxy
  have hS := flag_defect_le (Module.finrank_fin_fun ℝ)
    { center := v c.center
      arm := fun i σ => v (c.arm i σ)
      radius := fun i σ => logDist p c.center (c.arm i σ)
      oppDist := fun i => logDist p (c.arm i 1) (c.arm i (-1))
      crossDist := fun i j σ τ => logDist p (c.arm i σ) (c.arm j τ)
      abs_radius_sub_le := fun i σ => key _ _ (hL.arm_le i σ)
      abs_oppDist_sub_le := fun i => key' _ _ (hL.opp_le i)
      abs_crossDist_sub_le := fun i j hij σ τ => key' _ _ (hL.cross_le i j hij σ τ)
      half_le_radius := fun i σ => (h.half_unit_lt i σ).le
      defect_le := fun i => (h.defect_lt i).le
      crossDist_le := fun i j hij σ τ => by
        linarith [(abs_lt.1 (h.abs_logDist_cross_sub_lt i j hij σ τ)).2]
      : ApproxFlag d (decayNorm p) M }
  calc c.time p ≤ 3 ^ (d - 1) * (flagDefectConst d * M) := by
        rw [time_def, defect_def]
        gcongr
    _ = _ := by
        rw [hM, flagClockTimeConst_def]
        push_cast
        ring

end Defs

/-! ### The witnesses -/

/-- The length `⌊h ^ (1 / 3 ^ i)⌋` of the arms of the pair `i` at the scale `h`. -/
noncomputable def armLen (h i : ℕ) : ℕ := ⌊(h : ℝ) ^ ((3 : ℝ) ^ i)⁻¹⌋₊

/-- The flag clock at the scale `h`, with the center `0` and the arms
`X_i^± = ± ⌊h ^ (1 / 3 ^ i)⌋ eᵢ`. -/
noncomputable def ofScale (d h : ℕ) : FlagClock d where
  center := 0
  arm i σ := (σ : ℤ) • armLen h i • step i

/-- Unfolding of `FlagClock.armLen`. -/
theorem armLen_def (h i : ℕ) : armLen h i = ⌊(h : ℝ) ^ ((3 : ℝ) ^ i)⁻¹⌋₊ :=
  rfl

/-- The center of `FlagClock.ofScale`. -/
@[simp]
theorem ofScale_center (d h : ℕ) : (ofScale d h).center = 0 :=
  rfl

/-- The arms of `FlagClock.ofScale`. -/
theorem ofScale_arm (h : ℕ) (i : Fin d) (σ : ℤˣ) :
    (ofScale d h).arm i σ = (σ : ℤ) • armLen h i • step i :=
  rfl

/-! ### The lengths of the arms -/

/-- The arms at the scale `h` have length at most `h`. -/
theorem armLen_le (h i : ℕ) : armLen h i ≤ h := by
  refine Nat.floor_le_of_le ?_
  rcases h.eq_zero_or_pos with rfl | hh
  · rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
  · calc (h : ℝ) ^ ((3 : ℝ) ^ i)⁻¹ ≤ (h : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hh)
            (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      _ = h := Real.rpow_one _

private theorem tendsto_rpow_inv_three_pow (i : ℕ) :
    Tendsto (fun h : ℕ => (h : ℝ) ^ ((3 : ℝ) ^ i)⁻¹) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

/-- The length of the arms of the pair `i` is asymptotically equal to `h ^ (1 / 3 ^ i)`. -/
theorem isEquivalent_armLen (i : ℕ) :
    (fun h => (armLen h i : ℝ)) ~[atTop] fun h : ℕ => (h : ℝ) ^ ((3 : ℝ) ^ i)⁻¹ :=
  isEquivalent_nat_floor.comp_tendsto (tendsto_rpow_inv_three_pow i)

/-- The length of the arms tends to infinity with the scale. -/
theorem tendsto_armLen (i : ℕ) : Tendsto (fun h => armLen h i) atTop atTop :=
  (tendsto_nat_floor_atTop (α := ℝ)).comp (tendsto_rpow_inv_three_pow i)

/-- The logarithm of the length of the arms of the pair `i` is `ln h / 3 ^ i + o(1)`. -/
theorem tendsto_log_armLen_sub (i : ℕ) :
    Tendsto (fun h : ℕ => Real.log (armLen h i) - ((3 : ℝ) ^ i)⁻¹ * Real.log h) atTop (𝓝 0) := by
  have h1 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_rpow_inv_three_pow i)
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_armLen i).eventually_gt_atTop 0] with h hh hn
  have hh' : (0 : ℝ) < h := Nat.cast_pos.2 hh
  rw [← Real.log_rpow hh', ← Real.log_div (Nat.cast_ne_zero.2 hn.ne') (by positivity)]
  rfl

/-- The square of the length of a later arm is negligible in comparison with the length of an
earlier one. -/
theorem isLittleO_armLen_sq {i j : ℕ} (hij : i < j) :
    (fun h => (armLen h j : ℝ) ^ 2) =o[atTop] fun h => (armLen h i : ℝ) := by
  have hexp : ((3 : ℝ) ^ j)⁻¹ * 2 < ((3 : ℝ) ^ i)⁻¹ := by
    have h1 : (3 : ℝ) ^ (i + 1) ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hij
    rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith [pow_succ (3 : ℝ) i, pow_pos (three_pos (α := ℝ)) i]
  have hpow : (fun h : ℕ => ((h : ℝ) ^ ((3 : ℝ) ^ j)⁻¹) ^ 2) =o[atTop]
      fun h : ℕ => (h : ℝ) ^ ((3 : ℝ) ^ i)⁻¹ := by
    refine (isLittleO_iff_tendsto' ?_).2 (((tendsto_rpow_neg_atTop (sub_pos.2 hexp)).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
    all_goals filter_upwards [eventually_gt_atTop 0] with h hh
    · exact fun h0 => absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hh) _).ne'
    · rw [Function.comp_apply, neg_sub, Real.rpow_sub (Nat.cast_pos.2 hh),
        Real.rpow_mul (Nat.cast_nonneg h), Real.rpow_two]
  exact (((isEquivalent_armLen j).pow 2).isBigO.trans_isLittleO hpow).trans_isBigO
    (isEquivalent_armLen i).isBigO_symm

/-- The logarithm of the scale is negligible in comparison with the length of every arm. -/
theorem isLittleO_log_armLen (i : ℕ) :
    (fun h : ℕ => Real.log h) =o[atTop] fun h => (armLen h i : ℝ) :=
  ((isLittleO_log_rpow_atTop (by positivity)).comp_tendsto
    tendsto_natCast_atTop_atTop).trans_isBigO (isEquivalent_armLen i).isBigO_symm

/-! ### The distances -/

section Distances

variable (p : unitInterval) (h : ℕ)

/-- The distances from the center to the arms at the scale `h`. -/
theorem logDist_center_arm_ofScale (i : Fin d) (σ : ℤˣ) :
    logDist p (ofScale d h).center ((ofScale d h).arm i σ) =
      logDist p 0 (armLen h i • step i) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [ofScale_center, ofScale_arm, Units.val_one, one_smul]
  · simp only [ofScale_center, ofScale_arm, Units.val_neg, Units.val_one, neg_one_smul,
      logDist_def, twoPoint_zero_neg]

/-- The distances of opposite arms at the scale `h`. -/
theorem logDist_arm_neg_ofScale (i : Fin d) :
    logDist p ((ofScale d h).arm i 1) ((ofScale d h).arm i (-1)) =
      logDist p 0 ((2 * armLen h i) • step i) := by
  have hd : ((-1 : ℤˣ) : ℤ) • armLen h i • step i -
      ((1 : ℤˣ) : ℤ) • armLen h i • step i = -((2 * armLen h i) • step i) := by
    simp only [Units.val_one, Units.val_neg, one_smul, neg_one_smul, two_mul, add_nsmul]
    abel
  rw [logDist_eq_zero_sub p ((ofScale d h).arm i 1), ofScale_arm, ofScale_arm, hd]
  simp only [logDist_def, twoPoint_zero_neg]

/-- The distances between arms of different pairs at the scale `h`. -/
theorem logDist_arm_arm_ofScale {i j : Fin d} (hij : i ≠ j) (σ τ : ℤˣ) :
    logDist p ((ofScale d h).arm i σ) ((ofScale d h).arm j τ) =
      logDist p 0 (armLen h i • step i + armLen h j • step j) := by
  have hz : ∀ x : Site d, logDist p 0 |x| = logDist p 0 x := fun x => by
    rw [logDist_def, logDist_def, twoPoint_zero_abs]
  have habs : |(ofScale d h).arm j τ - (ofScale d h).arm i σ| =
      armLen h i • step i + armLen h j • step j := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or τ with rfl | rfl <;> funext k <;>
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [ofScale_arm, step_apply, hki, hkj, hij, hij.symm, Pi.abs_apply, abs_neg]
  rw [logDist_eq_zero_sub p ((ofScale d h).arm i σ), ← habs, hz]

/-- The distances from the center to the arms are at least linear in the length of the arms. -/
theorem invCorrLength_mul_armLen_le (i : Fin d) (σ : ℤˣ) :
    invCorrLength d p * armLen h i ≤
      logDist p (ofScale d h).center ((ofScale d h).arm i σ) := by
  rw [logDist_center_arm_ofScale]
  have h1 := invCorrLength_mul_supNorm_le p (armLen h i • step i)
  rw [supNorm_nsmul_step] at h1
  have h2 := decayRate_sub_le_logDist p 0 (armLen h i • step i)
  rw [sub_zero] at h2
  exact h1.trans h2

variable {p}

/-- The distances from the center to the arms are at most linear in the length of the arms. -/
theorem logDist_center_arm_ofScale_le (hp : 0 < p) (i : Fin d) (σ : ℤˣ) :
    logDist p (ofScale d h).center ((ofScale d h).arm i σ) ≤
      d * subcriticalScale d p * armLen h i := by
  rw [logDist_center_arm_ofScale]
  have h1 := logDist_le_mul_supNorm (x := 0) (y := armLen h i • step i) hp
  rw [sub_zero, supNorm_nsmul_step] at h1
  exact h1

/-- All distances of the clock at the scale `h` are at most `2 d B h`. -/
theorem bounded_ofScale (hp : 0 < p) : (ofScale d h).Bounded p (2 * d * subcriticalScale d p * h) :=
  .of_arm_le fun i σ => by
    have hB := subcriticalScale_pos d p
    calc _ ≤ d * subcriticalScale d p * armLen h i := logDist_center_arm_ofScale_le h hp i σ
      _ ≤ d * subcriticalScale d p * h := by
          gcongr
          exact armLen_le h i
      _ = 2 * d * subcriticalScale d p * h / 2 := by ring

end Distances

/-! ### The limits of the tests -/

variable {p : unitInterval}

/-- The defects of the clock at the scale `h` are `(d - 1) / 2` times the logarithm of the length of
the arms, up to a constant and `o(1)`. The constant is the same for all pairs. -/
theorem exists_tendsto_defect_sub_ofScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ C : ℝ, ∀ i : Fin d, Tendsto (fun h => (ofScale d h).defect p i -
      ((d : ℝ) - 1) / 2 * Real.log (armLen h i)) atTop (𝓝 C) := by
  obtain ⟨c, hc⟩ := exists_tendsto_neg_log_twoPoint_sub hd hp hpc
  refine ⟨2 * c - c - ((d : ℝ) - 1) / 2 * Real.log 2, fun i => ?_⟩
  have hn := tendsto_armLen i
  have h1 := hc i _ (fun _ => 0) hn (fun _ => rfl) (by simp)
  have h2 := hc i _ (fun _ => 0) (hn.const_mul_atTop' two_pos) (fun _ => rfl) (by simp)
  refine (((h1.const_mul 2).sub h2).sub_const _).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with h hh
  rw [defect_def, logDist_center_arm_ofScale, logDist_center_arm_ofScale, logDist_arm_neg_ofScale,
    logDist_def, logDist_def, add_zero, add_zero, Nat.cast_mul, Nat.cast_two,
    Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hh.ne')]
  ring

/-- The differences in the tests for the distances between different pairs tend to `0`. -/
theorem tendsto_logDist_cross_sub_ofScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    {i j : Fin d} (hij : i < j) (σ τ : ℤˣ) :
    Tendsto (fun h => logDist p ((ofScale d h).arm i σ) ((ofScale d h).arm j τ) -
      logDist p (ofScale d h).center ((ofScale d h).arm i σ)) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := exists_tendsto_neg_log_twoPoint_sub hd hp hpc
  have hsum : ∀ h, ∑ k, ((armLen h j • step j : Site d) k : ℝ) ^ 2 = (armLen h j : ℝ) ^ 2 :=
    fun h => by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [step_apply, hk]) (by simp)]
      simp
  have h1 := hc i _ (fun h => armLen h j • step j) (tendsto_armLen i)
    (fun h => by simp [step_apply, hij.ne])
    (by simpa only [hsum] using (isLittleO_armLen_sq hij).tendsto_div_nhds_zero)
  have h2 := hc i _ (fun _ => 0) (tendsto_armLen i) (fun _ => rfl) (by simp)
  have h3 := h1.sub h2
  rw [sub_self] at h3
  refine h3.congr fun h => ?_
  rw [logDist_arm_arm_ofScale p h hij.ne, logDist_center_arm_ofScale, logDist_def, logDist_def,
    add_zero]
  ring

/-- The defects of the clock at the scale `h` are negligible in comparison with the length of every
arm. -/
theorem isLittleO_defect_ofScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) (j : ℕ) :
    (fun h => (ofScale d h).defect p i) =o[atTop] fun h => (armLen h j : ℝ) := by
  obtain ⟨C, hC⟩ := exists_tendsto_defect_sub_ofScale hd hp hpc
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun h => (armLen h j : ℝ) :=
    (isLittleO_one_left_iff ℝ).2 (tendsto_norm_atTop_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_armLen j)))
  have h2 : (fun h => Real.log (armLen h i)) =O[atTop] fun h : ℕ => Real.log h := by
    refine .of_bound' ?_
    filter_upwards [(tendsto_armLen i).eventually_ge_atTop 1] with h hh
    have h3 : (1 : ℝ) ≤ armLen h i := Nat.one_le_cast.2 hh
    have h4 : (armLen h i : ℝ) ≤ h := Nat.cast_le.2 (armLen_le h i)
    rw [Real.norm_of_nonneg (Real.log_nonneg h3),
      Real.norm_of_nonneg (Real.log_nonneg (h3.trans h4))]
    exact Real.log_le_log (by linarith) h4
  refine ((((hC i).isBigO_one ℝ).trans_isLittleO h1).add
    ((h2.trans_isLittleO (isLittleO_log_armLen j)).const_mul_left (((d : ℝ) - 1) / 2))).congr_left
    fun h => sub_add_cancel _ _

variable [NeZero d]

/-- The unit of the clock at the scale `h` tends to infinity with `h`. -/
theorem tendsto_unit_ofScale (hl : 0 < invCorrLength d p) :
    Tendsto (fun h => (ofScale d h).unit p) atTop atTop :=
  tendsto_atTop_mono (fun h => invCorrLength_mul_armLen_le p h ⊤ 1)
    ((tendsto_natCast_atTop_atTop.comp (tendsto_armLen _)).const_mul_atTop hl)

/-- For large `h` no arm of the clock at the scale `h` is closer to the center than the unit. -/
theorem eventually_unit_le_ofScale (hp : 0 < p) (hl : 0 < invCorrLength d p) (i : Fin d)
    (σ : ℤˣ) : ∀ᶠ h in atTop, (ofScale d h).unit p ≤
      logDist p (ofScale d h).center ((ofScale d h).arm i σ) := by
  rcases (le_top : i ≤ ⊤).lt_or_eq with hi | rfl
  · have hK : 0 < d * subcriticalScale d p :=
      mul_pos (Nat.cast_pos.2 (NeZero.pos d)) (subcriticalScale_pos d p)
    filter_upwards [(isLittleO_armLen_sq hi).bound (div_pos hl hK)] with h hh
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_natCast, div_mul_eq_mul_div,
      le_div_iff₀' hK] at hh
    calc (ofScale d h).unit p ≤ d * subcriticalScale d p * armLen h (⊤ : Fin d) :=
          logDist_center_arm_ofScale_le h hp ⊤ 1
      _ ≤ d * subcriticalScale d p * (armLen h (⊤ : Fin d) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_self_pow two_ne_zero _) hK.le
      _ ≤ invCorrLength d p * armLen h i := hh
      _ ≤ _ := invCorrLength_mul_armLen_le p h i σ
  · exact .of_forall fun h => by
      rw [unit_def, logDist_center_arm_ofScale, logDist_center_arm_ofScale]

/-- The margins of the tests for the distances from the center tend to infinity. -/
theorem tendsto_logDist_sub_half_unit_ofScale (hp : 0 < p) (hl : 0 < invCorrLength d p)
    (i : Fin d) (σ : ℤˣ) :
    Tendsto (fun h => logDist p (ofScale d h).center ((ofScale d h).arm i σ) -
      (ofScale d h).unit p / 2) atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_unit_le_ofScale hp hl i σ).mono fun h hh => by linarith)
    ((tendsto_unit_ofScale hl).atTop_div_const two_pos)

/-- The margins of the tests for the defects tend to infinity. -/
theorem tendsto_mul_unit_sub_defect_ofScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (i : Fin d) :
    Tendsto (fun h => flagEta d * (ofScale d h).unit p - (ofScale d h).defect p i)
      atTop atTop := by
  have hη : (0 : ℝ) < flagEta d := Rat.cast_pos.2 (flagEta_pos d)
  have hl := invCorrLength_pos (by omega) hp hpc
  have hK : 0 < flagEta d * invCorrLength d p / 2 := by positivity
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop.comp (tendsto_armLen (⊤ : Fin d))).const_mul_atTop hK)
  filter_upwards [(isLittleO_defect_ofScale hd hp hpc i (⊤ : Fin d)).bound hK] with h hh
  rw [Real.norm_of_nonneg (defect_nonneg p _ i), Real.norm_natCast] at hh
  have h1 := mul_le_mul_of_nonneg_left (invCorrLength_mul_armLen_le p h (⊤ : Fin d) 1) hη.le
  rw [Function.comp_apply, unit_def]
  linarith

/-- The time of the clock at the scale `h` is `(d - 1) / 2 ln h`, up to a constant and `o(1)`. -/
theorem exists_tendsto_time_sub_ofScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ C : ℝ, Tendsto (fun h : ℕ => (ofScale d h).time p - ((d : ℝ) - 1) / 2 * Real.log h)
      atTop (𝓝 C) := by
  obtain ⟨C, hC⟩ := exists_tendsto_defect_sub_ofScale hd hp hpc
  refine ⟨3 ^ (d - 1) * (C + ((d : ℝ) - 1) / 2 * 0),
    (((hC ⊤).add ((tendsto_log_armLen_sub (⊤ : Fin d)).const_mul _)).const_mul _).congr fun h => ?_⟩
  rw [time_def, Fin.val_top]
  field_simp
  ring

/-- The clock at the scale `h` is accepted for all large `h`. -/
theorem eventually_accepts_ofScale (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∀ᶠ h in atTop, (ofScale d h).Accepts p := by
  have hl := invCorrLength_pos (by omega) hp hpc
  have h1 := eventually_all.2 fun i => eventually_all.2 fun σ =>
    (tendsto_logDist_sub_half_unit_ofScale hp hl i σ).eventually_gt_atTop 0
  have h2 := eventually_all.2 fun i =>
    (tendsto_mul_unit_sub_defect_ofScale hd hp hpc i).eventually_gt_atTop 0
  have h3 : ∀ᶠ h in atTop, ∀ i j : Fin d, i < j → ∀ σ τ,
      |logDist p ((ofScale d h).arm i σ) ((ofScale d h).arm j τ) -
        logDist p (ofScale d h).center ((ofScale d h).arm i σ)| < 1 := by
    simp only [eventually_all]
    intro i j hij σ τ
    have h := (tendsto_logDist_cross_sub_ofScale hd hp hpc hij σ τ).abs
    rw [abs_zero] at h
    exact h.eventually_lt_const one_pos
  filter_upwards [h1, h2, h3] with h h1 h2 h3
  exact ⟨fun i σ => sub_pos.1 (h1 i σ), fun i => sub_pos.1 (h2 i), h3⟩

/-- **The witnesses for the flag clock.** Let `d ≥ 2` and `0 < p < p_c(ℤ^d)`. For all large `h` the
clock with the center `0` and the arms `± ⌊h ^ (1 / 3 ^ i)⌋ eᵢ` is accepted. Its distances are at
most `2 d B h`, `B = subcriticalScale d p`, and its time is `(d - 1) / 2 ln h + C + o(1)`. -/
theorem ofScale_asymptotics (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    (∀ᶠ h in atTop, (ofScale d h).Accepts p) ∧
      (∀ h : ℕ, (ofScale d h).Bounded p (2 * d * subcriticalScale d p * h)) ∧
      ∃ C : ℝ, Tendsto (fun h : ℕ => (ofScale d h).time p - ((d : ℝ) - 1) / 2 * Real.log h)
        atTop (𝓝 C) :=
  ⟨eventually_accepts_ofScale hd hp hpc, fun h => bounded_ofScale h hp,
    exists_tendsto_time_sub_ofScale hd hp hpc⟩

end FlagClock

end Percolation.Lattice
