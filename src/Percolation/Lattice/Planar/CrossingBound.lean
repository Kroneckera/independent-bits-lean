/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Planar.Barrier
public import Percolation.Lattice.Planar.Dichotomy
public import Percolation.Lattice.Planar.Extension
public import Percolation.Lattice.Subcritical.CorrelationLength

/-!
# Crossings below the correlation length

Outline: `GUIDE.md` §12.15a.

Let `λ j ≤ 1` for the inverse correlation length `λ` of `ℤ²` at a bias `p > 0`. Then squares of side
`2 j` and rectangles `600 j × 2 j` are crossed with probabilities that are bounded from below by
explicit constants. If squares were hard to cross, then by duality long rectangles would be easy to
cross in the dual configuration, the annuli at the scale `j` would be hard to cross, and the
two-point function would decay by the factor `1 / 4` over the distance `j`, faster than `λ j ≤ 1`
allows. The rectangles follow by `Lattice.rectCrossProb_mul_pow_le`.

* `Lattice.planeStepEps`, `Lattice.planeSquareLower`, `Lattice.planeCrossConst`: the constants. They
  have many digits. They are irreducible, and `Lattice.planeStepEps_def` etc. give their values.
* `Lattice.planeSquareLower_le_rectCrossProb`, `Lattice.planeCrossConst_le_rectCrossProb`: the lower
  bounds for squares and for long rectangles.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {p : unitInterval} {j : ℕ}

/-- The bound `2 ^ (-201)` for the probability that a crossing cannot be extended. -/
@[irreducible, no_expose]
def planeStepEps : ℚ := (1 / 2) ^ 201

/-- Defining expression for `planeStepEps`, kept opaque to importing modules. -/
theorem planeStepEps_def : planeStepEps = (1 / 2) ^ 201 := by
  rw [planeStepEps]

/-- The lower bound for the crossing probability of squares below the correlation length. -/
@[irreducible, no_expose]
def planeSquareLower : ℚ := planeStepEps ^ 6 / 2

/-- Defining expression for `planeSquareLower`, kept opaque to importing modules. -/
theorem planeSquareLower_def : planeSquareLower = planeStepEps ^ 6 / 2 := by
  rw [planeSquareLower]

/-- The lower bound for the probability of an open crossing of a `600 j × 2 j` rectangle below the
correlation length. -/
@[irreducible, no_expose]
def planeCrossConst : ℚ := planeSquareLower * (planeSquareLower ^ 2 / 6) ^ 598

/-- Defining expression for `planeCrossConst`, kept opaque to importing modules. -/
theorem planeCrossConst_def :
    planeCrossConst =
      planeSquareLower * (planeSquareLower ^ 2 / 6) ^ 598 := by
  rw [planeCrossConst]

/-- The bound `planeStepEps` is positive. -/
theorem planeStepEps_pos : 0 < planeStepEps := by
  rw [planeStepEps_def]; positivity

/-- The bound `planeStepEps` is at most one. -/
theorem planeStepEps_le_one : planeStepEps ≤ 1 := by
  rw [planeStepEps_def]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The bound `planeSquareLower` is positive. -/
theorem planeSquareLower_pos : 0 < planeSquareLower := by
  rw [planeSquareLower_def]; have := planeStepEps_pos; positivity

/-- The bound `planeSquareLower` is at most `1 / 2`. -/
theorem planeSquareLower_le_half : planeSquareLower ≤ 1 / 2 := by
  have h6 : planeStepEps ^ 6 ≤ 1 := pow_le_one₀ planeStepEps_pos.le planeStepEps_le_one
  rw [planeSquareLower_def]
  linarith

/-- The bound `planeCrossConst` is positive. -/
theorem planeCrossConst_pos : 0 < planeCrossConst := by
  rw [planeCrossConst_def]; have := planeSquareLower_pos; positivity

/-- The bound `planeCrossConst` is at most `1 / 2`. -/
theorem planeCrossConst_le_half : planeCrossConst ≤ 1 / 2 := by
  have hs1 : planeSquareLower ≤ 1 := planeSquareLower_le_half.trans (by norm_num)
  have hs2 : planeSquareLower ^ 2 ≤ 1 := pow_le_one₀ planeSquareLower_pos.le hs1
  have hq1 : planeSquareLower ^ 2 / 6 ≤ 1 := by linarith
  have hq0 : 0 ≤ planeSquareLower ^ 2 / 6 := by positivity
  rw [planeCrossConst_def]
  calc planeSquareLower * (planeSquareLower ^ 2 / 6) ^ 598
      ≤ planeSquareLower * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) planeSquareLower_pos.le
    _ = planeSquareLower := mul_one _
    _ ≤ 1 / 2 := planeSquareLower_le_half

/-- An elementary bound `1 - s ^ 2 ≤ t` when `1 - t / 2 ≤ s ≤ 1`. -/
private theorem one_sub_sq_le_of_le {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : 1 - t / 2 ≤ s) : 1 - s ^ 2 ≤ t := by
  have ht : 0 ≤ t := by linarith
  calc 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    _ ≤ (t / 2) * (1 + s) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (t / 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = t := by ring

/-- If squares are hard to cross, long rectangles are easy to cross in the dual configuration. -/
theorem one_sub_le_rectCrossProb_symm {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (h : rectCrossProb p (2 * j) (2 * j) ≤ ε ^ 6 / 2) (m : ℕ) :
    1 - (m + 1) * ε ≤ rectCrossProb (unitInterval.symm p) ((2 + m) * j) (2 * j) := by
  have hdual := one_le_rectCrossProb_add_symm p (2 * j)
  have hfac := rectCrossProb_mul_pow_le (unitInterval.symm p) j m
  have hs0 : 0 ≤ rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) := rectCrossProb_nonneg _ _ _
  have hs1 : rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) ≤ 1 :=
    rectCrossProb_le_one _ _ _
  have hsq : 1 - ε ^ 6 / 2 ≤ rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) := by
    linarith
  have h1 := one_sub_sq_le_of_le hs0 hs1 hsq
  have hroot : (1 - rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ) ≤ ε := by
    calc (1 - rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)
        ≤ (ε ^ 6) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (sub_nonneg.2 (pow_le_one₀ hs0 hs1)) h1 (by norm_num)
      _ = ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε]; norm_num
  have he6 : ε ^ 6 ≤ ε := pow_le_of_le_one hε hε₁ (by norm_num)
  have he6' : 0 ≤ ε ^ 6 := by positivity
  have hge : 1 - ε ≤ rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) := by linarith
  have hf0 : 0 ≤ 1 - ε := by linarith
  have hf1 : 1 - ε ≤ 1 - (1 - rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) ^ 2)
      ^ (1 / 6 : ℝ) := by linarith
  have hpow : (1 - ε) ^ (m + 1) ≤ rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) *
      (1 - (1 - rectCrossProb (unitInterval.symm p) (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) ^ m := by
    calc (1 - ε) ^ (m + 1) = (1 - ε) * (1 - ε) ^ m := pow_succ' _ _
      _ ≤ _ := mul_le_mul hge (pow_le_pow_left₀ hf0 hf1 m) (pow_nonneg hf0 m) hs0
  have hbern : 1 - (m + 1) * ε ≤ (1 - ε) ^ (m + 1) := by
    have h' := one_add_mul_le_pow (a := -ε) (by linarith) (m + 1)
    rw [← sub_eq_add_neg] at h'
    push_cast at h'
    linarith
  linarith

/-- The numerical bound `24 * 2 ^ (-201) ≤ (1 / 16) ^ 49`. -/
private theorem twentyfour_mul_half_pow_le : 24 * (1 / 2 : ℝ) ^ 201 ≤ (1 / 16 : ℝ) ^ 49 := by
  have h16 : (1 / 16 : ℝ) ^ 49 = (1 / 2 : ℝ) ^ 196 := by
    rw [show (1 / 16 : ℝ) = (1 / 2) ^ 4 by norm_num, ← pow_mul]
  have h201 : (1 / 2 : ℝ) ^ 201 = (1 / 2) ^ 196 * (1 / 2) ^ 5 := pow_add _ 196 5
  have hpos : 0 ≤ (1 / 2 : ℝ) ^ 196 := by positivity
  rw [h16, h201, show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
  linarith

/-- The bound `planeStepEps` as a real number. -/
private theorem planeStepEps_real : (planeStepEps : ℝ) = (1 / 2 : ℝ) ^ 201 := by
  simp only [planeStepEps_def, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

/-- If squares of the side `2 j` are hard to cross, the annuli at the scale `j` are hard to
cross. -/
theorem measureReal_tileCross_le (hj : 1 ≤ j)
    (h : rectCrossProb p (2 * j) (2 * j) ≤ (planeSquareLower : ℝ)) (z : Site 2) :
    (law 2 p).real (tileCross j z) ≤ (1 / 16 : ℝ) ^ 49 := by
  have hsq : (planeSquareLower : ℝ) = (planeStepEps : ℝ) ^ 6 / 2 := by
    simp only [planeSquareLower_def, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  have hε : (0 : ℝ) ≤ planeStepEps := by exact_mod_cast planeStepEps_pos.le
  have hε₁ : (planeStepEps : ℝ) ≤ 1 := by exact_mod_cast planeStepEps_le_one
  have hb := one_sub_le_rectCrossProb_symm hε hε₁ (h.trans hsq.le) 5
  rw [show (2 + 5) * j = 7 * j by ring] at hb
  have hmono : rectCrossProb (unitInterval.symm p) (7 * j) (2 * j) ≤
      rectCrossProb (unitInterval.symm p) (6 * j + 1) (2 * j) :=
    rectCrossProb_le_rectCrossProb _ (by omega) le_rfl
  have hH := rectCrossProb_add_symm p (2 * j) (6 * j)
  have hkey : 24 * (planeStepEps : ℝ) ≤ (1 / 16 : ℝ) ^ 49 := by
    rw [planeStepEps_real]; exact twentyfour_mul_half_pow_le
  unfold tileCross
  refine (measureReal_annulusCross_le p _ _ _).trans ?_
  rw [show 3 * j - (j - 1) = 2 * j + 1 by omega, show 2 * (3 * j) = 6 * j by ring]
  push_cast at hb
  linarith

/-- **Squares below the correlation length** are crossed with a probability that is bounded from
below. -/
theorem planeSquareLower_le_rectCrossProb (hp : 0 < p) (hj : 1 ≤ j)
    (hlam : invCorrLength 2 p * j ≤ 1) :
    (planeSquareLower : ℝ) ≤ rectCrossProb p (2 * j) (2 * j) := by
  by_contra! hlt
  have hlog := neg_log_div_le_invCorrLength (d := 2) (by omega) hp (show 6 * j ≠ 0 by omega)
    (twoPoint_le_of_tileCross_le hj fun z => measureReal_tileCross_le hj hlt.le z)
  have hlog_simp : -Real.log ((1 / 4 : ℝ) ^ 6) / ((6 * j : ℕ) : ℝ) = Real.log 4 / j := by
    rw [Real.log_pow, one_div, Real.log_inv, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [hlog_simp] at hlog
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
    exact Real.exp_one_lt_three.trans (by norm_num)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : Real.log 4 ≤ invCorrLength 2 p * j := (div_le_iff₀ hj_pos).1 hlog
  linarith

/-- An elementary bound for the factor in the extension of crossings. -/
theorem sq_div_six_le {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    s ^ 2 / 6 ≤ 1 - (1 - s ^ 2) ^ (1 / 6 : ℝ) := by
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs hs₁
  have h1 : 0 ≤ 1 - s ^ 2 := by linarith
  have hrhs : 0 ≤ 1 - s ^ 2 / 6 := by linarith
  have hstep : (1 - s ^ 2) ^ (1 / 6 : ℝ) ≤ 1 - s ^ 2 / 6 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) hrhs ?_
    rw [← Real.rpow_natCast ((1 - s ^ 2) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul h1,
      show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hb := one_add_mul_le_pow (a := -(s ^ 2 / 6)) (by linarith) 6
    rw [← sub_eq_add_neg] at hb
    push_cast at hb
    linarith
  linarith

/-- **Long rectangles below the correlation length** are crossed with a probability that is bounded
from below. -/
theorem planeCrossConst_le_rectCrossProb (hp : 0 < p) (hj : 1 ≤ j)
    (hlam : invCorrLength 2 p * j ≤ 1) :
    (planeCrossConst : ℝ) ≤ rectCrossProb p (600 * j) (2 * j) := by
  have hsq := planeSquareLower_le_rectCrossProb hp hj hlam
  have hq0 : 0 ≤ (planeSquareLower : ℝ) := Rat.cast_nonneg.2 planeSquareLower_pos.le
  have hs0 : 0 ≤ rectCrossProb p (2 * j) (2 * j) := rectCrossProb_nonneg _ _ _
  have hs1 : rectCrossProb p (2 * j) (2 * j) ≤ 1 := rectCrossProb_le_one _ _ _
  have hfac : (planeSquareLower : ℝ) ^ 2 / 6 ≤
      1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ) := by
    have h2 := pow_le_pow_left₀ hq0 hsq 2
    have h3 := sq_div_six_le hs0 hs1
    linarith
  have hcast : (planeCrossConst : ℝ) =
      (planeSquareLower : ℝ) * ((planeSquareLower : ℝ) ^ 2 / 6) ^ 598 := by
    simp only [planeCrossConst_def, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
  have hm := rectCrossProb_mul_pow_le p j 598
  rw [show (2 + 598) * j = 600 * j by ring] at hm
  calc (planeCrossConst : ℝ)
      = (planeSquareLower : ℝ) * ((planeSquareLower : ℝ) ^ 2 / 6) ^ 598 := hcast
    _ ≤ rectCrossProb p (2 * j) (2 * j) *
        (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) ^ 598 :=
        mul_le_mul hsq (pow_le_pow_left₀ (by positivity) hfac 598) (by positivity) hs0
    _ ≤ rectCrossProb p (600 * j) (2 * j) := hm

end Percolation.Lattice
