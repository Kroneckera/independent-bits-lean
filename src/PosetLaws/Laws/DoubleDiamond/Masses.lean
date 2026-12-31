/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.DoubleDiamondLaw

/-!
# Masses and covariances on the double diamond

For a mass vector `ν` on the double diamond the *lower mass* is the mass of the bottom and of the
two lower points, the *upper mass* that of the two upper points and of the top, and the *lower* and
*upper covariance* are those of the two up-sets above the lower points and above the upper points.
The opposite-band inequality (`Laws/DoubleDiamond/Strict`) says that `slack ν`, the difference

`upperMass ν * lowerCov ν + lowerMass ν * upperCov ν - ν bot * ν top`,

is nonnegative for every limit of laws of increasing maps of independent bits.

The *band* `i` consists of the points `lower i` and `upper i`. The mass of the bottom and of
`lower i` is its *lower end*, the mass of `upper i` and of the top its *upper end*. This file proves
the polynomial identities between these numbers for vectors of total mass `1`. In particular the
slack is visibly nonnegative if one covariance exceeds the other by at least the mass of a point
(`slack_eq_of_lower`, `slack_eq_of_upper`).

See `GUIDE.md` §4.7.
-/

@[expose] public section

namespace PosetLaws.DoubleDiamond

open Finset PosetLaws.Laws

variable {ν : DoubleDiamond → ℝ}

/-! ### Definitions -/

/-- The mass of the bottom and of the two lower points. -/
noncomputable def lowerMass (ν : DoubleDiamond → ℝ) : ℝ := ν .bot + ∑ i, ν (.lower i)

/-- The mass of the two upper points and of the top. -/
noncomputable def upperMass (ν : DoubleDiamond → ℝ) : ℝ := ∑ i, ν (.upper i) + ν .top

/-- The covariance of the two up-sets above the lower points. -/
noncomputable def lowerCov (ν : DoubleDiamond → ℝ) : ℝ :=
  setCov ν (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·))

/-- The covariance of the two up-sets above the upper points. -/
noncomputable def upperCov (ν : DoubleDiamond → ℝ) : ℝ :=
  setCov ν (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·))

/-- The right side of the opposite-band inequality minus the left side. -/
noncomputable def slack (ν : DoubleDiamond → ℝ) : ℝ :=
  upperMass ν * lowerCov ν + lowerMass ν * upperCov ν - ν .bot * ν .top

/-- The lower end of the band `i`: the mass of the bottom and of `lower i`. -/
noncomputable def lowerEnd (ν : DoubleDiamond → ℝ) (i : Bool) : ℝ := ν .bot + ν (.lower i)

/-- The upper end of the band `i`: the mass of `upper i` and of the top. -/
noncomputable def upperEnd (ν : DoubleDiamond → ℝ) (i : Bool) : ℝ := ν (.upper i) + ν .top

/-- The mass of the band `i`, which consists of `lower i` and `upper i`. -/
noncomputable def bandMass (ν : DoubleDiamond → ℝ) (i : Bool) : ℝ := ν (.lower i) + ν (.upper i)

/-- The mass of `lower i`, corrected by the difference of the two covariances. -/
noncomputable def tiltedMass (ν : DoubleDiamond → ℝ) (i : Bool) : ℝ :=
  ν (.lower i) + lowerCov ν - upperCov ν

/-- The two covariances, weighted by the upper and the lower end of the band `i`. -/
noncomputable def bandCov (ν : DoubleDiamond → ℝ) (i : Bool) : ℝ :=
  upperEnd ν i * lowerCov ν + lowerEnd ν i * upperCov ν

/-! ### Continuity -/

/-- The lower covariance is continuous in the masses. -/
@[fun_prop]
theorem continuous_lowerCov : Continuous lowerCov := continuous_setCov _ _

/-- The upper covariance is continuous in the masses. -/
@[fun_prop]
theorem continuous_upperCov : Continuous upperCov := continuous_setCov _ _

/-- The slack is continuous in the masses. -/
@[fun_prop]
theorem continuous_slack : Continuous slack := by
  unfold slack lowerMass upperMass
  fun_prop

/-- The lower end of a band is continuous in the masses. -/
@[fun_prop]
theorem continuous_lowerEnd (i : Bool) : Continuous (lowerEnd · i) := by
  unfold lowerEnd
  fun_prop

/-- The upper end of a band is continuous in the masses. -/
@[fun_prop]
theorem continuous_upperEnd (i : Bool) : Continuous (upperEnd · i) := by
  unfold upperEnd
  fun_prop

/-- The mass of a band is continuous in the masses. -/
@[fun_prop]
theorem continuous_bandMass (i : Bool) : Continuous (bandMass · i) := by
  unfold bandMass
  fun_prop

/-- The corrected mass of `lower i` is continuous in the masses. -/
@[fun_prop]
theorem continuous_tiltedMass (i : Bool) : Continuous (tiltedMass · i) := by
  unfold tiltedMass
  fun_prop

/-- The weighted sum of the covariances is continuous in the masses. -/
@[fun_prop]
theorem continuous_bandCov (i : Bool) : Continuous (bandCov · i) := by
  unfold bandCov
  fun_prop

/-! ### Identities for vectors of total mass one -/

/-- A sum over the two sides, with any side `i` first. -/
private theorem sum_bool_eq (g : Bool → ℝ) (i : Bool) : ∑ j, g j = g i + g (!i) := by
  cases i <;> simp [add_comm]

/-- The total mass, with any side `i` first. -/
theorem sum_masses (h1 : ∑ v, ν v = 1) (i : Bool) :
    ν .bot + (ν (.lower i) + ν (.lower !i)) + (ν (.upper i) + ν (.upper !i)) + ν .top = 1 := by
  rw [sum_univ] at h1
  cases i <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- The lower covariance of a vector of total mass `1`. -/
theorem lowerCov_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    lowerCov ν = ν .bot * (ν (.upper i) + ν (.upper !i) + ν .top) -
      ν (.lower i) * ν (.lower !i) := by
  have h := sum_masses h1 i
  rw [lowerCov, setCov_lower]
  cases i <;> simp only [Bool.not_false, Bool.not_true] at h ⊢ <;>
    linear_combination -(ν (.upper false) + ν (.upper true) + ν .top) * h

/-- The upper covariance of a vector of total mass `1`. -/
theorem upperCov_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    upperCov ν = ν .top * (ν .bot + ν (.lower i) + ν (.lower !i)) -
      ν (.upper i) * ν (.upper !i) := by
  have h := sum_masses h1 i
  rw [upperCov, setCov_upper]
  cases i <;> simp only [Bool.not_false, Bool.not_true] at h ⊢ <;> linear_combination -ν .top * h

/-- What the ends of the band `i` leave of the total mass is the mass of the other band. -/
theorem one_sub_lowerEnd_sub_upperEnd (h1 : ∑ v, ν v = 1) (i : Bool) :
    1 - lowerEnd ν i - upperEnd ν i = bandMass ν (!i) := by
  unfold lowerEnd upperEnd bandMass
  linear_combination -sum_masses h1 i

/-- The slack, with the difference of the covariances. -/
theorem slack_eq (h1 : ∑ v, ν v = 1) :
    slack ν = lowerCov ν + lowerMass ν * (upperCov ν - lowerCov ν) - ν .bot * ν .top := by
  have h := sum_masses h1 false
  rw [slack, upperMass, lowerMass, sum_bool_eq _ false, sum_bool_eq _ false]
  linear_combination lowerCov ν * h

/-- The slack is a sum of nonnegative terms if the upper covariance exceeds the lower one by at
least the mass of `lower i`. -/
theorem slack_eq_of_lower (h1 : ∑ v, ν v = 1) (i : Bool) :
    slack ν = ν .bot * (ν (.upper i) + ν (.upper !i)) +
      lowerEnd ν i * (upperCov ν - lowerCov ν) +
      ν (.lower !i) * (upperCov ν - lowerCov ν - ν (.lower i)) := by
  rw [slack_eq h1, lowerMass, sum_bool_eq _ i, lowerEnd]
  linear_combination lowerCov_eq h1 i

/-- The slack is a sum of nonnegative terms if the lower covariance exceeds the upper one by at
least the mass of `upper i`. -/
theorem slack_eq_of_upper (h1 : ∑ v, ν v = 1) (i : Bool) :
    slack ν = ν .top * (ν (.lower i) + ν (.lower !i)) +
      upperEnd ν i * (lowerCov ν - upperCov ν) +
      ν (.upper !i) * (lowerCov ν - upperCov ν - ν (.upper i)) := by
  rw [slack_eq h1, lowerMass, sum_bool_eq _ i, upperEnd]
  linear_combination upperCov_eq h1 i - (lowerCov ν - upperCov ν) * sum_masses h1 i

/-- The corrected mass of the lower point of the band `!i`, by the data of the band `i`. -/
theorem tiltedMass_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    tiltedMass ν (!i) = bandMass ν (!i) * (lowerEnd ν (!i) + ν (.upper i)) +
      upperEnd ν i * ν .bot - lowerEnd ν i * ν .top := by
  unfold tiltedMass bandMass lowerEnd upperEnd
  linear_combination lowerCov_eq h1 i - upperCov_eq h1 i - ν (.lower !i) * sum_masses h1 i

/-- The position of the corrected mass relative to the lower end of the band. -/
theorem tiltedMass_sub_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    tiltedMass ν i - lowerEnd ν i * bandMass ν i =
      lowerEnd ν i * upperEnd ν (!i) - upperCov ν := by
  unfold tiltedMass bandMass lowerEnd upperEnd
  linear_combination lowerCov_eq h1 i - ν (.lower i) * sum_masses h1 i

/-- The position of the corrected mass relative to the upper end of the band. -/
theorem sub_tiltedMass_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    (1 - upperEnd ν i) * bandMass ν i - tiltedMass ν i =
      upperEnd ν i * lowerEnd ν (!i) - lowerCov ν := by
  unfold tiltedMass bandMass lowerEnd upperEnd
  linear_combination upperCov_eq h1 i - ν (.upper i) * sum_masses h1 i

/-- The weighted sum of the covariances, by the two prices of the band `i`. -/
theorem bandCov_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    bandCov ν i = upperEnd ν i * (upperEnd ν i * ν .bot) +
      (1 - upperEnd ν i) * (lowerEnd ν i * ν .top) -
      upperEnd ν i * (1 - lowerEnd ν i - upperEnd ν i) * ν (.lower i) := by
  unfold bandCov lowerEnd upperEnd
  linear_combination (ν (.upper i) + ν .top) * lowerCov_eq h1 i +
    (ν .bot + ν (.lower i)) * upperCov_eq h1 i +
    (ν .bot * ν .top - ν (.lower i) * ν (.upper i)) * sum_masses h1 i

/-- The slack minus the squared difference of the covariances, by the two prices of the band `i` and
the line of the other band. -/
theorem slack_sub_sq_eq (h1 : ∑ v, ν v = 1) (i : Bool) :
    slack ν - (upperCov ν - lowerCov ν) ^ 2 =
      bandMass ν (!i) * ((1 - lowerEnd ν (!i)) * ν .bot -
        tiltedMass ν i * (lowerEnd ν (!i) + ν (.upper i))) +
      (bandMass ν i - tiltedMass ν i) * (upperEnd ν i * ν .bot) +
      tiltedMass ν i * (lowerEnd ν i * ν .top) := by
  have h2 := slack_eq_of_lower h1 i
  have h3 := tiltedMass_eq h1 i
  unfold tiltedMass bandMass lowerEnd upperEnd at *
  linear_combination h2 - (ν (.lower i) + lowerCov ν - upperCov ν + ν .bot) * h3 -
    ν .bot * ν (.upper i) * sum_masses h1 i

end PosetLaws.DoubleDiamond
