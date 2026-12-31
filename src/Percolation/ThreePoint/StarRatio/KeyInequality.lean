/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The star ratio: the key inequality

Outline: `GUIDE.md` §7.5. Source: the proof that the star ratio of three terminals in bond
percolation is at most `3 / 2`, §6.

`StarRatio.ineq_ten` is the inequality (10) of the source, a statement on five positive numbers
`s, o, x_a, x_b, x_c` of sum `1` with `x_a ≥ x_b, x_c` and
`s ^ 2 (2 - o) = C (s + x_a) (s + x_b) (s + x_c)` for some `C > 9 / 4`. It says that a quadratic
polynomial has a negative discriminant, which `ThreePoint/StarRatio/Algebra` combines with the first
and second order conditions at an extremal point.

The variables of the proof are `x = (x_b + x_c) / 2`, `ε = (x_b - x_c) / 2`, `y = x_a`, `δ = s + y`,
and `r = x / δ`.
-/

@[expose] public section

namespace Percolation.StarRatio

/-- 6.1, first step: the quotients `s / (s + x ± ε)` increase in `s`; their values at
`s = δ - x - ε` have the denominators `δ` and `δ - 2 ε`. -/
private theorem sq_mul_le_of_add_le {s x ε δ : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hεx : ε < x)
    (hδ : s + x + ε ≤ δ) :
    s ^ 2 * (δ * (δ - 2 * ε)) ≤ (δ - x - ε) ^ 2 * ((s + x) ^ 2 - ε ^ 2) := by
  have hA : s * δ ≤ (δ - x - ε) * (s + x + ε) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + ε)
      (by linarith : (0 : ℝ) ≤ δ - s - x - ε)]
  have hB : s * (δ - 2 * ε) ≤ (δ - x - ε) * (s + x - ε) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - ε)
      (by linarith : (0 : ℝ) ≤ δ - s - x - ε)]
  calc s ^ 2 * (δ * (δ - 2 * ε)) = (s * δ) * (s * (δ - 2 * ε)) := by ring
    _ ≤ ((δ - x - ε) * (s + x + ε)) * ((δ - x - ε) * (s + x - ε)) :=
        mul_le_mul hA hB (mul_nonneg hs.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
    _ = (δ - x - ε) ^ 2 * ((s + x) ^ 2 - ε ^ 2) := by ring

/-- 6.1, second step: `(1 - r - η) ^ 2 ≤ (1 - r) ^ 2 (1 - 2 η)` for `η = ε / δ` and `r = x / δ`,
multiplied by `δ ^ 3`. -/
private theorem mul_sub_sq_le_sub_sq_mul {x ε δ : ℝ} (hε : 0 ≤ ε) (hεx : ε < x) (hδ : x + ε < δ) :
    δ * (δ - x - ε) ^ 2 ≤ (δ - x) ^ 2 * (δ - 2 * ε) := by
  have hx : 0 ≤ x := hε.trans hεx.le
  have key : δ * ε ≤ 2 * x * (δ - x) := by
    rcases le_total (2 * x) δ with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hεx.le (by linarith : (0 : ℝ) ≤ δ),
        mul_nonneg hx (by linarith : (0 : ℝ) ≤ δ - 2 * x)]
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith : ε ≤ δ - x)
        (by linarith : (0 : ℝ) ≤ δ),
        mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ δ - x)]
  have e : (δ - x) ^ 2 * (δ - 2 * ε) - δ * (δ - x - ε) ^ 2 =
      ε * (2 * x * (δ - x) - δ * ε) := by ring
  nlinarith [mul_nonneg hε (sub_nonneg.2 key)]

/-- 6.1: `9 δ < 4 (1 - r) ^ 2 (1 + δ + 2 x)`, multiplied by `δ ^ 2`. -/
private theorem nine_mul_pow_three_lt {s y x ε δ C : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hεx : ε < x)
    (hy : x + ε ≤ y) (hδ : δ = s + y) (hC : 9 / 4 < C)
    (h11 : s ^ 2 * (1 + δ + 2 * x) = C * δ * ((s + x) ^ 2 - ε ^ 2)) :
    9 * δ ^ 3 < 4 * (δ - x) ^ 2 * (1 + δ + 2 * x) := by
  have hx : 0 < x := hε.trans_lt hεx
  have hδ0 : 0 < δ := by rw [hδ]; linarith only [hs, hy, hx, hε]
  have hδ2 : 0 < δ - 2 * ε := by rw [hδ]; linarith only [hs, hy, hεx]
  have hQ : 0 < (s + x) ^ 2 - ε ^ 2 := by
    rw [show (s + x) ^ 2 - ε ^ 2 = (s + x - ε) * (s + x + ε) by ring]
    exact mul_pos (by linarith only [hs, hx, hεx]) (by linarith only [hs, hx, hε])
  have hq := sq_mul_le_of_add_le (δ := δ) hs hε hεx (by rw [hδ]; linarith only [hy])
  have he := mul_sub_sq_le_sub_sq_mul (δ := δ) hε hεx (by rw [hδ]; linarith only [hy, hs])
  have hA : 0 < δ ^ 2 * (δ - 2 * ε) * ((s + x) ^ 2 - ε ^ 2) :=
    mul_pos (mul_pos (pow_pos hδ0 2) hδ2) hQ
  have h1 : 9 / 4 * (δ ^ 2 * (δ - 2 * ε)) * ((s + x) ^ 2 - ε ^ 2) <
      (δ - x - ε) ^ 2 * (1 + δ + 2 * x) * ((s + x) ^ 2 - ε ^ 2) :=
    calc 9 / 4 * (δ ^ 2 * (δ - 2 * ε)) * ((s + x) ^ 2 - ε ^ 2)
        = 9 / 4 * (δ ^ 2 * (δ - 2 * ε) * ((s + x) ^ 2 - ε ^ 2)) := by ring
      _ < C * (δ ^ 2 * (δ - 2 * ε) * ((s + x) ^ 2 - ε ^ 2)) := mul_lt_mul_of_pos_right hC hA
      _ = s ^ 2 * (δ * (δ - 2 * ε)) * (1 + δ + 2 * x) := by
        linear_combination (-(δ * (δ - 2 * ε))) * h11
      _ ≤ (δ - x - ε) ^ 2 * ((s + x) ^ 2 - ε ^ 2) * (1 + δ + 2 * x) :=
        mul_le_mul_of_nonneg_right hq (by linarith only [hδ0, hx])
      _ = _ := by ring
  have h2 := lt_of_mul_lt_mul_right h1 hQ.le
  have h3 : 9 / 4 * δ ^ 3 * (δ - 2 * ε) < (δ - x) ^ 2 * (1 + δ + 2 * x) * (δ - 2 * ε) :=
    calc 9 / 4 * δ ^ 3 * (δ - 2 * ε) = δ * (9 / 4 * (δ ^ 2 * (δ - 2 * ε))) := by ring
      _ < δ * ((δ - x - ε) ^ 2 * (1 + δ + 2 * x)) := mul_lt_mul_of_pos_left h2 hδ0
      _ = δ * (δ - x - ε) ^ 2 * (1 + δ + 2 * x) := by ring
      _ ≤ (δ - x) ^ 2 * (δ - 2 * ε) * (1 + δ + 2 * x) :=
        mul_le_mul_of_nonneg_right he (by linarith only [hδ0, hx])
      _ = _ := by ring
  have h4 := lt_of_mul_lt_mul_right h3 hδ2.le
  linarith only [h4]

/-- 6.2: `δ (1 + r) (1 + 2 r) < 1 - r`, that is `T = δ (o - x) - x (1 + 2 x) > 0`. -/
private theorem mul_one_add_mul_lt_one_sub {r δ : ℝ} (hr1 : r < 1) (hδ : 0 < δ)
    (h61 : 9 * δ < 4 * (1 - r) ^ 2 * (1 + δ + 2 * r * δ)) :
    δ * (1 + r) * (1 + 2 * r) < 1 - r := by
  have hr' : 0 < 1 - r := by linarith
  have hK : 4 * (1 - r) * ((1 + r) * (1 + 2 * r)) ≤ 9 - 4 * (1 - r) ^ 2 * (1 + 2 * r) := by
    nlinarith [sq_nonneg (4 * r - 1)]
  have h3 : 4 * (1 - r) * (δ * (1 + r) * (1 + 2 * r)) < 4 * (1 - r) * (1 - r) := by
    nlinarith [mul_le_mul_of_nonneg_left hK hδ.le]
  exact lt_of_mul_lt_mul_left h3 (by linarith)

/-- `5 δ < 4 (1 - r) ^ 2`, from `h61` and `(1 - r) ^ 2 (1 + 2 r) ≤ 1`. -/
private theorem five_mul_lt_four_mul_sq {r δ : ℝ} (hr1 : r < 1) (hδ : 0 < δ)
    (h61 : 9 * δ < 4 * (1 - r) ^ 2 * (1 + δ + 2 * r * δ)) : 5 * δ < 4 * (1 - r) ^ 2 := by
  have h0 : 0 ≤ 1 - (1 - r) ^ 2 * (1 + 2 * r) := by
    have e : 1 - (1 - r) ^ 2 * (1 + 2 * r) = r ^ 2 * (3 - 2 * r) := by ring
    rw [e]
    exact mul_nonneg (sq_nonneg r) (by linarith)
  nlinarith [mul_nonneg hδ.le h0]

/-- `135 (r δ) < 16`, from `5 δ < 4 (1 - r) ^ 2` and `27 r (1 - r) ^ 2 ≤ 4`. -/
private theorem mul_mul_lt_sixteen {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hA : 5 * δ < 4 * (1 - r) ^ 2) :
    135 * (r * δ) < 16 := by
  have h1 : 5 * (r * δ) < 4 * (r * (1 - r) ^ 2) := by
    nlinarith [mul_lt_mul_of_pos_left hA hr]
  have h2 : 27 * (r * (1 - r) ^ 2) ≤ 4 := by
    have e : 4 - 27 * (r * (1 - r) ^ 2) = (1 - 3 * r) ^ 2 * (4 - 3 * r) := by ring
    have : 0 ≤ (1 - 3 * r) ^ 2 * (4 - 3 * r) := by
      refine mul_nonneg (sq_nonneg _) ?_
      nlinarith
    linarith
  linarith

/-- `1 / 25 < (1 - δ (1 + 2 r)) ^ 2 - (r δ) ^ 2`, for `0 < r < 1` and `5 δ < 4 (1 - r) ^ 2`. -/
private theorem one_div_twentyfive_lt {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hδ : 0 < δ)
    (hA : 5 * δ < 4 * (1 - r) ^ 2) : 1 / 25 < (1 - δ * (1 + 2 * r)) ^ 2 - (r * δ) ^ 2 := by
  have h12r : 0 < 1 + 2 * r := by linarith only [hr]
  have hδ' : δ < 4 / 5 * (1 - r) ^ 2 := by linarith only [hA]
  have ho : 1 / 5 + (12 * r ^ 2 - 8 * r ^ 3) / 5 < 1 - δ * (1 + 2 * r) :=
    by linarith only [mul_lt_mul_of_pos_right hδ' h12r]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr4 : 0 ≤ r ^ 4 := by positivity
  rcases le_total r (1 / 2) with hr' | hr'
  · -- `r ≤ 1 / 2`: `o > 1 / 5 + 8 r ^ 2 / 5` and `δ ≤ 4 / 5`
    have hA' : 1 / 5 + 8 * r ^ 2 / 5 < 1 - δ * (1 + 2 * r) :=
      by linarith only [ho, mul_nonneg hr2 (by linarith only [hr'] : (0 : ℝ) ≤ 1 - 2 * r)]
    have hsq := pow_lt_pow_left₀ hA' (by positivity) two_ne_zero
    have hδ1 : δ ≤ 4 / 5 := by
      linarith only [hδ', mul_nonneg hr.le (by linarith only [hr1] : (0 : ℝ) ≤ 2 - r)]
    have hx : r ^ 2 * δ ^ 2 ≤ r ^ 2 * (4 / 5) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδ1 2) hr2
    generalize 1 - δ * (1 + 2 * r) = o at hsq ⊢
    linarith only [hsq, hx, hr4]
  · -- `r ≥ 1 / 2`: `o > 1 / 5 + 4 r ^ 2 / 5` and `δ ≤ 1 / 5`
    have hA' : 1 / 5 + 4 * r ^ 2 / 5 < 1 - δ * (1 + 2 * r) :=
      by linarith only [ho, mul_nonneg hr2 (by linarith only [hr1] : (0 : ℝ) ≤ 1 - r)]
    have hsq := pow_lt_pow_left₀ hA' (by positivity) two_ne_zero
    have hδ1 : δ ≤ 1 / 5 := by
      have : (1 - r) ^ 2 ≤ (1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hr1]) (by linarith only [hr']) 2
      linarith only [hδ', this]
    have hx : r ^ 2 * δ ^ 2 ≤ r ^ 2 * (1 / 5) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδ1 2) hr2
    generalize 1 - δ * (1 + 2 * r) = o at hsq ⊢
    linarith only [hsq, hx, hr2, hr4]

/-- `(1 + 2 x) ^ 2 ≤ 3 / 5 (2 + 5 x)` for `0 ≤ x` and `135 x < 16`. -/
private theorem sq_le_three_fifths_mul {x : ℝ} (hx : 0 ≤ x) (hx1 : 135 * x < 16) :
    (1 + 2 * x) ^ 2 ≤ 3 / 5 * (2 + 5 * x) := by
  nlinarith [mul_nonneg hx (by linarith : (0:ℝ) ≤ 16 / 135 - x)]

/-- `r (1 - r) ^ 4 ≤ 256 / 3125` for `r ≤ 1` (the cubic factor is positive on `[0, 1]`). -/
private theorem mul_one_sub_pow_four_le {r : ℝ} (hr1 : r ≤ 1) :
    r * (1 - r) ^ 4 ≤ 256 / 3125 := by
  have hc : 0 ≤ 256 - 565 * r + 450 * r ^ 2 - 125 * r ^ 3 := by
    nlinarith [sq_nonneg (r - 113 / 130), mul_nonneg (sq_nonneg r) (by linarith : (0:ℝ) ≤ 1 - r)]
  have e : 256 / 3125 - r * (1 - r) ^ 4 =
      (5 * r - 1) ^ 2 * (256 - 565 * r + 450 * r ^ 2 - 125 * r ^ 3) / 3125 := by
    ring
  have : 0 ≤ (5 * r - 1) ^ 2 * (256 - 565 * r + 450 * r ^ 2 - 125 * r ^ 3) / 3125 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hc) (by norm_num)
  linarith

/-- 6.6: the inequality (13) `x (1 - r) ^ 2 (1 + 2 x) ^ 2 ≤ (o ^ 2 - x ^ 2) (2 + 5 x)`, with
`x = r δ` and `o = 1 - δ (1 + 2 r)`. -/
private theorem ineq_thirteen {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hδ : 0 < δ)
    (h61 : 9 * δ < 4 * (1 - r) ^ 2 * (1 + δ + 2 * r * δ)) :
    r * δ * (1 - r) ^ 2 * (1 + 2 * (r * δ)) ^ 2 ≤
      ((1 - δ * (1 + 2 * r)) ^ 2 - (r * δ) ^ 2) * (2 + 5 * (r * δ)) := by
  have hA := five_mul_lt_four_mul_sq hr1 hδ h61
  have hX := mul_mul_lt_sixteen hr hr1 hA
  have hG := one_div_twentyfive_lt hr hr1 hδ hA
  have hx0 : 0 ≤ r * δ := (mul_pos hr hδ).le
  have hQ := sq_le_three_fifths_mul hx0 hX
  have hP := mul_one_sub_pow_four_le hr1.le
  have hδa : δ ≤ 4 / 5 * (1 - r) ^ 2 := by linarith only [hA]
  have hT : 0 ≤ r * (1 - r) ^ 2 * (1 + 2 * (r * δ)) ^ 2 :=
    mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) (sq_nonneg _)
  have s1 : r * δ * (1 - r) ^ 2 * (1 + 2 * (r * δ)) ^ 2 ≤
      4 / 5 * (r * (1 - r) ^ 4) * (1 + 2 * (r * δ)) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hδa hT]
  have hR : 0 ≤ 4 / 5 * (r * (1 - r) ^ 4) :=
    mul_nonneg (by norm_num) (mul_nonneg hr.le (pow_nonneg (sub_nonneg.2 hr1.le) 4))
  have s2 : 4 / 5 * (r * (1 - r) ^ 4) * (1 + 2 * (r * δ)) ^ 2 ≤
      4 / 5 * (r * (1 - r) ^ 4) * (3 / 5 * (2 + 5 * (r * δ))) :=
    mul_le_mul_of_nonneg_left hQ hR
  have s3 : 4 / 5 * (r * (1 - r) ^ 4) * (3 / 5 * (2 + 5 * (r * δ))) ≤
      4 / 5 * (256 / 3125) * (3 / 5 * (2 + 5 * (r * δ))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num))
      (by linarith only [hx0])
  have s4 : 4 / 5 * (256 / 3125) * (3 / 5 * (2 + 5 * (r * δ))) ≤
      1 / 25 * (2 + 5 * (r * δ)) := by
    linarith only [hx0]
  have s5 : 1 / 25 * (2 + 5 * (r * δ)) ≤
      ((1 - δ * (1 + 2 * r)) ^ 2 - (r * δ) ^ 2) * (2 + 5 * (r * δ)) :=
    mul_le_mul_of_nonneg_right hG.le (by linarith only [hx0])
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- 6.3: `x M Δ - 2 δ o ^ 2 ε ^ 2 = 2 p (o + x) T`, with `p = x ^ 2 - ε ^ 2`, `M = 1 + 2 x`,
`M Δ = 2 x δ (o ^ 2 - p) - 2 p M (o + x)` and `T = δ (o - x) - x (1 + 2 x)`. -/
private theorem ineq_ten_identity (o x ε δ : ℝ) :
    x * (2 * x * (δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) -
        2 * (x ^ 2 - ε ^ 2) * (1 + 2 * x) * (o + x)) - 2 * (δ * o ^ 2) * ε ^ 2 =
      2 * (x ^ 2 - ε ^ 2) * (o + x) * (δ * (o - x) - x * (1 + 2 * x)) := by
  ring

/-- 6.5, the key estimate: `2 J₁ (N J + s o x) ≥ x (s o + J) ^ 2`, multiplied by `M ^ 2`. Here
`J = δ (o ^ 2 - p) / M`, `J₁ = δ o ^ 2 / M` and `N = M + y`; the input is (13). -/
private theorem ineq_ten_key_estimate {s o y x ε δ : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hεx : ε < x)
    (hy : x ≤ y) (hsδ : s ≤ δ - x) (hox : x < o)
    (h13 : x * (δ - x) ^ 2 * (1 + 2 * x) ^ 2 ≤ δ ^ 2 * (o ^ 2 - x ^ 2) * (2 + 5 * x)) :
    x * ((1 + 2 * x) * s * o + δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) ^ 2 ≤
      2 * (δ * o ^ 2) * ((1 + 2 * x + y) * (δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) +
        (1 + 2 * x) * s * o * x) := by
  have hx : 0 < x := hε.trans_lt hεx
  have ho : 0 < o := hx.trans hox
  have hδ0 : 0 < δ := by linarith only [hs, hsδ, hx]
  have hp : 0 < x ^ 2 - ε ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hεx hε two_ne_zero)
  have hpx : x ^ 2 - ε ^ 2 ≤ x ^ 2 := sub_le_self _ (sq_nonneg ε)
  have hox2 : x ^ 2 < o ^ 2 := pow_lt_pow_left₀ hox hx.le two_ne_zero
  generalize x ^ 2 - ε ^ 2 = p at *
  have hJ0 : 0 < δ * (o ^ 2 - p) := mul_pos hδ0 (by linarith only [hox2, hpx])
  have hJJ1 : δ * (o ^ 2 - p) ≤ δ * o ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [hp]) hδ0.le
  have hJ' : δ * (o ^ 2 - x ^ 2) ≤ δ * (o ^ 2 - p) :=
    mul_le_mul_of_nonneg_left (by linarith only [hpx]) hδ0.le
  generalize hJ : δ * (o ^ 2 - p) = J at *
  have hs2 : s ^ 2 ≤ (δ - x) ^ 2 := pow_le_pow_left₀ hs.le hsδ 2
  have hQ : 0 ≤ δ ^ 2 * (o ^ 2 - x ^ 2) := mul_nonneg (sq_nonneg δ) (by linarith only [hox2])
  have hA : x * ((1 + 2 * x) * s) ^ 2 ≤ (2 + 3 * x + 2 * y) * (δ ^ 2 * (o ^ 2 - x ^ 2)) := by
    have hA1 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hx.le (sq_nonneg (1 + 2 * x)))
    have hA3 := mul_nonneg (by linarith only [hy] : (0 : ℝ) ≤ 2 * y - 2 * x) hQ
    linarith only [hA1, h13, hA3]
  have hB : x * ((1 + 2 * x) * s * o) ^ 2 ≤ (2 + 3 * x + 2 * y) * (J * (δ * o ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right hA (sq_nonneg o)
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hJ' (mul_nonneg hδ0.le (sq_nonneg o)))
      (by linarith only [hx, hy] : (0 : ℝ) ≤ 2 + 3 * x + 2 * y)
    linarith only [h, h']
  have f1 : 0 ≤ 2 * ((1 + 2 * x) * s * o * x) * (δ * o ^ 2 - J) :=
    mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hx]) hs.le) ho.le) hx.le))
      (by linarith only [hJ, mul_nonneg hδ0.le hp.le])
  have f2 : x * J ^ 2 ≤ x * (J * (δ * o ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left hJJ1 hJ0.le]) hx.le
  linarith only [hB, f1, f2]

/-- (10) in the variables of §6 from 6.2 (`T > 0`) and (13). -/
private theorem ineq_ten_of_bounds {s o y x ε δ : ℝ} (hs : 0 < s) (ho : 0 < o) (hε : 0 ≤ ε)
    (hεx : ε < x) (hy : x ≤ y) (hδ0 : 0 < δ) (hsδ : s ≤ δ - x) (hox : x < o)
    (hT : 0 < δ * (o - x) - x * (1 + 2 * x))
    (h13 : x * (δ - x) ^ 2 * (1 + 2 * x) ^ 2 ≤ δ ^ 2 * (o ^ 2 - x ^ 2) * (2 + 5 * x)) :
    0 < 2 * x * (δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) -
        2 * (x ^ 2 - ε ^ 2) * (1 + 2 * x) * (o + x) ∧
      0 < δ * (o ^ 2 - (x ^ 2 - ε ^ 2)) * (1 + 2 * x + y) +
        (1 + 2 * x) * s * (o * x + (x ^ 2 - ε ^ 2)) ∧
      ε ^ 2 * ((1 + 2 * x) * (s * o - (x ^ 2 - ε ^ 2)) + δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) ^ 2 <
        (2 * x * (δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) -
            2 * (x ^ 2 - ε ^ 2) * (1 + 2 * x) * (o + x)) *
          (δ * (o ^ 2 - (x ^ 2 - ε ^ 2)) * (1 + 2 * x + y) +
            (1 + 2 * x) * s * (o * x + (x ^ 2 - ε ^ 2))) := by
  have hx : 0 < x := hε.trans_lt hεx
  have h63 := ineq_ten_identity o x ε δ
  have h65 := ineq_ten_key_estimate hs hε hεx hy hsδ hox h13
  have hp : 0 < x ^ 2 - ε ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hεx hε two_ne_zero)
  have hpx : x ^ 2 - ε ^ 2 ≤ x ^ 2 := sub_le_self _ (sq_nonneg ε)
  have hox2 : x ^ 2 < o ^ 2 := pow_lt_pow_left₀ hox hx.le two_ne_zero
  have hε2 : 0 ≤ 2 * (δ * o ^ 2) * ε ^ 2 := by positivity
  have hJ : 0 < δ * (o ^ 2 - (x ^ 2 - ε ^ 2)) := mul_pos hδ0 (by linarith only [hox2, hpx])
  clear h13 hsδ
  generalize x ^ 2 - ε ^ 2 = p at *
  generalize δ * (o ^ 2 - p) = J at *
  have hM : 0 < 1 + 2 * x := by linarith only [hx]
  have hpM : 0 < 2 * p * (1 + 2 * x) := mul_pos (mul_pos two_pos hp) hM
  have hpT : 0 < 2 * p * (o + x) * (δ * (o - x) - x * (1 + 2 * x)) :=
    mul_pos (mul_pos (by linarith only [hp]) (by linarith only [ho, hx])) hT
  have hxD : 2 * (δ * o ^ 2) * ε ^ 2 < x * (2 * x * J - 2 * p * (1 + 2 * x) * (o + x)) := by
    linarith only [h63, hpT]
  have hD : 0 < 2 * x * J - 2 * p * (1 + 2 * x) * (o + x) :=
    pos_of_mul_pos_right (hε2.trans_lt hxD) hx.le
  have hK₂ : 0 < J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p) :=
    add_pos (mul_pos hJ (by linarith only [hx, hy]))
      (mul_pos (mul_pos hM hs) (add_pos (mul_pos ho hx) hp))
  refine ⟨hD, hK₂, ?_⟩
  -- 6.4: `0 < K₁ ≤ M s o + J` and `K₂ ≥ N J + M s o x`
  have hJp : 2 * p * (1 + 2 * x) < J := by
    have h1 : 2 * p * (1 + 2 * x) * (2 * x) < 2 * p * (1 + 2 * x) * (o + x) :=
      mul_lt_mul_of_pos_left (by linarith only [hox]) hpM
    have h2 : 2 * x * (2 * p * (1 + 2 * x)) < 2 * x * J := by linarith only [h1, hD]
    exact lt_of_mul_lt_mul_left h2 (by linarith only [hx])
  have hso : 0 < (1 + 2 * x) * (s * o) := mul_pos hM (mul_pos hs ho)
  have hK₁ : 0 < (1 + 2 * x) * (s * o - p) + J := by linarith only [hso, hJp, hpM]
  have hK₁' : (1 + 2 * x) * (s * o - p) + J ≤ (1 + 2 * x) * s * o + J := by
    linarith only [mul_pos hM hp]
  have hK₂' : (1 + 2 * x + y) * J + (1 + 2 * x) * s * o * x ≤
      J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p) := by
    linarith only [mul_pos (mul_pos hM hs) hp]
  -- 6.5: `x ε ^ 2 K₁ ^ 2 ≤ ε ^ 2 x (M s o + J) ^ 2 ≤ 2 δ o ^ 2 ε ^ 2 K₂ < x Δ K₂`
  have hsq := pow_le_pow_left₀ hK₁.le hK₁' 2
  have key : x * (ε ^ 2 * ((1 + 2 * x) * (s * o - p) + J) ^ 2) <
      x * ((2 * x * J - 2 * p * (1 + 2 * x) * (o + x)) *
        (J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p))) :=
    calc x * (ε ^ 2 * ((1 + 2 * x) * (s * o - p) + J) ^ 2)
        = ε ^ 2 * (x * ((1 + 2 * x) * (s * o - p) + J) ^ 2) := by ring
      _ ≤ ε ^ 2 * (x * ((1 + 2 * x) * s * o + J) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hx.le) (sq_nonneg ε)
      _ ≤ ε ^ 2 * (2 * (δ * o ^ 2) * (J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p))) :=
          mul_le_mul_of_nonneg_left (h65.trans (mul_le_mul_of_nonneg_left hK₂'
            (mul_nonneg two_pos.le (mul_nonneg hδ0.le (sq_nonneg o))))) (sq_nonneg ε)
      _ = 2 * (δ * o ^ 2) * ε ^ 2 * (J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p)) := by
          ring
      _ < x * (2 * x * J - 2 * p * (1 + 2 * x) * (o + x)) *
          (J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p)) :=
          mul_lt_mul_of_pos_right hxD hK₂
      _ = x * ((2 * x * J - 2 * p * (1 + 2 * x) * (o + x)) *
          (J * (1 + 2 * x + y) + (1 + 2 * x) * s * (o * x + p))) := by ring
  exact lt_of_mul_lt_mul_left key hx.le

/-- (10) in the variables of §6: `Δ > 0`, `K₂ > 0` and `ε ^ 2 K₁ ^ 2 < Δ K₂`, all multiplied by
`M = 1 + 2 x`. -/
private theorem ineq_ten_of_extremal {s o y x ε δ C : ℝ} (hs : 0 < s) (ho : 0 < o) (hε : 0 ≤ ε)
    (hεx : ε < x) (hy : x + ε ≤ y) (hδ : δ = s + y) (hsum : o = 1 - δ - 2 * x) (hC : 9 / 4 < C)
    (h11 : s ^ 2 * (1 + δ + 2 * x) = C * δ * ((s + x) ^ 2 - ε ^ 2)) :
    0 < 2 * x * (δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) -
        2 * (x ^ 2 - ε ^ 2) * (1 + 2 * x) * (o + x) ∧
      0 < δ * (o ^ 2 - (x ^ 2 - ε ^ 2)) * (1 + 2 * x + y) +
        (1 + 2 * x) * s * (o * x + (x ^ 2 - ε ^ 2)) ∧
      ε ^ 2 * ((1 + 2 * x) * (s * o - (x ^ 2 - ε ^ 2)) + δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) ^ 2 <
        (2 * x * (δ * (o ^ 2 - (x ^ 2 - ε ^ 2))) -
            2 * (x ^ 2 - ε ^ 2) * (1 + 2 * x) * (o + x)) *
          (δ * (o ^ 2 - (x ^ 2 - ε ^ 2)) * (1 + 2 * x + y) +
            (1 + 2 * x) * s * (o * x + (x ^ 2 - ε ^ 2))) := by
  have hx : 0 < x := hε.trans_lt hεx
  have hδ0 : 0 < δ := by rw [hδ]; linarith only [hs, hy, hx, hε]
  have hxδ : x < δ := by rw [hδ]; linarith only [hs, hy, hε]
  have h61 := nine_mul_pow_three_lt hs hε hεx hy hδ hC h11
  -- the normalized variable `r = x / δ`
  obtain ⟨r, rfl⟩ : ∃ r, x = r * δ := ⟨x / δ, (div_mul_cancel₀ x hδ0.ne').symm⟩
  have hr0 : 0 < r := pos_of_mul_pos_left hx hδ0.le
  have hr1 : r < 1 := by
    by_contra h
    exact absurd hxδ (not_lt.2 (le_mul_of_one_le_left hδ0.le (not_lt.1 h)))
  have h61' : 9 * δ < 4 * (1 - r) ^ 2 * (1 + δ + 2 * r * δ) :=
    lt_of_mul_lt_mul_left
      (by linarith only [h61] :
        δ ^ 2 * (9 * δ) < δ ^ 2 * (4 * (1 - r) ^ 2 * (1 + δ + 2 * r * δ)))
      (pow_pos hδ0 2).le
  have h62 := mul_one_add_mul_lt_one_sub hr1 hδ0 h61'
  have h66 := ineq_thirteen hr0 hr1 hδ0 h61'
  subst hsum
  have hT : 0 < δ * (1 - δ - 2 * (r * δ) - r * δ) - r * δ * (1 + 2 * (r * δ)) := by
    linarith only [mul_pos hδ0 (by linarith only [h62] :
      (0 : ℝ) < (1 - r) - δ * (1 + r) * (1 + 2 * r))]
  have h13 : r * δ * (δ - r * δ) ^ 2 * (1 + 2 * (r * δ)) ^ 2 ≤
      δ ^ 2 * ((1 - δ - 2 * (r * δ)) ^ 2 - (r * δ) ^ 2) * (2 + 5 * (r * δ)) := by
    linarith only [mul_le_mul_of_nonneg_left h66 (sq_nonneg δ)]
  have hox : r * δ < 1 - δ - 2 * (r * δ) := by
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (sub_nonpos.2 (not_lt.1 h))
    have h2 : 0 < r * δ * (1 + 2 * (r * δ)) := mul_pos hx (by linarith only [hx])
    linarith only [hT, h1, h2]
  exact ineq_ten_of_bounds hs ho hε hεx (by linarith only [hy, hε]) hδ0
    (by linarith only [hδ, hy, hε]) hox hT h13

/-- §6: the inequalities (10) `Δ > 0`, `K₂ > 0`, `(x_b - x_c) ^ 2 K₁ ^ 2 < 4 Δ K₂`, multiplied by
`M = 1 + x_b + x_c`. -/
theorem ineq_ten {s o xa xb xc C : ℝ} (hs : 0 < s) (ho : 0 < o) (hxb : 0 < xb)
    (hxc : 0 < xc) (hsum : s + o + xa + xb + xc = 1) (hba : xb ≤ xa) (hca : xc ≤ xa)
    (hC : 9 / 4 < C) (h4 : s ^ 2 * (2 - o) = C * ((s + xa) * (s + xb) * (s + xc))) :
    0 < (s + xa) * (o ^ 2 - xb * xc) * (xb + xc) -
        (1 + xb + xc) * (xb * xc) * (2 * o + xb + xc) ∧
      0 < (s + xa) * (o ^ 2 - xb * xc) * (1 + xb + xc + xa) +
        (1 + xb + xc) * s * (o * (xb + xc) / 2 + xb * xc) ∧
      (xb - xc) ^ 2 *
          ((1 + xb + xc) * (s * o - xb * xc) + (s + xa) * (o ^ 2 - xb * xc)) ^ 2 <
        4 * ((s + xa) * (o ^ 2 - xb * xc) * (xb + xc) -
            (1 + xb + xc) * (xb * xc) * (2 * o + xb + xc)) *
          ((s + xa) * (o ^ 2 - xb * xc) * (1 + xb + xc + xa) +
            (1 + xb + xc) * s * (o * (xb + xc) / 2 + xb * xc)) := by
  have hg : 1 + (s + xa) + 2 * ((xb + xc) / 2) = 2 - o := by linarith only [hsum]
  have hab : |xb - xc| < xb + xc := abs_lt.2 ⟨by linarith only [hxb], by linarith only [hxc]⟩
  have hab' : |xb - xc| ≤ 2 * xa - (xb + xc) :=
    abs_le.2 ⟨by linarith only [hca], by linarith only [hba]⟩
  have hε2 : (|xb - xc| / 2) ^ 2 = ((xb - xc) / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  obtain ⟨h1, h2, h3⟩ := ineq_ten_of_extremal (y := xa) (x := (xb + xc) / 2) (ε := |xb - xc| / 2)
    (δ := s + xa) hs ho (div_nonneg (abs_nonneg _) (by norm_num))
    (by linarith only [hab]) (by linarith only [hab']) rfl (by linarith only [hsum]) hC
    (by rw [hg, hε2, h4]; ring)
  rw [hε2] at h1 h2 h3
  have hxp : ((xb + xc) / 2) ^ 2 - ((xb - xc) / 2) ^ 2 = xb * xc := by ring
  have hxx : 2 * ((xb + xc) / 2) = xb + xc := by ring
  rw [hxp, hxx] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · exact h1.trans_eq (by ring)
  · exact h2.trans_eq (by ring)
  · exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq
      (mul_lt_mul_of_pos_left h3 (by norm_num : (0 : ℝ) < 4)) (by ring))

end Percolation.StarRatio
