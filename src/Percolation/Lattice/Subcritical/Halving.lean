/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.HalvingPath
public import Percolation.Lattice.Subcritical.Scale

/-!
# The two-point function decays exponentially up to a polynomial factor

Outline: `GUIDE.md` §12.6.

Let the inverse correlation length `λ` be positive, let `ξ` be the rate of decay
(`Lattice.decayRate`), and let `B = 2 + 1 / p + 1 / λ` (`Lattice.subcriticalScale`). Then

`0 ≤ -log τ(0, x) - ξ(x) ≤ C log (B (1 + ‖x‖))`, where `C = 12 d ^ 3`

for all sites `x` (`Lattice.decayRate_le_neg_log`, `Lattice.neg_log_twoPoint_sub_decayRate_le`).
Equivalently `τ(0, x) ≥ exp (-ξ(x)) / (B (1 + ‖x‖)) ^ C`
(`Lattice.exp_neg_decayRate_div_le_twoPoint`).

In the halving inequality `Lattice.pow_mul_twoPoint_two_nsmul_le` the radius is chosen as a multiple
of `(d B (1 + ‖x‖)) ^ 2`. Then the one-arm probability is at most half of the left side, because
`τ(0, y) ≤ exp (-λ ‖y‖)`. This gives `τ(0, 2 x) ≤ (B (1 + ‖x‖)) ^ C' τ(0, x) ^ 2`
(`Lattice.two_mul_neg_log_twoPoint_le`), and the bound follows by iteration over `2 ^ j x`.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- A lower bound for the radius `R` of a box: the decay `exp (-λ R)` beats the number of sites of
the sphere and the probability of a path of length `d (2 n + 1)`. The numbers `l` and `B` are the
inverse correlation length and the scale. -/
private theorem two_mul_pow_mul_exp_le {q l B : ℝ} (hq : 0 < q) (hB : 3 ≤ B)
    (hqB : -Real.log q ≤ Real.log B) (hlB : 1 / B ≤ l) (hd : 0 < d) (n : ℕ) {R : ℕ}
    (hR : 10 * (d * (B * (1 + n))) ^ 2 ≤ R) :
    2 * ((2 * R + 1) ^ d * Real.exp (-(l * R))) ≤ q ^ (d * (2 * n + 1)) := by
  have hB0 : 0 < B := three_pos.trans_le hB
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hc : 0 < 4 * d * B := by positivity
  -- the logarithm of `y = 2 R + 1` is at most `y / c + c - 2` for `c = 4 d B`
  have h1 : d * Real.log (2 * R + 1) ≤ R / B / 2 + 1 / (4 * B) + 4 * d ^ 2 * B - 2 * d := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 * R + 1) / (4 * d * B) by positivity)
    have h' := Real.log_le_sub_one_of_pos hc
    rw [Real.log_div (by positivity) hc.ne'] at h
    calc d * Real.log (2 * R + 1) ≤ d * ((2 * R + 1) / (4 * d * B) + 4 * d * B - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
          field_simp
          ring
  have h2 : R / B ≤ l * R := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hlB (Nat.cast_nonneg _)
  have h3 : 10 * (d ^ 2 * B * (2 * n + 1)) ≤ R / B := by
    rw [le_div_iff₀ hB0]
    refine le_trans ?_ hR
    have : (2 * n + 1 : ℝ) ≤ (1 + n) ^ 2 := by linarith [sq_nonneg (n : ℝ), add_sq (1 : ℝ) n]
    calc 10 * (d ^ 2 * B * (2 * n + 1)) * B = 10 * (d * B) ^ 2 * (2 * n + 1) := by ring
      _ ≤ 10 * (d * B) ^ 2 * (1 + n) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 10 * (d * (B * (1 + n))) ^ 2 := by ring
  have h4 : d * (2 * n + 1) * -Real.log q ≤ d ^ 2 * B * (2 * n + 1) := by
    calc d * (2 * n + 1) * -Real.log q ≤ d * (2 * n + 1) * B :=
          mul_le_mul_of_nonneg_left (hqB.trans (Real.log_le_self hB0.le)) (by positivity)
      _ = d * B * (2 * n + 1) := by ring
      _ ≤ d ^ 2 * B * (2 * n + 1) := by
          gcongr
          exact le_self_pow₀ hd1 two_ne_zero
  have h5 : 1 / (4 * B) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h6 : d ^ 2 * B ≤ d ^ 2 * B * (2 * n + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul two_ne_zero (by positivity), Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos two_pos]

/-- The one-arm probability decays exponentially in the radius, up to the number of sites of the
sphere. -/
theorem armProb_le_mul_exp (p : unitInterval) (n : ℕ) :
    armProb d p n ≤ (2 * n + 1) ^ d * Real.exp (-(invCorrLength d p * n)) :=
  armProb_le_of_twoPoint_le (twoPoint_le_exp_neg_mul_supNorm p) n

/-- **Halving inequality** with an explicit polynomial factor. -/
theorem pow_mul_twoPoint_two_nsmul_le_mul_sq (h : 0 < invCorrLength d p) (x : Site d) :
    (p : ℝ) ^ d * twoPoint p 0 (2 • x) ≤
      2 * (32 * (d * (subcriticalScale d p * (1 + supNorm x))) ^ 2) ^ d ^ 2 *
        twoPoint p 0 x ^ 2 := by
  have hp := pos_of_invCorrLength_pos h
  have hd := dim_pos_of_invCorrLength_pos h
  have hB := three_le_subcriticalScale d hp
  set B := subcriticalScale d p
  set n := supNorm x
  set S : ℝ := d * (B * (1 + n))
  have hS : 3 ≤ S := by
    have h1 : B ≤ B * (1 + n) :=
      le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right n.cast_nonneg)
    exact (hB.trans h1).trans (le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.2 hd))
  set R := ⌈10 * S ^ 2⌉₊
  have hR : 10 * S ^ 2 ≤ R := Nat.le_ceil _
  have hR' : 2 * (R : ℝ) + 1 ≤ 32 * S ^ 2 := by
    have h1 : (R : ℝ) < 10 * S ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 3 ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ three_pos.le hS 2
    linarith
  have harm : 2 * armProb d p R ≤ (p : ℝ) ^ d * twoPoint p 0 (2 • x) := by
    calc 2 * armProb d p R ≤ 2 * ((2 * R + 1) ^ d * Real.exp (-(invCorrLength d p * R))) :=
          mul_le_mul_of_nonneg_left (armProb_le_mul_exp p R) two_pos.le
      _ ≤ (p : ℝ) ^ (d * (2 * n + 1)) :=
          two_mul_pow_mul_exp_le hp hB (neg_log_le_log_subcriticalScale d hp)
            (one_div_subcriticalScale_le_invCorrLength h) hd n hR
      _ ≤ (p : ℝ) ^ (d + oneNorm (2 • x)) := by
          refine pow_le_pow_of_le_one p.property.1 p.property.2 ?_
          rw [oneNorm_nsmul]
          linarith [oneNorm_le_mul_supNorm x]
      _ ≤ _ := by
          rw [pow_add]
          exact mul_le_mul_of_nonneg_left (pow_oneNorm_le_twoPoint p _) (pow_nonneg p.property.1 _)
  have hmain := pow_mul_twoPoint_two_nsmul_le p R x
  have hpow : (2 * (R : ℝ) + 1) ^ d ^ 2 * twoPoint p 0 x ^ 2 ≤
      (32 * S ^ 2) ^ d ^ 2 * twoPoint p 0 x ^ 2 := by gcongr
  linarith

/-- **Halving inequality** in logarithmic form: `-log τ(0, x)` is almost additive under doubling. -/
theorem two_mul_neg_log_twoPoint_le (h : 0 < invCorrLength d p) (x : Site d) :
    2 * -Real.log (twoPoint p 0 x) ≤ -Real.log (twoPoint p 0 (2 • x)) +
      ((2 * d ^ 3 + 3 * d ^ 2 + 1) * Real.log 2 +
        (2 * d ^ 2 + d) * Real.log (subcriticalScale d p * (1 + supNorm x))) := by
  have hp := pos_of_invCorrLength_pos h
  have hp' : (0 : ℝ) < p := hp
  have hd := dim_pos_of_invCorrLength_pos h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hB := subcriticalScale_pos d p
  have hτ := fun y => twoPoint_pos hp (0 : Site d) y
  have key := pow_mul_twoPoint_two_nsmul_le_mul_sq h x
  set T : ℝ := subcriticalScale d p * (1 + supNorm x)
  have hT : 0 < T := by positivity
  rw [← Real.log_le_log_iff (mul_pos (pow_pos hp' _) (hτ _))
      (mul_pos (by positivity) (pow_pos (hτ x) _)), Real.log_mul (by positivity) (hτ _).ne',
    Real.log_mul (by positivity) (pow_pos (hτ x) _).ne', Real.log_mul two_ne_zero (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_mul hd'.ne' hT.ne', show (32 : ℝ) = 2 ^ 5 by norm_num,
    Real.log_pow] at key
  have h1 : -Real.log p ≤ Real.log T := (neg_log_le_log_subcriticalScale d hp).trans
    (Real.log_le_log hB (le_mul_of_one_le_right hB.le
      (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  have h2 : Real.log d ≤ (d - 1) * Real.log 2 := by
    have : (d : ℝ) ≤ 2 ^ (d - 1) := by
      exact_mod_cast Nat.le_of_pred_lt (Nat.lt_two_pow_self (n := d - 1))
    simpa [Nat.cast_sub hd] using Real.log_le_log hd' this
  have h3 := mul_le_mul_of_nonneg_left h1 hd'.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * d ^ 2)
  push_cast at key
  linarith

/-- **The two-point function decays exponentially up to a polynomial factor**, upper bound for
`-log τ`: if the inverse correlation length is positive, then `-log τ(0, x)` exceeds the rate of
decay `ξ(x)` by at most `12 d ^ 3 log (B (1 + ‖x‖))`. The lower bound is
`Lattice.decayRate_le_neg_log`. -/
theorem neg_log_twoPoint_sub_decayRate_le (h : 0 < invCorrLength d p) (x : Site d) :
    -Real.log (twoPoint p 0 x) - decayRate p x ≤
      correctionExponent d * Real.log (subcriticalScale d p * (1 + supNorm x)) := by
  have hB := three_le_subcriticalScale d (pos_of_invCorrLength_pos h)
  have hd := dim_pos_of_invCorrLength_pos h
  let g (y : Site d) : ℝ := -Real.log (twoPoint p 0 y)
  let T (y : Site d) : ℝ := Real.log (subcriticalScale d p * (1 + supNorm y))
  let a : ℝ := (2 * d ^ 3 + 3 * d ^ 2 + 1) * Real.log 2
  let k : ℝ := 2 * d ^ 2 + d
  have hk : 0 ≤ k := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT : ∀ y, Real.log 2 ≤ T y := fun y => by
    refine Real.log_le_log two_pos ?_
    have : (0 : ℝ) ≤ supNorm y := Nat.cast_nonneg _
    nlinarith
  have hT2 : ∀ y, T (2 • y) ≤ Real.log 2 + T y := fun y => by
    have : (0 : ℝ) ≤ supNorm y := Nat.cast_nonneg _
    rw [← Real.log_mul two_ne_zero (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [supNorm_nsmul, Nat.cast_mul, Nat.cast_two]
    nlinarith
  -- the corrected function at least doubles when the site is doubled
  let φ (y : Site d) : ℝ := g y - (a + k * Real.log 2) - k * T y
  have hφ : ∀ y, 2 * φ y ≤ φ (2 • y) := fun y => by
    have h1 : 2 * g y ≤ g (2 • y) + (a + k * T y) := two_mul_neg_log_twoPoint_le h y
    have h2 := mul_le_mul_of_nonneg_left (hT2 y) hk
    simp only [φ]
    linarith
  have hiter : ∀ j : ℕ, 2 ^ j * φ x ≤ φ (2 ^ j • x) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_smul]
      exact (mul_le_mul_of_nonneg_left ih two_pos.le).trans (hφ _)
  have hle : ∀ y, φ y ≤ g y := fun y => by
    have : 0 ≤ k * T y := mul_nonneg hk (hlog2.le.trans (hT y))
    have : 0 ≤ a := by positivity
    have : 0 ≤ k * Real.log 2 := by positivity
    simp only [φ]
    linarith
  have hlim : φ x ≤ decayRate p x := by
    refine ge_of_tendsto' ((tendsto_decayRate p x).comp (tendsto_pow_atTop_atTop_of_one_lt
      one_lt_two)) fun j => ?_
    rw [Function.comp_apply, le_div_iff₀' (by positivity), Nat.cast_pow, Nat.cast_two]
    exact (hiter j).trans (hle _)
  have hfinal : a + k * Real.log 2 + k * T x ≤ correctionExponent d * T x := by
    have h1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    have h2 : (d : ℝ) ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
    have h3 : (d : ℝ) ≤ d ^ 3 := le_self_pow₀ h1 three_ne_zero
    have h4 : (1 : ℝ) ≤ d ^ 3 := one_le_pow₀ h1
    calc a + k * Real.log 2 + k * T x
        = (2 * d ^ 3 + 5 * d ^ 2 + d + 1) * Real.log 2 + (2 * d ^ 2 + d) * T x := by
          simp only [a, k]
          ring
      _ ≤ (2 * d ^ 3 + 5 * d ^ 2 + d + 1) * T x + (2 * d ^ 2 + d) * T x :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hT x) (by positivity)) _
      _ = (2 * d ^ 3 + 7 * d ^ 2 + 2 * d + 1) * T x := by ring
      _ ≤ (12 * d ^ 3) * T x :=
          mul_le_mul_of_nonneg_right (by linarith) (hlog2.le.trans (hT x))
      _ = correctionExponent d * T x := by
          rw [correctionExponent_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp only [φ, g, T] at hlim hfinal
  linarith

/-- **The two-point function decays exponentially up to a polynomial factor**: if the inverse
correlation length is positive, then `τ(0, x) ≥ exp (-ξ(x)) / (B (1 + ‖x‖)) ^ (12 d ^ 3)`. The
upper bound `τ(0, x) ≤ exp (-ξ(x))` is `Lattice.twoPoint_le_exp_neg_decayRate`. -/
theorem exp_neg_decayRate_div_le_twoPoint (h : 0 < invCorrLength d p) (x : Site d) :
    Real.exp (-decayRate p x) /
      (subcriticalScale d p * (1 + supNorm x)) ^ correctionExponent d ≤ twoPoint p 0 x := by
  have hT : 0 < subcriticalScale d p * (1 + supNorm x) := by
    have := subcriticalScale_pos d p
    positivity
  have hτ := twoPoint_pos (pos_of_invCorrLength_pos h) 0 x
  rw [← Real.log_le_log_iff (by positivity) hτ, Real.log_div (Real.exp_ne_zero _) (by positivity),
    Real.log_exp, Real.log_pow]
  linarith [neg_log_twoPoint_sub_decayRate_le h x]

end Percolation.Lattice
