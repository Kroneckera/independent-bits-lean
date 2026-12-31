/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Percolation.Influence.Explicit.Scales
public import Percolation.Tools.Analysis.ExpEstimates

/-!
# The cuts in the explicit influence bound

Outline: `GUIDE.md` §11.4. Pure real analysis; no network appears.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Let `b = ⌊log_{2 ^ 32} m⌋`. The two-logarithm bound for the influences of a connection has three
free parameters, the cuts of the birth argument: at a main scale `s` the clusters are cut at the
masses `D s`, `ρ s` and `ρ β s`. For all cuts with `1 ≤ D`, `D + 1 ≤ ρ`, `1 < β` and `ρ β ≤ b` it
reads `I ^ 2 ≤ 73500 m B / b` (`Network.sq_sum_influence_le_cutDensity` in
`Influence/Explicit/Bound`), where `B = cutDensity b D ρ β` is a sum of four parts:

* `3 / ρ`: the excess over `ρ s`;
* `log₂ (4 (D + 1)) (e ^ ((D + 1) / 10 ^ 4) √((log₁₆ (2 (D + 1) b ^ 4) + 1) / (5 b)) + 1 / b ^ 2)`:
  the doublings between `s` and `D s`;
* `(ln 3 + (6 b + 8) ln 16) / (10 b D ln β)`: the jumps by the factor `β`;
* `√(ρ β / b) / 2`: the clusters of mass at most `ρ β s`.

This file chooses the cuts `D = 40 ln b`, `ρ = b ^ (3 / 8)`, `β = b ^ (1 / 8)`: if `ln ln m ≥ 30`,
then `I ≤ 3000 √(m / ln m) / ln ln m` (`le_of_forall_cuts`).

With `x = ln b`, all parts except the jumps are at most `x ^ n e ^ (-κ x)` up to a constant, and
such a product decreases for `x ≥ n / κ` (`Real.pow_mul_exp_neg_le`); so one evaluation at the
start of the range covers every `b`.
-/

@[expose] public section

namespace Percolation

/-! ### Exponentials against powers -/

/-- `x ^ n e ^ (-κ x) ≤ a` for `x ≥ x₀`, if `κ x₀ = k ≥ n` and `x₀ ^ n ≤ a 2.718 ^ k`. -/
private theorem pow_mul_exp_neg_le_of_eq (k : ℕ) {n : ℕ} {κ x₀ x a : ℝ} (hx₀ : 0 < x₀)
    (hk : κ * x₀ = k) (hn : n ≤ k) (ha : x₀ ^ n ≤ a * 2.718 ^ k) (hx : x₀ ≤ x) :
    x ^ n * Real.exp (-(κ * x)) ≤ a := by
  refine (Real.pow_mul_exp_neg_le hx₀ (hk ▸ Nat.cast_le.2 hn) hx).trans ?_
  have ha0 : 0 ≤ a := nonneg_of_mul_nonneg_left ((pow_pos hx₀ n).le.trans ha) (by positivity)
  rw [hk, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact ha.trans (mul_le_mul_of_nonneg_left (Real.pow_le_exp_natCast k) ha0)

/-! ### The density of the cuts -/

/-- The bracket of the two-logarithm influence bound for the cuts `D`, `ρ`, `β`: the excess, the
doublings, the jumps and the seeds, each divided by the number `5 b` of main scales and by `m`. -/
noncomputable def cutDensity (b D ρ β : ℝ) : ℝ :=
  3 / ρ +
    Real.logb 2 (4 * (D + 1)) * (Real.exp ((D + 1) / 10 ^ 4) *
      √((Real.logb 16 (2 * (D + 1) * b ^ 4) + 1) / (5 * b)) + 1 / b ^ 2) +
    (Real.log 3 + (6 * b + 8) * Real.log 16) / (10 * b * D * Real.log β) + √(ρ * β / b) / 2

/-- The definition of `cutDensity`. -/
theorem cutDensity_def (b D ρ β : ℝ) :
    cutDensity b D ρ β = 3 / ρ +
      Real.logb 2 (4 * (D + 1)) * (Real.exp ((D + 1) / 10 ^ 4) *
        √((Real.logb 16 (2 * (D + 1) * b ^ 4) + 1) / (5 * b)) + 1 / b ^ 2) +
      (Real.log 3 + (6 * b + 8) * Real.log 16) / (10 * b * D * Real.log β) + √(ρ * β / b) / 2 :=
  rfl

/-- All parts of the density are nonnegative, so it is at least the part `3 / ρ` of the excess. -/
theorem three_div_le_cutDensity {b D ρ β : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hβ : 1 ≤ β) :
    3 / ρ ≤ cutDensity b D ρ β := by
  have h2 : 0 ≤ Real.logb 2 (4 * (D + 1)) := Real.logb_nonneg one_lt_two (by linarith)
  have hβ' : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  rw [cutDensity_def, add_assoc, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-- The density is nonnegative. -/
theorem cutDensity_nonneg {b D ρ β : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hβ : 1 ≤ β) :
    0 ≤ cutDensity b D ρ β :=
  (div_nonneg zero_le_three hρ).trans (three_div_le_cutDensity hb hD hβ)

/-! ### The parts of the density for `D = 40 ln b`, `ρ = b ^ (3 / 8)`, `β = b ^ (1 / 8)` -/

section Parts

variable {b : ℝ}

/-- The jumps are at most `0.33272 / (ln b) ^ 2`. -/
private theorem jumpPart_le (hb : 26 ≤ Real.log b) (hb0 : 0 < b) :
    (Real.log 3 + (6 * b + 8) * Real.log 16) /
        (10 * b * (40 * Real.log b) * Real.log (b ^ (1 / 8 : ℝ))) ≤
      0.33272 / Real.log b ^ 2 := by
  have hb6 : (10 : ℝ) ^ 6 ≤ b :=
    calc (10 : ℝ) ^ 6 ≤ 2.718 ^ 26 := by norm_num
      _ ≤ Real.exp (26 : ℕ) := Real.pow_le_exp_natCast 26
      _ ≤ b := (Real.le_log_iff_exp_le hb0).1 (by exact_mod_cast hb)
  have h16 : Real.log 16 ≤ 2.7725887232 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hN : Real.log 3 + (6 * b + 8) * Real.log 16 ≤ 16.636 * b := by
    linarith [mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ 6 * b + 8),
      Real.log_three_lt_d9]
  rw [Real.log_rpow hb0]
  generalize Real.log b = x at hb ⊢
  have hx : 0 < x := by linarith
  calc _ ≤ 16.636 * b / (10 * b * (40 * x) * (1 / 8 * x)) := by gcongr
    _ = 0.33272 / x ^ 2 := by
        field_simp
        norm_num

/-- `ln (40 x + 1) ≤ 8 ln 2 + x / 4 - 1` for `x ≥ 26`, since `40 x + 1 ≤ 2 ^ 8 (x / 4)` and
`ln (x / 4) ≤ x / 4 - 1`. -/
private theorem log_forty_mul_add_one_le {x : ℝ} (hx : 26 ≤ x) :
    Real.log (40 * x + 1) ≤ 8 * Real.log 2 + (x / 4 - 1) := by
  have hx4 : 0 < x / 4 := by linarith
  calc Real.log (40 * x + 1) ≤ Real.log (2 ^ 8 * (x / 4)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = 8 * Real.log 2 + Real.log (x / 4) := by
        rw [Real.log_mul (by positivity) hx4.ne', Real.log_pow, Nat.cast_ofNat]
    _ ≤ 8 * Real.log 2 + (x / 4 - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hx4

/-- `log₂ (4 (40 x + 1)) ≤ x` for `x ≥ 26`. -/
private theorem logb_two_le {x : ℝ} (hx : 26 ≤ x) : Real.logb 2 (4 * (40 * x + 1)) ≤ x := by
  have h2 := Real.log_two_gt_d9
  have hD1 := log_forty_mul_add_one_le hx
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hx2 : x * 0.6931471803 ≤ x * Real.log 2 := by gcongr
  rw [Real.logb, div_le_iff₀ (by linarith), Real.log_mul (by norm_num) (by linarith), h4]
  linarith [Real.log_two_lt_d9]

/-- `log₁₆ (2 (40 ln b + 1) b ^ 4) + 1 ≤ 5 ln b` for `ln b ≥ 26`. -/
private theorem logb_sixteen_add_one_le (hb : 26 ≤ Real.log b) (hb0 : 0 < b) :
    Real.logb 16 (2 * (40 * Real.log b + 1) * b ^ 4) + 1 ≤ 5 * Real.log b := by
  have h2 := Real.log_two_gt_d9
  have hD1 := log_forty_mul_add_one_le hb
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hy : Real.log (2 * (40 * Real.log b + 1) * b ^ 4) =
      Real.log 2 + Real.log (40 * Real.log b + 1) + 4 * Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero (by linarith),
      Real.log_pow, Nat.cast_ofNat]
  have hx2 : Real.log b * 0.6931471803 ≤ Real.log b * Real.log 2 := by gcongr
  rw [← le_sub_iff_add_le, Real.logb, div_le_iff₀ (by linarith), hy, h16]
  linarith [Real.log_two_lt_d9]

/-- The two exponentials of the doublings are at most `x e ^ (-11 x / 24) / 4`. -/
private theorem exp_mul_sqrt_add_exp_le {x : ℝ} (hx : 26 ≤ x) :
    Real.exp ((40 * x + 1) / 10 ^ 4) * (√x * Real.exp (-(x / 2))) + Real.exp (-(2 * x)) ≤
      x * Real.exp (-(11 / 24 * x)) / 4 := by
  have h1 : Real.exp ((40 * x + 1) / 10 ^ 4) * Real.exp (-(x / 2)) ≤
      Real.exp (-(11 / 24 * x)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h2 : Real.exp (-(2 * x)) ≤ Real.exp (-(11 / 24 * x)) := Real.exp_le_exp.2 (by linarith)
  have hroot : √x ≤ x / 5 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  generalize Real.exp (-(11 / 24 * x)) = K at h1 h2 ⊢
  have hK : 0 ≤ K := (Real.exp_pos _).le.trans h2
  calc _ = √x * (Real.exp ((40 * x + 1) / 10 ^ 4) * Real.exp (-(x / 2))) +
        Real.exp (-(2 * x)) := by ring
    _ ≤ x / 5 * K + K := by gcongr
    _ ≤ x * K / 4 := by linarith [mul_le_mul_of_nonneg_right hx hK]

/-- The doublings are at most `(ln b) ^ 2 e ^ (-11 ln b / 24) / 4`. -/
private theorem doublingPart_le (hb : 26 ≤ Real.log b) (hb0 : 0 < b) :
    Real.logb 2 (4 * (40 * Real.log b + 1)) * (Real.exp ((40 * Real.log b + 1) / 10 ^ 4) *
        √((Real.logb 16 (2 * (40 * Real.log b + 1) * b ^ 4) + 1) / (5 * b)) + 1 / b ^ 2) ≤
      Real.log b ^ 2 * Real.exp (-(11 / 24 * Real.log b)) / 4 := by
  have hinv : Real.exp (-Real.log b) = b⁻¹ := by rw [Real.exp_neg, Real.exp_log hb0]
  have hsq : 1 / b ^ 2 = Real.exp (-(2 * Real.log b)) := by
    rw [show -(2 * Real.log b) = -Real.log b + -Real.log b by ring, Real.exp_add, hinv, one_div,
      sq, mul_inv]
  have hroot : √((Real.logb 16 (2 * (40 * Real.log b + 1) * b ^ 4) + 1) / (5 * b)) ≤
      √(Real.log b) * Real.exp (-(Real.log b / 2)) := by
    rw [← neg_div, Real.exp_half, hinv, ← Real.sqrt_mul (by linarith), ← div_eq_mul_inv,
      ← mul_div_mul_left (Real.log b) b (by norm_num : (5 : ℝ) ≠ 0)]
    gcongr
    exact logb_sixteen_add_one_le hb hb0
  rw [hsq]
  calc _ ≤ Real.log b * (Real.log b * Real.exp (-(11 / 24 * Real.log b)) / 4) :=
        mul_le_mul (logb_two_le hb) (le_trans (by gcongr) (exp_mul_sqrt_add_exp_le hb))
          (by positivity) (by linarith)
    _ = _ := by ring

/-- `3 / ρ = 3 e ^ (-3 ln b / 8)`. -/
private theorem three_div_rpow_eq (hb0 : 0 < b) :
    3 / b ^ (3 / 8 : ℝ) = 3 * Real.exp (-(3 / 8 * Real.log b)) := by
  rw [Real.rpow_def_of_pos hb0, div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.log b)]

/-- `√(ρ β / b) = e ^ (-ln b / 4)`. -/
private theorem sqrt_rpow_mul_rpow_div_eq (hb0 : 0 < b) :
    √(b ^ (3 / 8 : ℝ) * b ^ (1 / 8 : ℝ) / b) = Real.exp (-(1 / 4 * Real.log b)) := by
  rw [← Real.rpow_add hb0, ← Real.rpow_sub_one hb0.ne', Real.sqrt_eq_rpow,
    ← Real.rpow_mul hb0.le, Real.rpow_def_of_pos hb0]
  congr 1
  ring

/-- **The density of the cuts**: `B (ln b + 5 ln 2) ^ 2 ≤ 5` for `ln b ≥ 26`. Every part of
`B (ln b) ^ 2` except the jumps is a power of `ln b` times a decaying exponential of `ln b`. -/
theorem cutDensity_mul_sq_le (hb : 26 ≤ Real.log b) (hb0 : 0 < b) :
    cutDensity b (40 * Real.log b) (b ^ (3 / 8 : ℝ)) (b ^ (1 / 8 : ℝ)) *
      (Real.log b + 5 * Real.log 2) ^ 2 ≤ 5 := by
  have h2 := doublingPart_le hb hb0
  have h3 := jumpPart_le hb hb0
  rw [cutDensity_def, three_div_rpow_eq hb0, sqrt_rpow_mul_rpow_div_eq hb0]
  generalize Real.logb 2 _ * _ = P at h2 ⊢
  generalize (_ + _ * Real.log 16) / _ = J at h3 ⊢
  generalize Real.log b = x at hb h2 h3 ⊢
  have e1 : x ^ 2 * Real.exp (-(3 / 8 * x)) ≤ 1 / 10 :=
    pow_mul_exp_neg_le_of_eq (x₀ := 24) 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
  have e2 : x ^ 4 * Real.exp (-(11 / 24 * x)) ≤ 6 :=
    pow_mul_exp_neg_le_of_eq (x₀ := 24) 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
  have e3 : x ^ 2 * Real.exp (-(1 / 4 * x)) ≤ 3 / 2 :=
    pow_mul_exp_neg_le_of_eq (x₀ := 24) 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
  rw [le_div_iff₀ (by positivity)] at h3
  have hB : (3 * Real.exp (-(3 / 8 * x)) + P + J + Real.exp (-(1 / 4 * x)) / 2) * x ^ 2 ≤ 3.8 := by
    linarith only [h3, mul_le_mul_of_nonneg_right h2 (sq_nonneg x), e1, e2, e3]
  generalize 3 * Real.exp (-(3 / 8 * x)) + P + J + Real.exp (-(1 / 4 * x)) / 2 = B at hB ⊢
  rcases le_total B 0 with hB0 | hB0
  · exact (mul_nonpos_of_nonpos_of_nonneg hB0 (sq_nonneg _)).trans (by norm_num)
  calc B * (x + 5 * Real.log 2) ^ 2 ≤ B * (1.1334 * x) ^ 2 := by
        gcongr
        linarith [Real.log_two_lt_d9]
    _ = B * x ^ 2 * 1.1334 ^ 2 := by ring
    _ ≤ 3.8 * 1.1334 ^ 2 := by gcongr
    _ ≤ 5 := by norm_num

/-- The cuts are admissible: `1 ≤ D`, `D + 1 ≤ ρ`, `1 < β` and `ρ β ≤ b`. -/
theorem cuts_admissible (hb : 26 ≤ Real.log b) (hb0 : 0 < b) :
    1 ≤ 40 * Real.log b ∧ 40 * Real.log b + 1 ≤ b ^ (3 / 8 : ℝ) ∧ 1 < b ^ (1 / 8 : ℝ) ∧
      b ^ (3 / 8 : ℝ) * b ^ (1 / 8 : ℝ) ≤ b := by
  have hu0 : 0 < b ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hu : 18 ≤ b ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos hb0]
    calc (18 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      _ ≤ Real.exp (3 : ℕ) := Real.pow_le_exp_natCast 3
      _ ≤ Real.exp (Real.log b * (1 / 8)) := Real.exp_le_exp.2 (by push_cast; linarith)
  have hlog : 1 / 8 * Real.log b ≤ b ^ (1 / 8 : ℝ) - 1 :=
    (Real.log_rpow hb0 _).symm.trans_le (Real.log_le_sub_one_of_pos hu0)
  have hb1 : 1 ≤ b := (Real.log_nonneg_iff hb0).1 (by linarith)
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · calc 40 * Real.log b + 1 ≤ 18 ^ 2 * b ^ (1 / 8 : ℝ) := by linarith
      _ ≤ (b ^ (1 / 8 : ℝ)) ^ 2 * b ^ (1 / 8 : ℝ) := by gcongr
      _ = b ^ (3 / 8 : ℝ) := by
          rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
          norm_num
  · rw [← Real.rpow_add hb0]
    exact (Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)).trans_eq (Real.rpow_one b)

end Parts

/-! ### The influence bound -/

section Conclusion

variable {m : ℕ} {I : ℝ}

/-- From `I ^ 2 ≤ 73500 m B / b` to `I ≤ 3000 √(m / ln m) / ln ln m`, for `B ≥ 0` with
`B (ln b + 5 ln 2) ^ 2 ≤ 5`, `b = ⌊log_{2 ^ 32} m⌋` and `ln ln m ≥ 9`. -/
private theorem le_mul_sqrt_div_of_sq_le (hm : 9 ≤ Real.log (Real.log m)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : B * (Real.log (Nat.log (2 ^ 32) m) + 5 * Real.log 2) ^ 2 ≤ 5)
    (h : I ^ 2 ≤ 73500 * m * B / Nat.log (2 ^ 32) m) :
    I ≤ 3000 * √(m / Real.log m) / Real.log (Real.log m) := by
  have hb8 := two_pow_eight_le_natLog hm
  have hb : (0 : ℝ) < Nat.log (2 ^ 32) m := Nat.cast_pos.2 (Nat.one_le_two_pow.trans hb8)
  have hT := log_log_le_log_natLog_add ((by norm_num : 3 ≤ 2 ^ 8).trans hb8)
  have hlog := log_le_mul_natLog hb8
  have hl : 0 < Real.log m := (Real.log_natCast_nonneg m).lt_of_ne' fun h0 => by
    rw [h0, Real.log_zero] at hm
    norm_num at hm
  have hL : 0 < Real.log (Real.log m) := by linarith
  generalize (Nat.log (2 ^ 32) m : ℝ) = b at *
  generalize Real.log (Real.log m) = L at hT hL ⊢
  generalize Real.log m = l at hlog hl ⊢
  have hA : l * L ^ 2 * B ≤ 22.268 * b * 5 :=
    calc l * L ^ 2 * B ≤ 22.268 * b * (Real.log b + 5 * Real.log 2) ^ 2 * B := by gcongr
      _ = 22.268 * b * (B * (Real.log b + 5 * Real.log 2) ^ 2) := by ring
      _ ≤ 22.268 * b * 5 := by gcongr
  have hsq : (I * L) ^ 2 ≤ (3000 * √(m / l)) ^ 2 :=
    calc (I * L) ^ 2 = I ^ 2 * L ^ 2 := mul_pow _ _ _
      _ ≤ 73500 * m * B / b * L ^ 2 := by gcongr
      _ = 73500 * m / (b * l) * (l * L ^ 2 * B) := by field_simp
      _ ≤ 73500 * m / (b * l) * (22.268 * b * 5) := by gcongr
      _ = 73500 * 22.268 * 5 * (m / l) := by field_simp
      _ ≤ 3000 ^ 2 * (m / l) := by gcongr; norm_num
      _ = (3000 * √(m / l)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [le_div_iff₀ hL]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- **The choice of the cuts.** If `I ^ 2 ≤ 73500 m B / b` for all admissible cuts and
`ln ln m ≥ 30`, then `I ≤ 3000 √(m / ln m) / ln ln m`. -/
theorem le_of_forall_cuts (hm : 30 ≤ Real.log (Real.log m))
    (h : ∀ D ρ β : ℝ, 1 ≤ D → D + 1 ≤ ρ → 1 < β → ρ * β ≤ Nat.log (2 ^ 32) m →
      I ^ 2 ≤ 73500 * m * cutDensity (Nat.log (2 ^ 32) m) D ρ β / Nat.log (2 ^ 32) m) :
    I ≤ 3000 * √(m / Real.log m) / Real.log (Real.log m) := by
  have hm9 : 9 ≤ Real.log (Real.log m) := by linarith
  have hb8 := two_pow_eight_le_natLog hm9
  have hb0 : (0 : ℝ) < Nat.log (2 ^ 32) m := Nat.cast_pos.2 (Nat.one_le_two_pow.trans hb8)
  have hx : 26 ≤ Real.log (Nat.log (2 ^ 32) m) := by
    linarith [log_log_le_log_natLog_add ((by norm_num : 3 ≤ 2 ^ 8).trans hb8), Real.log_two_lt_d9]
  obtain ⟨h1, h2, h3, h4⟩ := cuts_admissible hx hb0
  exact le_mul_sqrt_div_of_sq_le hm9
    (cutDensity_nonneg hb0.le (zero_le_one.trans h1) (by positivity) h3.le)
    (cutDensity_mul_sq_le hx hb0) (h _ _ _ h1 h2 h3 h4)

end Conclusion

end Percolation
