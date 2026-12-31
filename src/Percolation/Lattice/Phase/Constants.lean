/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

/-!
# Constants of the finite-scale alternative and of the phase test

Outline: `GUIDE.md` §12.15.

All constants are computable functions of the dimension `d`, built from sums, products and powers of
natural numbers. They are not sharp, and they are too large to be evaluated: proofs use the
inequalities of this file, never the values.

* `Lattice.flatExp`, `Lattice.flatBase`, `Lattice.flatStart`: the relative variance
  `2 ^ (-flatExp d)`, the parameter `K` of the growth factor `1 + 1 / K`, and the first scale of
  the choice of a flat scale.
* `Lattice.armExp` (`A`), `Lattice.biasExp` (`a`), `Lattice.valueExp` (`b`), `Lattice.armConst`
  (`C`): the constants of the alternative `n t ^ A ≤ C` or `p ^ a t ^ b ≤ C τ`.
* `Lattice.phaseLength` (`m`), `Lattice.phaseScale` (`C₀`), `Lattice.phaseConst` (`1 / c`): the
  constants of the phase test.
-/

@[expose] public section

namespace Percolation.Lattice

/-- The number `d 2 ^ d` of the quarter-faces of a cube. -/
def faceCount (d : ℕ) : ℕ := d * 2 ^ d

/-- The relative variance of the number of long arms at a flat scale is at most
`2 ^ (-flatExp d)`. -/
def flatExp (d : ℕ) : ℕ := 4 * d + 6 * (d + 16) * faceCount d

/-- At a flat scale the squares of the one-arm probabilities grow by a factor at most
`1 + 1 / flatBase d` from one dyadic scale to the next smaller one. -/
def flatBase (d : ℕ) : ℕ := 2 ^ (flatExp d + d + 7)

/-- The smallest dyadic scale at which a flat scale is looked for. -/
def flatStart (d : ℕ) : ℕ := 2 * (flatExp d + d + 9)

/-- The exponent `A` in the bound `n ≤ C t ^ (-A)`. -/
def armExp (d : ℕ) : ℕ := 4 * flatBase d

/-- The exponent `a` in the bound `τ ≥ p ^ a t ^ b / C`. -/
def biasExp (d : ℕ) : ℕ := d ^ 2

/-- The exponent `b` in the bound `τ ≥ p ^ a t ^ b / C`. -/
def valueExp (d : ℕ) : ℕ := armExp d * (2 * d ^ 2 * (d + 1))

/-- The constant `C` of the finite-scale alternative. -/
def armConst (d : ℕ) : ℕ :=
  (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d * (4 ^ (flatStart d + 1)) ^ (2 * d ^ 2 * (d + 1))

/-- The number `m` of the steps of the chain in the phase test. -/
def phaseLength (d : ℕ) : ℕ := valueExp d + 1

/-- The constant `C₀` in the scale `w` of the phase test. -/
def phaseScale (d : ℕ) : ℕ := 2 * (3 + phaseLength d * armConst d)

/-- The constant `1 / c` in the inequalities of the phase test. -/
def phaseConst (d : ℕ) : ℕ :=
  2 * 3 ^ d * (1 + phaseLength d * armConst d) ^ (2 * d ^ 2) * armConst d

/-! ### Numerical inequalities -/

variable (d : ℕ)

/-- The spacing `2 ^ (d + 5)` is at least four times the number `d + 5` of the steps between two
blocks. -/
theorem four_mul_add_five_le : 4 * (d + 5) ≤ 2 ^ (d + 5) := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have h4 : 4 ≤ 2 ^ (n + 5) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ]
    omega

/-- The spacing `2 ^ (d + 3)` is at least `d + 5` in `ℕ`. -/
private theorem nat_add_five_le_two_pow (d : ℕ) : d + 5 ≤ 2 ^ (d + 3) := by
  have h := four_mul_add_five_le d
  have h2 : 2 ^ (d + 5) = 2 ^ (d + 3) * 4 := by
    rw [show d + 5 = (d + 3) + 2 by omega, pow_add (2 : ℕ) (d + 3) 2]; norm_num
  omega

/-- The `d + 5` steps between two blocks fail with probability at most `1 / 6400`. -/
theorem add_five_mul_half_pow_le : ((d : ℝ) + 5) * (1 / 2) ^ (d + 16) ≤ 1 / 6400 := by
  have hN : (d : ℝ) + 5 ≤ 2 ^ (d + 3) := by exact_mod_cast nat_add_five_le_two_pow d
  have hX : (0 : ℝ) < 2 ^ (d + 3) := by positivity
  have h2 : ((1 : ℝ) / 2) ^ (d + 16) = 1 / (2 ^ (d + 3) * 8192) := by
    rw [div_pow, one_pow, show d + 16 = (d + 3) + 13 by omega, pow_add (2 : ℝ) (d + 3) 13]
    norm_num
  rw [h2, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The number of quarter-faces is at most `4 ^ d`. -/
private theorem faceCount_le_four_pow (d : ℕ) : faceCount d ≤ 2 ^ d * 2 ^ d := by
  unfold faceCount
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

/-- The real inequality behind `faceCount_mul_sqrt_le`, for any count `M`. -/
private theorem faceCount_key (d M : ℕ) (hM : (M : ℝ) ≤ 2 ^ d * 2 ^ d) :
    (M : ℝ) * (1 / 2) ^ (2 * d + 3 * (d + 16) * M) ≤ (1 / 2) ^ (3 * (d + 16) * M) := by
  have ht : ((1 : ℝ) / 2) ^ (2 * d) = (1 / 2) ^ d * (1 / 2) ^ d := by
    rw [two_mul, pow_add]
  have hst : ((1 : ℝ) / 2) ^ d * 2 ^ d = 1 := by
    rw [← mul_pow]; norm_num
  have h1 : (M : ℝ) * (1 / 2) ^ (2 * d) ≤ 1 := by
    rw [ht]
    calc (M : ℝ) * ((1 / 2) ^ d * (1 / 2) ^ d)
        ≤ (2 ^ d * 2 ^ d) * ((1 / 2) ^ d * (1 / 2) ^ d) :=
          mul_le_mul_of_nonneg_right hM (by positivity)
      _ = ((1 / 2) ^ d * 2 ^ d) * ((1 / 2) ^ d * 2 ^ d) := by ring
      _ = 1 := by rw [hst]; norm_num
  calc (M : ℝ) * (1 / 2) ^ (2 * d + 3 * (d + 16) * M)
      = ((M : ℝ) * (1 / 2) ^ (2 * d)) * (1 / 2) ^ (3 * (d + 16) * M) := by
        rw [pow_add]; ring
    _ ≤ 1 * (1 / 2) ^ (3 * (d + 16) * M) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 / 2) ^ (3 * (d + 16) * M) := one_mul _

/-- The relative variance `2 ^ (-flatExp d)` is small enough for the quarter-faces. -/
theorem faceCount_mul_sqrt_le : (faceCount d : ℝ) * √((1 / 2) ^ flatExp d) ≤
    (((1 / 2) ^ (d + 16)) ^ 3) ^ faceCount d := by
  have hsqrt : √((1 / 2 : ℝ) ^ flatExp d) = (1 / 2) ^ (2 * d + 3 * (d + 16) * faceCount d) := by
    rw [show flatExp d = 2 * (2 * d + 3 * (d + 16) * faceCount d) by unfold flatExp; ring,
      pow_mul', Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)]
  have hR : (((1 / 2 : ℝ) ^ (d + 16)) ^ 3) ^ faceCount d =
      (1 / 2) ^ (3 * (d + 16) * faceCount d) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [hsqrt, hR]
  exact faceCount_key d _ (by exact_mod_cast faceCount_le_four_pow d)

/-- The growth factor base `flatBase d` is positive as a real number. -/
private theorem flatBase_pos_real (d : ℕ) : (0 : ℝ) < flatBase d := by
  unfold flatBase; positivity

/-- The exponent `A` is positive. -/
theorem armExp_pos : 0 < armExp d := by
  unfold armExp flatBase; positivity

/-- `flatBase d` is at least `4`. -/
private theorem four_le_flatBase (d : ℕ) : 4 ≤ flatBase d := by
  unfold flatBase
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (flatExp d + d + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `flatBase d` is at least `4` as a real number. -/
private theorem four_le_flatBase_real (d : ℕ) : (4 : ℝ) ≤ flatBase d := by
  exact_mod_cast four_le_flatBase d

/-- `1 / flatBase d` is at most `1 / 4`. -/
private theorem one_div_flatBase_le (d : ℕ) : 1 / (flatBase d : ℝ) ≤ 1 / 4 :=
  one_div_le_one_div_of_le (by norm_num) (four_le_flatBase_real d)

/-- The growth factor `1 + 1 / flatBase d` is larger than `1`. -/
theorem one_lt_one_add_div_flatBase : (1 : ℝ) < 1 + 1 / flatBase d := by
  have := one_div_pos.mpr (flatBase_pos_real d)
  linarith

/-- The square of the growth factor is at most `2`. -/
theorem one_add_div_flatBase_sq_le : (1 + 1 / flatBase d : ℝ) ^ 2 ≤ 2 := by
  have h1 := one_div_flatBase_le d
  have h0 : (0 : ℝ) < 1 / flatBase d := one_div_pos.mpr (flatBase_pos_real d)
  nlinarith

/-- The growth factor to the power `2 flatBase d` is at least `4`. -/
theorem four_le_one_add_div_flatBase_pow : (4 : ℝ) ≤ (1 + 1 / flatBase d) ^ (2 * flatBase d) := by
  have hK := flatBase_pos_real d
  have hb : 1 + (flatBase d : ℝ) * (1 / flatBase d) ≤ (1 + 1 / flatBase d) ^ flatBase d :=
    one_add_mul_le_pow (by have := one_div_pos.mpr hK; linarith) (flatBase d)
  rw [mul_one_div_cancel hK.ne'] at hb
  rw [pow_mul']
  nlinarith [hb]

/-- Bernoulli's inequality gives `(1 + u) ^ n ≤ (1 + ε) (1 - u)` when `(n + 1)(1 + ε) u`
is at most `ε`, so that `(1 + u) ^ n / (2 - (1 + u)) ≤ 1 + ε`. -/
private theorem one_add_pow_div_le {u ε : ℝ} (n : ℕ) (hu : 0 ≤ u) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hkey : ((n : ℝ) + 1) * (1 + ε) * u ≤ ε) :
    (1 + u) ^ n / (2 - (1 + u)) ≤ 1 + ε := by
  have hv : ((n : ℝ) + 1) * u ≤ (n + 1) * (1 + ε) * u := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  have hb : 1 - n * u ≤ (1 - u) ^ n := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) n
  rw [div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 1 - n * u by linarith)
  calc (1 + u) ^ n * (1 - n * u) ≤ (1 + u) ^ n * (1 - u) ^ n := by gcongr
    _ = ((1 + u) * (1 - u)) ^ n := (mul_pow _ _ _).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by linarith [sq_nonneg u])
    _ ≤ (1 + ε) * (1 - (n + 1) * u) := by linarith
    _ ≤ (1 + ε) * (1 - (n + 1) * u + n * u * u) := by
        gcongr
        exact le_add_of_nonneg_right (mul_nonneg hnu hu)
    _ = (1 + ε) * (2 - (1 + u)) * (1 - n * u) := by ring

/-- `flatBase d` times `(1 / 2) ^ flatExp d` is `2 ^ (d + 7)`. -/
private theorem flatBase_mul_half_pow (d : ℕ) :
    (flatBase d : ℝ) * (1 / 2) ^ flatExp d = 2 ^ (d + 7) := by
  have h2 : (2 : ℝ) ^ flatExp d * (1 / 2) ^ flatExp d = 1 := by
    rw [← mul_pow]; norm_num
  have hK : (flatBase d : ℝ) = 2 ^ (flatExp d + d + 7) := by
    unfold flatBase; norm_num
  rw [hK, show flatExp d + d + 7 = (d + 7) + flatExp d by omega,
    pow_add (2 : ℝ) (d + 7) (flatExp d), mul_assoc, h2, mul_one]

/-- The growth over `d + 8` dyadic scales, with the factor `1 / (2 - θ)` of the geometric sum. -/
theorem one_add_div_flatBase_pow_div_le :
    (1 + 1 / flatBase d : ℝ) ^ (d + 5 + 3) / (2 - (1 + 1 / flatBase d)) ≤
      1 + (1 / 2) ^ flatExp d / 4 := by
  have hK := flatBase_pos_real d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx1 : (1 / 2 : ℝ) ^ flatExp d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hKx := flatBase_mul_half_pow d
  have h2d : (4 : ℝ) * (d + 5) ≤ 2 ^ (d + 5) := by exact_mod_cast four_mul_add_five_le d
  have h27 : (2 : ℝ) ^ (d + 7) = 4 * 2 ^ (d + 5) := by
    rw [show d + 7 = (d + 5) + 2 by omega, pow_add (2 : ℝ) (d + 5) 2]; ring
  have hdx : ((d : ℝ) + 9) * (1 / 2) ^ flatExp d ≤ (d : ℝ) + 9 :=
    mul_le_of_le_one_right (by positivity) hx1
  have hkey : (((d + 5 + 3 : ℕ) : ℝ) + 1) * (1 + (1 / 2) ^ flatExp d / 4) * (1 / (flatBase d : ℝ))
      ≤ (1 / 2) ^ flatExp d / 4 := by
    rw [mul_one_div, div_le_iff₀ hK]
    push_cast
    nlinarith
  exact one_add_pow_div_le (d + 5 + 3) (by positivity) (by positivity)
    (by linarith) hkey

/-- The bound of the powers of `θ ≤ 2` with `θ ^ 2 ≤ 2`, at the exponent
`2 (e + d + 9) + k`. -/
private theorem ten_mul_pow_aux (e d k : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ2 : θ ^ 2 ≤ 2)
    (hθ : θ ≤ 2) :
    10 * 2 ^ e * 2 ^ (d + 5) * θ ^ (2 * (e + d + 9) + k) ≤ 2 ^ (2 * (e + d + 9) + k) := by
  have hpow : θ ^ (2 * (e + d + 9) + k) ≤ 2 ^ (e + d + 9) * 2 ^ k := by
    rw [pow_add θ (2 * (e + d + 9)) k, pow_mul θ 2 (e + d + 9)]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg θ) hθ2 _) (pow_le_pow_left₀ hθ0 hθ k)
      (pow_nonneg hθ0 k) (by positivity)
  have h16 : (10 : ℝ) * 2 ^ e * 2 ^ (d + 5) ≤ 2 ^ (e + d + 9) := by
    have hp : (0 : ℝ) ≤ 2 ^ e * 2 ^ (d + 5) := by positivity
    have h : (2 : ℝ) ^ (e + d + 9) = 16 * (2 ^ e * 2 ^ (d + 5)) := by ring
    rw [h]
    nlinarith
  have hsplit : (2 : ℝ) ^ (2 * (e + d + 9) + k) = 2 ^ (e + d + 9) * 2 ^ (e + d + 9) * 2 ^ k := by
    rw [pow_add (2 : ℝ) (2 * (e + d + 9)) k, two_mul, pow_add (2 : ℝ) (e + d + 9) (e + d + 9)]
  rw [hsplit]
  calc 10 * 2 ^ e * 2 ^ (d + 5) * θ ^ (2 * (e + d + 9) + k)
      ≤ 10 * 2 ^ e * 2 ^ (d + 5) * (2 ^ (e + d + 9) * 2 ^ k) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((10 : ℝ) * 2 ^ e * 2 ^ (d + 5)) * 2 ^ (e + d + 9) * 2 ^ k := by ring
    _ ≤ 2 ^ (e + d + 9) * 2 ^ (e + d + 9) * 2 ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 (by positivity))
          (by positivity)

/-- From the scale `flatStart d` on the number of starting points beats the decay of the one-arm
probability. -/
theorem ten_mul_pow_le {L : ℕ} (hL : flatStart d ≤ L) :
    10 * 2 ^ flatExp d * 2 ^ (d + 5) * (1 + 1 / flatBase d : ℝ) ^ L ≤ 2 ^ L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  have hu := one_div_flatBase_le d
  unfold flatStart
  exact ten_mul_pow_aux (flatExp d) d k (1 + 1 / flatBase d) (by positivity)
    (one_add_div_flatBase_sq_le d) (by linarith)

/-- The constant of the alternative is positive. -/
theorem one_le_armConst : 1 ≤ armConst d := by
  have : 0 < armConst d := by unfold armConst; positivity
  omega

/-- The constant of the alternative is at least the bound for the scale. -/
theorem four_pow_flatStart_le_armConst (hd : 0 < d) : 4 ^ (flatStart d + 1) ≤ armConst d := by
  have hE : 0 < 2 * d ^ 2 * (d + 1) :=
    Nat.mul_pos (Nat.mul_pos two_pos (pow_pos hd 2)) (Nat.succ_pos d)
  unfold armConst
  calc 4 ^ (flatStart d + 1) ≤ (4 ^ (flatStart d + 1)) ^ (2 * d ^ 2 * (d + 1)) :=
        Nat.le_self_pow hE.ne' _
    _ ≤ (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d * (4 ^ (flatStart d + 1)) ^ (2 * d ^ 2 * (d + 1)) :=
        Nat.le_mul_of_pos_left _ (by positivity)

end Percolation.Lattice
