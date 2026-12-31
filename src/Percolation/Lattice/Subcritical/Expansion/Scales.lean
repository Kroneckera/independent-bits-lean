/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.TiltedEquation

/-!
# Scales for the uniform Ornstein–Zernike estimates

Outline: `GUIDE.md` §12.14a. The local estimates use inverse powers of the renewal scale.
The global scale also absorbs the dimensional cost of changing coordinates.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Quantitative scale constants -/

/-- The dimension exponent `C_d` in the quantitative Ornstein–Zernike scale
`exp (B ^ C_d)`. -/
def expansionExponent (d : ℕ) : ℕ :=
  cutExponent d + 10 * d + 30

/-- Unfolding of `Lattice.expansionExponent`. -/
theorem expansionExponent_def (d : ℕ) :
    expansionExponent d = cutExponent d + 10 * d + 30 :=
  rfl

/-- The full subcritical scale `2 + 1 / p + 1 / (1 - p) + 1 / λ(p)`. -/
noncomputable def fullSubcriticalScale (d : ℕ) (p : unitInterval) : ℝ :=
  2 + 1 / p + 1 / (1 - p) + 1 / invCorrLength d p

/-- Unfolding of `Lattice.fullSubcriticalScale`. -/
theorem fullSubcriticalScale_def (d : ℕ) (p : unitInterval) :
    fullSubcriticalScale d p = 2 + 1 / p + 1 / (1 - p) + 1 / invCorrLength d p :=
  rfl

/-- `subcriticalScale d p ≤ fullSubcriticalScale d p`. -/
theorem subcriticalScale_le_fullSubcriticalScale (d : ℕ) (p : unitInterval) :
    subcriticalScale d p ≤ fullSubcriticalScale d p := by
  have hq : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  rw [subcriticalScale, fullSubcriticalScale]
  linarith [one_div_nonneg.2 hq]

/-- Below criticality, `fullSubcriticalScale d p ≤ 2 * subcriticalScale d p`, since
`1 / (1 - p) ≤ subcriticalScale d p`. -/
theorem fullSubcriticalScale_le_two_mul_subcriticalScale {p : unitInterval}
    (hl : 0 < invCorrLength d p) :
    fullSubcriticalScale d p ≤ 2 * subcriticalScale d p := by
  have h1 := one_div_subcriticalScale_le_one_sub hl
  have hB : 0 < subcriticalScale d p := subcriticalScale_pos d p
  have hq : (0 : ℝ) < 1 - p := (one_div_pos.2 hB).trans_le h1
  have h2 : 1 / (1 - p : ℝ) ≤ subcriticalScale d p := (one_div_le hq hB).2 h1
  rw [fullSubcriticalScale]
  rw [subcriticalScale] at h2 ⊢
  linarith

/-- The quantitative scale `exp (B ^ expansionExponent d)` for the all-direction expansion. -/
noncomputable def expansionScale (d : ℕ) (p : unitInterval) : ℝ :=
  Real.exp (subcriticalScale d p ^ expansionExponent d)

/-- Unfolding of `Lattice.expansionScale`. -/
theorem expansionScale_def (d : ℕ) (p : unitInterval) :
    expansionScale d p = Real.exp (subcriticalScale d p ^ expansionExponent d) :=
  rfl

/-- The expansion scale is at least one. -/
theorem one_le_expansionScale (d : ℕ) (p : unitInterval) : 1 ≤ expansionScale d p :=
  Real.one_le_exp (pow_nonneg (subcriticalScale_pos d p).le _)

/-- The expansion scale is bounded by the same exponential in `fullSubcriticalScale d p`. -/
theorem expansionScale_le_exp_fullSubcriticalScale (d : ℕ) (p : unitInterval) :
    expansionScale d p ≤ Real.exp (fullSubcriticalScale d p ^ expansionExponent d) := by
  rw [expansionScale]
  exact Real.exp_le_exp.2 (pow_le_pow_left₀ (subcriticalScale_pos d p).le
    (subcriticalScale_le_fullSubcriticalScale d p) _)

end Percolation.Lattice

namespace Percolation.Expansion

open Percolation.Lattice

/-- The exponent `1000 * (m + 2) ^ 3` of `cutLength (m + 1) p` in the uniform local-patch scale. -/
def patchExponent (m : ℕ) : ℕ :=
  1000 * (m + 2) ^ 3

/-- The degree of the local error scale as a power of the renewal scale. -/
theorem patchExponent_def (m : ℕ) : patchExponent m = 1000 * (m + 2) ^ 3 := rfl

/-- The uniform quantitative scale `cutLength (m + 1) p ^ patchExponent m` for all local patches
on `‖s₀‖ ≤ 3`. -/
noncomputable def patchScale (m : ℕ) (p : unitInterval) : ℝ :=
  cutLength (m + 1) p ^ patchExponent m

/-- The defining power of the renewal scale. -/
theorem patchScale_def (m : ℕ) (p : unitInterval) :
    patchScale m p = cutLength (m + 1) p ^ patchExponent m := rfl

/-- The local scale bounds one. -/
theorem one_le_patchScale (m : ℕ) (p : unitInterval) : 1 ≤ patchScale m p :=
  one_le_pow₀ (Real.one_le_exp (pow_nonneg (subcriticalScale_pos (m + 1) p).le _))

/-- The local scale is strictly positive. -/
theorem patchScale_pos (m : ℕ) (p : unitInterval) : 0 < patchScale m p :=
  zero_lt_one.trans_le (one_le_patchScale m p)

/-- The local error bound, including the cost of chart changes, fits the global scale. -/
theorem mul_patchScale_le_expansionScale {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) :
    (10 ^ 6 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 6 * patchScale m p ≤ expansionScale (m + 1) p := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  set B := subcriticalScale (m + 1) p
  set d := m + 1
  have hB0 : 0 < B := by linarith
  have hcut : (1 : ℝ) ≤ B ^ cutExponent d := one_le_pow₀ (by linarith)
  have hpoly : (10 ^ 6 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 6 ≤ Real.exp (B ^ cutExponent d) := by
    have hm1 : (m + 2 : ℕ) ≤ 3 ^ (m + 2) := by
      have := Nat.lt_pow_self (a := 3) (by omega) (n := m + 2)
      omega
    have hm6 : ((m + 2 : ℕ) : ℝ) ^ 6 ≤ (3 : ℝ) ^ (6 * (m + 2)) := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm1) 6
    have h10 : (10 ^ 6 : ℝ) ≤ (3 : ℝ) ^ 13 := by norm_num
    have hpow : (10 ^ 6 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 6 ≤ Real.exp (3 ^ (6 * m + 25)) := by
      calc (10 ^ 6 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 6
          ≤ (3 : ℝ) ^ 13 * (3 : ℝ) ^ (6 * (m + 2)) :=
            mul_le_mul h10 hm6 (by positivity) (by positivity)
        _ = (3 : ℝ) ^ (6 * m + 25) := by rw [← pow_add]; congr 1; ring
        _ ≤ Real.exp ((3 : ℝ) ^ (6 * m + 25)) := by
            linarith [Real.add_one_le_exp ((3 : ℝ) ^ (6 * m + 25))]
    refine hpow.trans (Real.exp_le_exp.2 ?_)
    have hexp : 6 * m + 25 ≤ cutExponent d := by
      have hd : d = m + 1 := rfl
      rw [cutExponent_def, hd]
      nlinarith
    calc (3 : ℝ) ^ (6 * m + 25) ≤ B ^ (6 * m + 25) :=
          pow_le_pow_left₀ (by norm_num) hB3 _
      _ ≤ B ^ cutExponent d := pow_le_pow_right₀ (by linarith) hexp
  have hE : (patchExponent m + 1 : ℝ) ≤ B ^ (10 * d + 30) := by
    have h3 : patchExponent m + 1 ≤ 3 ^ (10 * d + 30) := by
      rw [patchExponent]
      have h1 : (m + 2) ≤ 3 ^ (m + 2) := by
        have := Nat.lt_pow_self (a := 3) (by omega) (n := m + 2)
        omega
      have h2 : (m + 2) ^ 3 ≤ 3 ^ (3 * (m + 2)) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left h1 3
      have h3' : 1001 ≤ 3 ^ 7 := by norm_num
      have h4 : 1000 * (m + 2) ^ 3 + 1 ≤ 1001 * (m + 2) ^ 3 := by
        have : 1 ≤ (m + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
      calc 1000 * (m + 2) ^ 3 + 1 ≤ 1001 * (m + 2) ^ 3 := h4
        _ ≤ 3 ^ 7 * 3 ^ (3 * (m + 2)) := Nat.mul_le_mul h3' h2
        _ = 3 ^ (3 * m + 13) := by rw [← pow_add]; congr 1; ring
        _ ≤ 3 ^ (10 * d + 30) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (patchExponent m + 1 : ℝ) = ((patchExponent m + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((3 ^ (10 * d + 30) : ℕ) : ℝ) := by exact_mod_cast h3
      _ = (3 : ℝ) ^ (10 * d + 30) := by push_cast; rfl
      _ ≤ B ^ (10 * d + 30) := pow_le_pow_left₀ (by norm_num) hB3 _
  rw [patchScale, cutLength_def, ← Real.exp_natCast_mul, expansionScale_def, expansionExponent_def]
  calc (10 ^ 6 : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 6 * Real.exp (patchExponent m * B ^ cutExponent d)
      ≤ Real.exp (B ^ cutExponent d) * Real.exp (patchExponent m * B ^ cutExponent d) := by gcongr
    _ = Real.exp ((patchExponent m + 1 : ℝ) * B ^ cutExponent d) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (B ^ (10 * d + 30) * B ^ cutExponent d) := by gcongr
    _ = Real.exp (B ^ (cutExponent d + 10 * d + 30)) := by
        rw [← pow_add, add_comm (10 * d + 30), add_assoc]

section ScaleHelpers

variable {m : ℕ} {p : unitInterval}

/-- `6 * (m + 1) + 19 ≤ cutExponent (m + 1)` for all `m`. -/
theorem six_mul_add_le_cutExponent (m : ℕ) : 6 * (m + 1) + 19 ≤ cutExponent (m + 1) := by
  rw [cutExponent_def]
  nlinarith

/-- For any subcritical bias, `100 ≤ cutLength (m + 1) p`. -/
theorem one_hundred_le_cutLength (hl : 0 < invCorrLength (m + 1) p) :
    (100 : ℝ) ≤ cutLength (m + 1) p := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  have hexp : 5 ≤ cutExponent (m + 1) := by
    have := six_mul_add_le_cutExponent m; omega
  have hpow : (100 : ℝ) ≤ subcriticalScale (m + 1) p ^ cutExponent (m + 1) := by
    calc (100 : ℝ) ≤ (3 : ℝ) ^ 5 := by norm_num
      _ ≤ subcriticalScale (m + 1) p ^ 5 := pow_le_pow_left₀ (by norm_num) hB3 5
      _ ≤ subcriticalScale (m + 1) p ^ cutExponent (m + 1) :=
        pow_le_pow_right₀ (by linarith) hexp
  rw [cutLength_def]
  linarith [Real.add_one_le_exp (subcriticalScale (m + 1) p ^ cutExponent (m + 1))]

/-- `((m + 1 : ℕ) : ℝ) ^ 6 ≤ cutLength (m + 1) p`. -/
theorem dim_pow_six_le_cutLength (hl : 0 < invCorrLength (m + 1) p) :
    ((m + 1 : ℕ) : ℝ) ^ 6 ≤ cutLength (m + 1) p := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  have hm : m + 1 ≤ 3 ^ (m + 1) := (Nat.lt_pow_self (a := 3) (by omega)).le
  have hpow : ((m + 1 : ℕ) : ℝ) ^ 6 ≤ subcriticalScale (m + 1) p ^ cutExponent (m + 1) := by
    calc ((m + 1 : ℕ) : ℝ) ^ 6
        ≤ ((3 ^ (m + 1) : ℕ) : ℝ) ^ 6 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 6
      _ = (3 : ℝ) ^ (6 * (m + 1)) := by push_cast; rw [← pow_mul, mul_comm]
      _ ≤ subcriticalScale (m + 1) p ^ (6 * (m + 1)) := pow_le_pow_left₀ (by norm_num) hB3 _
      _ ≤ subcriticalScale (m + 1) p ^ cutExponent (m + 1) :=
        pow_le_pow_right₀ (by linarith) (by have := six_mul_add_le_cutExponent m; omega)
  rw [cutLength_def]
  linarith [Real.add_one_le_exp (subcriticalScale (m + 1) p ^ cutExponent (m + 1))]

/-- `subcriticalScale (m + 1) p ^ (6 * (m + 1) + 3) ≤ cutLength (m + 1) p`. -/
theorem subcriticalScale_pow_le_cutLength (hl : 0 < invCorrLength (m + 1) p) :
    subcriticalScale (m + 1) p ^ (6 * (m + 1) + 3) ≤ cutLength (m + 1) p := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  have hexp : 6 * (m + 1) + 3 ≤ cutExponent (m + 1) := by
    have := six_mul_add_le_cutExponent m; omega
  have hpow : subcriticalScale (m + 1) p ^ (6 * (m + 1) + 3) ≤
      subcriticalScale (m + 1) p ^ cutExponent (m + 1) :=
    pow_le_pow_right₀ (by linarith) hexp
  rw [cutLength_def]
  linarith [Real.add_one_le_exp (subcriticalScale (m + 1) p ^ cutExponent (m + 1))]

/-- `stepLength (m + 1) p ≤ cutLength (m + 1) p ^ 2`. -/
theorem stepLength_le_cutLength_sq (hl : 0 < invCorrLength (m + 1) p) :
    stepLength (m + 1) p ≤ cutLength (m + 1) p ^ 2 := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  have h1 : subcriticalScale (m + 1) p ^ (2 * (m + 1)) ≤ cutLength (m + 1) p :=
    (pow_le_pow_right₀ (by linarith) (by omega : 2 * (m + 1) ≤ 6 * (m + 1) + 3)).trans
      (subcriticalScale_pow_le_cutLength hl)
  rw [stepLength, sq]
  exact mul_le_mul_of_nonneg_right h1 (cutLength_pos (m + 1) p).le

/-- `((p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1)))⁻¹ ≤ cutLength (m + 1) p`. -/
theorem inv_p_one_sub_le_cutLength (hl : 0 < invCorrLength (m + 1) p) :
    ((p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1)))⁻¹ ≤ cutLength (m + 1) p := by
  have hp0 : (0 : ℝ) < p := pos_of_invCorrLength_pos hl
  have hp1 : (0 : ℝ) < 1 - p := sub_pos.2 (lt_one_of_invCorrLength_pos hl)
  have hB0 : 0 < subcriticalScale (m + 1) p := subcriticalScale_pos (m + 1) p
  have h1 : (p : ℝ)⁻¹ ≤ subcriticalScale (m + 1) p := by
    have h := one_div_subcriticalScale_le (m + 1) hp0
    rw [one_div] at h
    exact inv_le_of_inv_le₀ hB0 h
  have h2 : (1 - (p : ℝ))⁻¹ ≤ subcriticalScale (m + 1) p := by
    have h := one_div_subcriticalScale_le_one_sub hl
    rw [one_div] at h
    exact inv_le_of_inv_le₀ hB0 h
  calc ((p : ℝ) ^ 3 * (1 - p) ^ (6 * (m + 1)))⁻¹
      = (p : ℝ)⁻¹ ^ 3 * (1 - (p : ℝ))⁻¹ ^ (6 * (m + 1)) := by rw [mul_inv, inv_pow, inv_pow]
    _ ≤ subcriticalScale (m + 1) p ^ 3 * subcriticalScale (m + 1) p ^ (6 * (m + 1)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 3)
          (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
    _ = subcriticalScale (m + 1) p ^ (6 * (m + 1) + 3) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ cutLength (m + 1) p := subcriticalScale_pow_le_cutLength hl

end ScaleHelpers

/-- The renewal scale exceeds one. -/
theorem one_lt_cutLength {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) :
    (1 : ℝ) < cutLength (m + 1) p := by
  linarith [one_hundred_le_cutLength hl]

/-- The renewal scale dominates the dimension. -/
theorem dim_le_cutLength {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) :
    ((m + 1 : ℕ) : ℝ) ≤ cutLength (m + 1) p := by
  have hd1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 6 := le_self_pow₀ hd1 (by norm_num)
  exact h1.trans (dim_pow_six_le_cutLength hl)

/-- The renewal scale absorbs six times the dimension. -/
theorem six_mul_dim_le_cutLength {m : ℕ} {p : unitInterval} (hm : 1 ≤ m)
    (hl : 0 < invCorrLength (m + 1) p) :
    6 * ((m + 1 : ℕ) : ℝ) ≤ cutLength (m + 1) p := by
  have hd2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
  have h5 : (6 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 5 := by
    calc (6 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hd2 5
  calc 6 * ((m + 1 : ℕ) : ℝ)
      ≤ ((m + 1 : ℕ) : ℝ) ^ 5 * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)
    _ = ((m + 1 : ℕ) : ℝ) ^ 6 := by ring
    _ ≤ cutLength (m + 1) p := dim_pow_six_le_cutLength hl

/-- Increasing the exponent shrinks the inverse power of the scale. -/
theorem inv_cutLength_pow_le {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) {a b : ℕ} (hab : a ≤ b) :
    (cutLength (m + 1) p ^ b)⁻¹ ≤ (cutLength (m + 1) p ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (cutLength_pos (m + 1) p) a)
    (pow_le_pow_right₀ (one_lt_cutLength hl).le hab)

/-- Strict comparison of inverse powers of the renewal scale. -/
theorem inv_cutLength_pow_lt {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) {a b : ℕ} (hab : a < b) :
    (cutLength (m + 1) p ^ b)⁻¹ < (cutLength (m + 1) p ^ a)⁻¹ :=
  inv_strictAnti₀ (pow_pos (cutLength_pos (m + 1) p) a)
    (pow_lt_pow_right₀ (one_lt_cutLength hl) hab)

/-- Absorb two constant factors by spending one power of the scale. -/
theorem mul_inv_cutLength_pow_le {m : ℕ} {p : unitInterval} {c k : ℝ} {a b : ℕ}
    (hl : 0 < invCorrLength (m + 1) p) (hk : 0 < k) (hck : c * k ≤ 100) (hab : a + 1 ≤ b) :
    c * (cutLength (m + 1) p ^ b)⁻¹ ≤ (k * cutLength (m + 1) p ^ a)⁻¹ := by
  set E₀ := cutLength (m + 1) p
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hpow : c * (k * E₀ ^ a) ≤ E₀ ^ b := by
    calc c * (k * E₀ ^ a) = (c * k) * E₀ ^ a := by ring
      _ ≤ E₀ * E₀ ^ a := mul_le_mul_of_nonneg_right (hck.trans hE100) (by positivity)
      _ = E₀ ^ (a + 1) := by ring
      _ ≤ E₀ ^ b := pow_le_pow_right₀ (one_lt_cutLength hl).le hab
  have hpos1 : 0 < k * E₀ ^ a := mul_pos hk (pow_pos hE0 a)
  have hpos2 : 0 < E₀ ^ b := pow_pos hE0 b
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hpos2 hpos1, one_mul]
  exact hpow

/-- Absorb a constant factor by spending one power of the scale. -/
theorem mul_inv_cutLength_pow_le_inv {m : ℕ} {p : unitInterval} {c : ℝ} {a b : ℕ}
    (hl : 0 < invCorrLength (m + 1) p) (hc : c ≤ 100) (hab : a + 1 ≤ b) :
    c * (cutLength (m + 1) p ^ b)⁻¹ ≤ (cutLength (m + 1) p ^ a)⁻¹ := by
  simpa only [one_mul] using mul_inv_cutLength_pow_le hl one_pos (by linarith only [hc]) hab

/-- The inverse correlation length is below the renewal scale. -/
theorem invCorrLength_le_cutLength {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) :
    invCorrLength (m + 1) p ≤ cutLength (m + 1) p := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  have hpow : subcriticalScale (m + 1) p ≤ subcriticalScale (m + 1) p ^ (6 * (m + 1) + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  exact (invCorrLength_le_subcriticalScale (m + 1) p).trans
    (hpow.trans (subcriticalScale_pow_le_cutLength hl))

/-- The correlation length is below the renewal scale. -/
theorem inv_cutLength_le_invCorrLength {m : ℕ} {p : unitInterval}
    (hl : 0 < invCorrLength (m + 1) p) :
    (cutLength (m + 1) p)⁻¹ ≤ invCorrLength (m + 1) p := by
  have hB3 : 3 ≤ subcriticalScale (m + 1) p :=
    three_le_subcriticalScale (m + 1) (pos_of_invCorrLength_pos hl)
  have hB0 : 0 < subcriticalScale (m + 1) p := subcriticalScale_pos (m + 1) p
  have hpow : subcriticalScale (m + 1) p ≤ cutLength (m + 1) p :=
    (le_self_pow₀ (by linarith) (by omega)).trans (subcriticalScale_pow_le_cutLength hl)
  calc (cutLength (m + 1) p)⁻¹
      ≤ (subcriticalScale (m + 1) p)⁻¹ := inv_anti₀ hB0 hpow
    _ = 1 / subcriticalScale (m + 1) p := (one_div _).symm
    _ ≤ invCorrLength (m + 1) p := one_div_subcriticalScale_le_invCorrLength hl

variable {d : ℕ} {p : unitInterval}

/-- A small displacement in the dual coordinates costs half the exponential moment. -/
theorem abs_dot_le_div_two_cutLength (hd : 0 < d) {u : Fin d → ℝ}
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) (y : Site d) :
    |∑ i, u i * (y i : ℝ)| ≤ (supNorm y : ℝ) / (2 * cutLength d p) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hE0 : 0 < cutLength d p := cutLength_pos d p
  calc |∑ i, u i * (y i : ℝ)| ≤ ∑ i, |u i * (y i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (2 * (d : ℝ) * cutLength d p)⁻¹ * (supNorm y : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine mul_le_mul (hu i) ?_ (abs_nonneg _) (by positivity)
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 (natAbs_le_supNorm y i)
    _ = (supNorm y : ℝ) / (2 * cutLength d p) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The inverse of twice the renewal scale is at most half the inverse correlation length. -/
theorem inv_two_mul_cutLength_le (hl : 0 < invCorrLength d p) :
    (2 * cutLength d p)⁻¹ ≤ invCorrLength d p / 2 := by
  have hB : 2 ≤ subcriticalScale d p := two_le_subcriticalScale d p
  have hB0 : 0 < subcriticalScale d p := subcriticalScale_pos d p
  have hexp_ne : cutExponent d ≠ 0 := by
    rw [cutExponent_def]
    positivity
  have hpow : subcriticalScale d p ≤ subcriticalScale d p ^ cutExponent d :=
    le_self_pow₀ (by linarith) hexp_ne
  have hBE : subcriticalScale d p ≤ cutLength d p := by
    rw [cutLength_def]
    linarith [Real.add_one_le_exp (subcriticalScale d p ^ cutExponent d)]
  calc (2 * cutLength d p)⁻¹ ≤ (2 * subcriticalScale d p)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
    _ = (1 / subcriticalScale d p) / 2 := by field_simp
    _ ≤ invCorrLength d p / 2 :=
        div_le_div_of_nonneg_right (one_div_subcriticalScale_le_invCorrLength hl) two_pos.le

end Percolation.Expansion
