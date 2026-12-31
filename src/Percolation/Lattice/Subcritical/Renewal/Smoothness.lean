/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.LazyStep
public import Percolation.Lattice.Subcritical.Renewal.TiltedEquation
public import Percolation.Tools.Convolution.RenewalDifference

/-!
# The tilted two-point function is smooth

Outline: `GUIDE.md` §12.13.

Let `t` be a supporting tilt of the decay rate at the site `x`, with `n = ‖x‖` large. The tilted
two-point function `F(y) = exp (t · y) τ(0, y)` does not decay between `0` and `x`. This file shows
that it is smooth near `x`: its differences of order `k` in every coordinate direction are at most
`n ^ (-k / 5)` at all sites `y` with `‖y - x‖ ≤ √n`, as soon as `n ≥ exp (B ^ smoothExponent d k)`.

On the sites of positive height `F` solves the renewal equation `F = w + f ⋆ F`
(`Lattice.tilted_reach_eq_add_conv`). Here `f` is the kernel of one renewal step, of total mass at
most one, and `f` and `w` have exponential tails on the scale `cutLength d p`. So `F(y)` is, up to a
small error, the mean of `F` over `√n` steps of a lazy random walk, and the binomial smoothing
of `Percolation.abs_fwdDiff_iter_le_of_renewal` bounds its differences. The walk moves in every
coordinate direction (`Lattice.exists_le_lazyKernel_conv`).

* `Lattice.abs_fwdDiff_iter_tilted_twoPoint_le`: the bound, below the critical bias.
-/

@[expose] public section

open BernoulliCube DiscreteConvolution MeasureTheory fwdDiff
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {x : Site d} {t : Fin d → ℝ}

/-- The two exponents of `B` in the constants leave a large margin: `Y = B ^ cutExponent d` is much
larger than `d B`, and `B ^ smoothExponent d k` is much larger than `k Y`. -/
theorem le_subcriticalScale_pow_cutExponent (hl : 0 < invCorrLength d p) (k : ℕ) :
    1000 * (1 + d) * subcriticalScale d p ≤ subcriticalScale d p ^ cutExponent d ∧
      1000 * (1 + k) * subcriticalScale d p ^ cutExponent d ≤
        subcriticalScale d p ^ smoothExponent d k := by
  have hB := three_le_subcriticalScale d (pos_of_invCorrLength_pos hl)
  set B := subcriticalScale d p
  have hB1 : 1 ≤ B := by linarith
  have key : ∀ m N : ℕ, m + 7 ≤ N → 1000 * (1 + (m : ℝ)) ≤ B ^ N := fun m N hmN => calc
    1000 * (1 + (m : ℝ)) ≤ 3 ^ 7 * 3 ^ m := by
        have h : 1 + (m : ℝ) * 2 ≤ (1 + 2) ^ m := one_add_mul_le_pow (by norm_num) m
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        norm_num at h ⊢
        linarith
    _ = 3 ^ (m + 7) := by ring
    _ ≤ B ^ (m + 7) := by gcongr
    _ ≤ B ^ N := pow_le_pow_right₀ hB1 hmN
  have hd : d + 7 + 1 ≤ cutExponent d := by
    rw [cutExponent_def]
    nlinarith
  constructor
  · calc 1000 * (1 + (d : ℝ)) * B ≤ B ^ (d + 7) * B := by gcongr; exact key d _ le_rfl
      _ = B ^ (d + 7 + 1) := (pow_succ _ _).symm
      _ ≤ B ^ cutExponent d := pow_le_pow_right₀ hB1 hd
  · have hexp : smoothExponent d k = (d + 9) * (2 + k) + cutExponent d := by
      rw [smoothExponent_def, cutExponent_def]
      ring
    rw [hexp, pow_add]
    gcongr
    exact key k _ (by nlinarith)

/-- The margins of `Lattice.le_subcriticalScale_pow_cutExponent`, in a form that is linear in the
products. -/
private theorem linear_margins (hl : 0 < invCorrLength d p) (k : ℕ) :
    3 ≤ subcriticalScale d p ∧
      1000 * subcriticalScale d p + 1000 * (d * subcriticalScale d p) ≤
        subcriticalScale d p ^ cutExponent d ∧
      1000 * subcriticalScale d p ^ cutExponent d + 1000 * (k : ℝ) ≤
        subcriticalScale d p ^ smoothExponent d k := by
  obtain ⟨hY, hG⟩ := le_subcriticalScale_pow_cutExponent hl k
  have hB := three_le_subcriticalScale d (pos_of_invCorrLength_pos hl)
  set B := subcriticalScale d p
  set Y := B ^ cutExponent d
  have hY' : 1000 * B + 1000 * (d * B) ≤ Y := by linarith
  have hdB : 0 ≤ (d : ℝ) * B := by positivity
  have hkY : (k : ℝ) ≤ k * Y := le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith)
  exact ⟨hB, hY', by linarith⟩

/-- The binomial term of the smoothing is at most `n ^ (-k / 5) / 2`. -/
theorem binomial_error_le (hl : 0 < invCorrLength d p) {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : Real.exp (subcriticalScale d p ^ smoothExponent d k) ≤ n) :
    √(2 / (((⌈subcriticalScale d p⌉₊ : ℝ) ^ (12 * d + 6))⁻¹ / 4 *
        ((Nat.sqrt n / (2 * k) : ℕ) + 1))) ^ k ≤ (n : ℝ) ^ (-(k : ℝ) / 5) / 2 := by
  obtain ⟨hB, hY, hG⟩ := linear_margins hl k
  set B := subcriticalScale d p
  set Y := B ^ cutExponent d
  set G := B ^ smoothExponent d k
  set β : ℝ := ((⌈B⌉₊ : ℕ) : ℝ) with hβ
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdB : 0 ≤ (d : ℝ) * B := by positivity
  have hβ0 : 0 < β := by rw [hβ]; exact_mod_cast Nat.ceil_pos.2 (by linarith)
  -- `64 k β ^ (12 d + 6) ≤ n ^ (1 / 10)`
  have hβB : β ≤ Real.exp (2 * B) := by
    have h1 : β < B + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [Real.add_one_le_exp (2 * B)]
  have hlarge : 64 * k * β ^ (12 * d + 6) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h64 : (64 : ℝ) ≤ Real.exp 64 := by linarith [Real.add_one_le_exp (64 : ℝ)]
    have hkk : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
    calc 64 * k * β ^ (12 * d + 6)
        ≤ Real.exp 64 * Real.exp k * Real.exp (2 * B) ^ (12 * d + 6) := by gcongr
      _ = Real.exp (64 + k + (12 * d + 6 : ℕ) * (2 * B)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (G * (1 / 10)) := by
          refine Real.exp_le_exp.2 ?_
          push_cast
          linarith
      _ = Real.exp G ^ (1 / 10 : ℝ) := Real.exp_mul _ _
      _ ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by gcongr
  -- the number of double steps
  have hm : √(n : ℝ) ≤ 2 * k * ((Nat.sqrt n / (2 * k) : ℕ) + 1) := by
    have h1 : √(n : ℝ) ≤ Nat.sqrt n + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast (Nat.lt_succ_sqrt' n).le
    have h2 : Nat.sqrt n + 1 ≤ 2 * k * (Nat.sqrt n / (2 * k) + 1) :=
      Nat.lt_mul_div_succ _ (by omega)
    exact h1.trans (by exact_mod_cast h2)
  have hroot : √(2 / ((β ^ (12 * d + 6))⁻¹ / 4 * ((Nat.sqrt n / (2 * k) : ℕ) + 1))) ≤
      (n : ℝ) ^ (-1 / 5 : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    set M : ℝ := ((Nat.sqrt n / (2 * k) : ℕ) : ℝ) + 1
    have hM : 0 < M := by positivity
    have hsq : ((n : ℝ) ^ (-1 / 5 : ℝ) / 2) ^ 2 = (n : ℝ) ^ (1 / 10 : ℝ) / √n / 4 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow,
        ← Real.rpow_sub hn0]
      norm_num
    rw [hsq, div_div, le_div_iff₀ (by positivity)]
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    calc 2 / ((β ^ (12 * d + 6))⁻¹ / 4 * M) * (√n * 4)
        = 32 * β ^ (12 * d + 6) * (√n / M) := by field_simp; ring
      _ ≤ 32 * β ^ (12 * d + 6) * (2 * k) := by
          gcongr
          exact (div_le_iff₀ hM).2 hm
      _ = 64 * k * β ^ (12 * d + 6) := by ring
      _ ≤ _ := hlarge
  calc _ ≤ ((n : ℝ) ^ (-1 / 5 : ℝ) / 2) ^ k := by gcongr
    _ = (n : ℝ) ^ (-(k : ℝ) / 5) / 2 ^ k := by
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-1 / 5 : ℝ)), ← Real.rpow_mul hn0.le]
        congr 2
        ring
    _ ≤ (n : ℝ) ^ (-(k : ℝ) / 5) / 2 := by
        gcongr
        exact le_self_pow₀ one_le_two (by omega)

/-- If `S` is much larger than `ℓ` and `k`, on the scale `E`, then `S ^ 2 / E` dominates every term
that is linear in `S`. -/
private theorem linear_le_sq_div {ℓ k S E : ℝ} (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k) (hE : 1 ≤ E)
    (hS : 6 * E * (ℓ + k + 1) ≤ S) :
    2 + S + k + ℓ * (S + 2) + k * S ≤ (S * S - S - k) / E := by
  set a := ℓ + k + 1 with ha
  have ha1 : 1 ≤ a := by linarith
  have hS6 : 6 * a ≤ S := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num) hE) (by linarith)).trans hS
  have hS0 : 0 ≤ S := by linarith
  have h1 : a ≤ a * S := le_mul_of_one_le_right (by linarith) (by linarith)
  have h2 : 4 * S ≤ S * S := mul_le_mul_of_nonneg_right (by linarith) hS0
  rw [le_div_iff₀ (by linarith)]
  calc (2 + S + k + ℓ * (S + 2) + k * S) * E = (a * S + (2 * ℓ + k + 2)) * E := by rw [ha]; ring
    _ ≤ (3 * (a * S)) * E := by gcongr; linarith
    _ = S * (6 * E * a) / 2 := by ring
    _ ≤ S * S / 2 := by gcongr
    _ ≤ S * S - S - k := by linarith

/-- The factors in front of the weight in the tail term. -/
private theorem tail_prefactor_le {J k : ℕ} {e ℓ S : ℝ} (he : 0 ≤ e) (heℓ : e ≤ Real.exp ℓ)
    (hℓ : 0 ≤ ℓ) (hJ : (J : ℝ) ≤ S) :
    J * 2 ^ k * e ^ J * (3 * e ^ 2) ≤ Real.exp (2 + S + k + ℓ * (S + 2)) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hJS : (J : ℝ) ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have h2k : (2 : ℝ) ^ k ≤ Real.exp k := by
    rw [← mul_one (k : ℝ), Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : e ^ (J + 2) ≤ Real.exp (ℓ * (S + 2)) := calc
    e ^ (J + 2) ≤ Real.exp ℓ ^ (J + 2) := by gcongr
    _ = Real.exp (ℓ * (J + 2)) := by
        rw [← Real.exp_natCast_mul, mul_comm]
        push_cast
        rfl
    _ ≤ Real.exp (ℓ * (S + 2)) := by gcongr
  calc J * 2 ^ k * e ^ J * (3 * e ^ 2) = 3 * J * 2 ^ k * e ^ (J + 2) := by ring
    _ ≤ Real.exp 2 * Real.exp S * Real.exp k * Real.exp (ℓ * (S + 2)) := by gcongr
    _ = Real.exp (2 + S + k + ℓ * (S + 2)) := by rw [Real.exp_add, Real.exp_add, Real.exp_add]

/-- The exponential `exp (-k √n)` is smaller than every fixed power `n ^ (-k / 5)`. -/
private theorem exp_neg_mul_sqrt_le {k n : ℝ} (hk : 0 ≤ k) (hn : 0 < n) :
    Real.exp (-(k * √n)) ≤ n ^ (-k / 5) := by
  have hlog : Real.log n ≤ 2 * √n := by
    have h := Real.log_le_self (Real.sqrt_nonneg n)
    rw [Real.log_sqrt hn.le] at h
    linarith
  have h := mul_le_mul_of_nonneg_left hlog hk
  have h' : 0 ≤ k * √n := by positivity
  rw [Real.rpow_def_of_pos hn, show Real.log n * (-k / 5) = -(k * Real.log n) / 5 by ring]
  gcongr
  linarith

/-- The tail term of the smoothing is at most `n ^ (-k / 5) / 2`. -/
theorem tail_error_le (hl : 0 < invCorrLength d p) (k : ℕ) {n : ℕ}
    (hn : Real.exp (subcriticalScale d p ^ smoothExponent d k) ≤ n) :
    Nat.sqrt n * 2 ^ k * stepLength d p ^ Nat.sqrt n * (3 * stepLength d p ^ 2) /
        (2 * Real.exp ((n - √n - k) / cutLength d p)) ≤ (n : ℝ) ^ (-(k : ℝ) / 5) / 2 := by
  obtain ⟨hB, hY, hG⟩ := linear_margins hl k
  obtain ⟨hE1, hES⟩ := one_le_cutLength_and_le_stepLength d p
  have hEdef := cutLength_def d p
  have hSdef : stepLength d p = subcriticalScale d p ^ (2 * d) * cutLength d p := rfl
  set B := subcriticalScale d p
  set E := cutLength d p
  set Y := B ^ cutExponent d
  set G := B ^ smoothExponent d k
  have hdB : 0 ≤ (d : ℝ) * B := by positivity
  -- the step length is at most `exp ℓ`, and `√n` is much larger than `E ℓ`
  set ℓ : ℝ := 2 * (d * B) + Y with hℓ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hstep : stepLength d p ≤ Real.exp ℓ := by
    rw [hSdef, hℓ, Real.exp_add, hEdef]
    gcongr
    refine (Real.pow_le_exp_mul (by linarith) _).trans_eq (congrArg _ ?_)
    push_cast
    ring
  have hS : 6 * E * (ℓ + k + 1) ≤ √n := calc
    6 * E * (ℓ + k + 1) ≤ Real.exp 6 * Real.exp Y * Real.exp (ℓ + k) := by
        rw [hEdef]
        gcongr
        · linarith [Real.add_one_le_exp (6 : ℝ)]
        · exact Real.add_one_le_exp _
    _ = Real.exp (6 + Y + (ℓ + k)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (G / 2) := by gcongr; linarith
    _ = √(Real.exp G) := Real.exp_half G
    _ ≤ √n := Real.sqrt_le_sqrt hn
  have hexp := linear_le_sq_div hℓ0 (Nat.cast_nonneg k) hE1 hS
  rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hexp
  rw [div_le_div_iff₀ (by positivity) two_pos]
  calc _ ≤ Real.exp (2 + √n + k + ℓ * (√n + 2)) * 2 := by
        gcongr
        exact tail_prefactor_le (by linarith) hstep hℓ0 Real.nat_sqrt_le_real_sqrt
    _ ≤ Real.exp (-(k * √n)) * Real.exp ((n - √n - k) / E) * 2 := by
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) two_pos.le
    _ ≤ (n : ℝ) ^ (-(k : ℝ) / 5) * Real.exp ((n - √n - k) / E) * 2 := by
        gcongr
        exact exp_neg_mul_sqrt_le (Nat.cast_nonneg k) ((Real.exp_pos _).trans_le hn)
    _ = (n : ℝ) ^ (-(k : ℝ) / 5) * (2 * Real.exp ((n - √n - k) / E)) := by ring

/-- The threshold for the distance exceeds the square of `2 d (k + 1)`. -/
theorem sq_le_of_exp_le (hl : 0 < invCorrLength d p) (k : ℕ) {n : ℕ}
    (hn : Real.exp (subcriticalScale d p ^ smoothExponent d k) ≤ n) :
    (2 * (d : ℝ) * (k + 1)) ^ 2 ≤ n := by
  obtain ⟨hB, hY, hG⟩ := linear_margins hl k
  have hdB : (d : ℝ) ≤ d * subcriticalScale d p :=
    le_mul_of_one_le_right (Nat.cast_nonneg d) (by linarith)
  refine le_trans ?_ hn
  calc (2 * (d : ℝ) * (k + 1)) ^ 2 ≤ (Real.exp (2 * d) * Real.exp k) ^ 2 := by
        gcongr
        · linarith [Real.add_one_le_exp (2 * (d : ℝ))]
        · exact Real.add_one_le_exp _
    _ = Real.exp ((2 : ℕ) * (2 * d + k)) := by rw [← Real.exp_add, ← Real.exp_natCast_mul]
    _ ≤ Real.exp (subcriticalScale d p ^ smoothExponent d k) := by
        gcongr
        push_cast
        linarith

/-- The stencil of a difference around `y`, `‖y - x‖ ≤ √n`, lies at positive heights and at distance
at least `n - √n - k` from `0`. -/
theorem stencil_bounds (hl : 0 < invCorrLength d p) (hx : x ≠ 0) (ht : IsSupportingTilt p x t)
    {k : ℕ} (i : Fin d) {y : Site d} (hn : (2 * (d : ℝ) * (k + 1)) ^ 2 ≤ supNorm x)
    (hy : (supNorm (y - x) : ℝ) ≤ √(supNorm x)) {j : ℕ} (hj : j ≤ k) :
    0 < tiltHeight t (y + j • step i) ∧
      (supNorm x : ℝ) - √(supNorm x) - k ≤ supNorm (y + j • step i) := by
  set S : ℝ := √(supNorm x) with hS
  have hSn : S * S = supNorm x := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hSlarge : 2 * (d : ℝ) * (k + 1) ≤ S := Real.le_sqrt_of_sq_le hn
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 (ht.ne_zero hl hx)
  constructor
  · -- the height of `x` is at least its norm
    have hrx : (supNorm x : ℝ) ≤ tiltHeight t x := by
      rw [tiltHeight_apply, ht.eq_decayRate, le_div_iff₀ ht0]
      refine le_trans ?_ (invCorrLength_mul_supNorm_le p x)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ht.norm_le (Nat.cast_nonneg _)
    have h1 : -(d * S) ≤ tiltHeight t (y - x) := by
      refine (neg_le_neg ?_).trans (neg_le_of_abs_le ((tiltHeight t).abs_le_oneNorm (y - x)))
      calc (oneNorm (y - x) : ℝ) ≤ d * supNorm (y - x) := by
            exact_mod_cast oneNorm_le_mul_supNorm (y - x)
        _ ≤ d * S := by gcongr
    have h2 : -(k : ℝ) ≤ tiltHeight t (j • step i) := by
      have h := (tiltHeight t).abs_le_oneNorm (j • step i)
      rw [oneNorm_nsmul, oneNorm_step, mul_one] at h
      linarith [neg_le_of_abs_le h]
    have h3 : tiltHeight t (y + j • step i) =
        tiltHeight t x + tiltHeight t (y - x) + tiltHeight t (j • step i) := by
      rw [← map_add, ← map_add, add_sub_cancel]
    rw [h3]
    -- `‖x‖ = S ^ 2 ≥ 2 d (k + 1) S`, and `S ≥ 2 d (k + 1) > k`
    have hdk : (k : ℝ) + 1 ≤ d * (k + 1) := le_mul_of_one_le_left (by linarith) hd1
    have hdS : d * S ≤ d * (k + 1) * S := by
      gcongr
      exact le_mul_of_one_le_right (by linarith) (by linarith)
    have hSS : 2 * (d : ℝ) * (k + 1) * S ≤ S * S :=
      mul_le_mul_of_nonneg_right hSlarge (Real.sqrt_nonneg _)
    have hkS : (k : ℝ) + 1 ≤ d * (k + 1) * S :=
      hdk.trans (le_mul_of_one_le_right (by linarith) (by linarith))
    linarith
  · have h1 : supNorm x ≤ supNorm (y + j • step i) + (supNorm (y - x) + j) := by
      have h2 := supNorm_sub_le (y + j • step i) ((y - x) + j • step i)
      have h3 := supNorm_add_le (y - x) (j • step i)
      rw [supNorm_nsmul, supNorm_step, mul_one] at h3
      rw [show y + j • step i - (y - x + j • step i) = x by abel] at h2
      omega
    have h1' : (supNorm x : ℝ) ≤ supNorm (y + j • step i) + (supNorm (y - x) + j) := by
      exact_mod_cast h1
    linarith

/-- **The tilted two-point function is smooth.** Let `t` be a supporting tilt of the decay rate at
`x ≠ 0`, let `n = ‖x‖ ≥ exp (B ^ smoothExponent d k)` and `‖y - x‖ ≤ √n`. Then the `k`-th difference
of `z ↦ exp (t · z) τ(0, z)` at `y` in every coordinate direction is at most `n ^ (-k / 5)`. -/
theorem abs_fwdDiff_iter_tilted_twoPoint_le (hl : 0 < invCorrLength d p) (hx : x ≠ 0)
    (ht : IsSupportingTilt p x t) (k : ℕ) (i : Fin d) {y : Site d}
    (hn : Real.exp (subcriticalScale d p ^ smoothExponent d k) ≤ supNorm x)
    (hy : (supNorm (y - x) : ℝ) ≤ √(supNorm x)) :
    |Δ_[step i]^[k] (fun z : Site d => Real.exp (∑ j, t j * z j) * twoPoint p 0 z) y| ≤
      (supNorm x : ℝ) ^ (-(k : ℝ) / 5) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (twoPoint_nonneg p 0 y))] using
      ht.exp_sum_mul_twoPoint_le_one y
  have hp := pos_of_invCorrLength_pos hl
  set F := tilted t ((tiltHeight t).reach p false) with hF
  have hstencil := fun j (hj : j ≤ k) =>
    stencil_bounds hl hx ht i (sq_le_of_exp_le hl k hn) hy hj
  -- at the sites of the stencil the tilted two-point function is `F`
  have hfin : law d p {ω | (cluster ω (0 : Site d)).Infinite} = 0 :=
    law_infinite_cluster_eq_zero (twoPoint_le_exp_neg_mul_supNorm p)
      (radius_le_exp (dim_pos_of_invCorrLength_pos hl) (four_le_ceil_subcriticalScale hl)
        (inv_ceil_le_invCorrLength hl))
  have hFeq : ∀ z : Site d, 0 < tiltHeight t z →
      Real.exp (∑ j, t j * z j) * twoPoint p 0 z = F z := fun z hz => by
    rw [hF, tilted, (tiltHeight t).reach_false_of_pos hz, clusterMass_mem_clusterSites hfin,
      ENNReal.toReal_ofReal (twoPoint_nonneg p 0 z)]
  have hdiff : Δ_[step i]^[k] (fun z : Site d => Real.exp (∑ j, t j * z j) * twoPoint p 0 z) y =
      Δ_[step i]^[k] F y := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hFeq _ (hstencil j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1]
  rw [hdiff]
  -- the renewal equation and the smoothing of the lazy walk
  have hf := summable_renewalStep_of_tilt hl hx ht true
  have hf0 := renewalStep_nonneg p t true
  obtain ⟨hfs, hfE⟩ := summable_renewalStep_mul_cutWeight hl hx ht true
  have hf1 : ∑' v, renewalStep p t true v ≤ 1 :=
    tsum_renewalStep_le_one hp (lt_one_of_invCorrLength_pos hl) (ht.ne_zero hl hx) hl
      ht.exp_sum_mul_twoPoint_le_one
      (twoPoint_le_exp_neg_mul_supNorm p)
  have hB0 := subcriticalScale_pos d p
  obtain ⟨u, hu, hue⟩ := exists_le_lazyKernel_conv (β := ⌈subcriticalScale d p⌉₊)
    (Nat.ceil_pos.2 hB0) ((inv_ceil_le_one_div d p).trans (one_div_subcriticalScale_le d hp))
    ((inv_ceil_le_one_div d p).trans (one_div_subcriticalScale_le_one_sub hl))
    (ht.ne_zero hl hx) hf i
  have hstepLength : 1 ≤ stepLength d p := (one_le_cutLength_and_le_stepLength d p).1.trans
    (one_le_cutLength_and_le_stepLength d p).2
  have hmain := abs_fwdDiff_iter_le_of_renewal hf0 hf hf1
    (fun v => by rw [abs_of_nonneg (tilted_nonneg t _ v)]; exact tilted_reach_le_one ht false v)
    (tilted_reach_eq_add_conv hl hx ht) (cutWeight_zero d p) (cutWeight_pos p)
    (cutWeight_add_le p) hstepLength hfs hfE (abs_renewalSource_mul_cutWeight_le hl hx ht)
    (step_ne_zero i) (by have := Nat.ceil_pos.2 hB0; positivity) hu hue k (Nat.sqrt (supNorm x)) y
    (Real.exp_pos ((supNorm x - √(supNorm x) - k) / cutLength d p)) fun j hj => by
      rw [cutWeight]
      have := (cutLength_pos d p).le
      gcongr
      exact (hstencil j hj).2
  exact hmain.trans ((add_le_add (binomial_error_le hl hk hn) (tail_error_le hl k hn)).trans_eq
    (add_halves _))

/-- **The tilted two-point function is smooth**, for all biases `0 < p < p_c`. -/
theorem abs_fwdDiff_iter_tilted_twoPoint_le_of_lt_criticalBias (hp : 0 < p)
    (hpc : p < criticalBias d) (hx : x ≠ 0) (ht : IsSupportingTilt p x t) (k : ℕ) (i : Fin d)
    {y : Site d} (hn : Real.exp (subcriticalScale d p ^ smoothExponent d k) ≤ supNorm x)
    (hy : (supNorm (y - x) : ℝ) ≤ √(supNorm x)) :
    |Δ_[step i]^[k] (fun z : Site d => Real.exp (∑ j, t j * z j) * twoPoint p 0 z) y| ≤
      (supNorm x : ℝ) ^ (-(k : ℝ) / 5) :=
  abs_fwdDiff_iter_tilted_twoPoint_le (invCorrLength_pos i.pos hp hpc) hx ht k i hn hy

end Percolation.Lattice
