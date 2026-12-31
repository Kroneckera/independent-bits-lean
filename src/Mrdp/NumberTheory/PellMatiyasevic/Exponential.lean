/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.PellMatiyasevic

/-!
# Exponentiation through the Pell equation

For `1 < a` let `xₙ = Pell.xn a1 n` and `yₙ = Pell.yn a1 n` be the solutions of
`x² − (a² − 1) y² = 1` (J. P. Jones's `χ_a(n)` and `ψ_a(n)`). This file proves the lemmas of
J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §2
(pp. 555–556), that define exponentiation by these sequences, and the sign lemma for the
multipliers of §5.

## Main statements

* `Pell.isSquare_yn`, `Pell.exists_yn_eq_of_isSquare` (Lemma 2.18): `(a² − 1) y² + 1` is a square
  if and only if `y = yₙ` for some `n`; `Pell.xn_eq_of_sq_eq`: its root is then `xₙ`.
* `Pell.pow_le_yn_succ`, `Pell.yn_succ_le_pow` (Lemma 2.19): `(2a − 1)ⁿ ≤ y_{n+1} ≤ (2a)ⁿ`.
* `Pell.le_two_mul_mul_sub` (Lemma 2.21): `a ≤ 2av − v² − 1` for `0 < v < a`.
* `Pell.dvd_x_add_y_mul_pow_sub_one`, `Pell.dvd_y_mul_pow_sub`: modulo `2av − v² − 1`,
  `(xₙ + (a − v) yₙ) vⁿ ≡ 1` and `(v² − 1) vⁿ yₙ ≡ v (v²ⁿ − 1)`; with Mathlib's
  `Pell.x_sub_y_dvd_pow` (`xₙ − (a − v) yₙ ≡ vⁿ`) they say that `a − v` is a square root of
  `a² − 1` modulo `2av − v² − 1` with `a − (a − v) = v`.
* `Pell.eq_pow_iff_dvd` (Lemma 2.22, the `ψ` form (iii), pointwise): if `0 < v`, `0 < n`,
  `v^{3n} < a` and `w³ < a`, then `w = vⁿ` if and only if
  `(v² − 1) w yₙ ≡ v (w² − 1) (mod 2av − v² − 1)`.
* `Pell.pow_le_xn_sub_mul_yn`, `Pell.pow_lt_xn_sub_mul_yn` (the sign lemma): if `0 < v` and
  `vⁿ < a`, then `xₙ − (a − v) yₙ ≥ vⁿ`, strictly for `n ≥ 2`.
* `Pell.eq_pow_iff_exists_xn_eq` (Lemma 2.22, the `D` form of Jones's remark after Lemma 2.28):
  if `0 < v < a`, `vⁿ < a` and `w < a`, then `w = vⁿ` if and only if
  `xₙ = w + yₙ (a − v) + γ (2av − v² − 1)` for a natural number `γ`.
* `Pell.yn_eq_iff` (Lemma 2.23, corrected): for `0 < b₁ ≤ b < a`, `c₁ = y_{b₁}` if and only if
  `(a² − 1) c₁² + 1` is a square, `c₁ ≡ b₁ (mod a − 1)`, `c₁ ≤ y_b` and `0 < c₁`.

## Sources and corrections

Lemmas 2.18–2.21 are elementary (Matiyasevich–Robinson 1975, §2). Jones proves Lemma 2.22 in
*Diophantine representation of Mersenne and Fermat primes*, Acta Arith. 35 (1979); the proof here
is direct: multiplying the congruence for `w` by `vⁿ` and the one for `vⁿ` by `w` gives
`2av − v² − 1 ∣ (w vⁿ + 1)(w − vⁿ)`, and the bounds make the right side smaller than the modulus.
Lemma 2.23 is false as printed when `b₁ = b = a − 1` and `c₁ = 0`; the hypothesis `0 < c₁` is
added (it holds in every use).
-/

@[expose] public section

namespace Pell

variable {a : ℕ} (a1 : 1 < a)

/-! ### The Pell equation (Lemma 2.18) -/

/-- The Pell equation for `xₙ`, `yₙ`, in `ℤ` with `a² − 1` written out. -/
theorem xn_sq_eq (n : ℕ) : (xn a1 n : ℤ) ^ 2 = ((a : ℤ) ^ 2 - 1) * (yn a1 n : ℤ) ^ 2 + 1 := by
  have h := pell_eqz a1 n
  rw [dz_val a1] at h
  unfold xz yz az at h
  linarith

/-- **Lemma 2.18**, one direction: `(a² − 1) yₙ² + 1` is a square. -/
theorem isSquare_yn (n : ℕ) : IsSquare (((a : ℤ) ^ 2 - 1) * (yn a1 n : ℤ) ^ 2 + 1) :=
  ⟨(xn a1 n : ℤ), by linarith [xn_sq_eq a1 n]⟩

/-- A natural-number form of the Pell equation: `x² = (a² − 1) y² + 1` in `ℤ` gives
`x * x = (a * a - 1) * y * y + 1` in `ℕ`. -/
private theorem nat_mul_self_of_int_sq (a1 : 1 < a) {x y : ℕ}
    (h : (x : ℤ) ^ 2 = ((a : ℤ) ^ 2 - 1) * (y : ℤ) ^ 2 + 1) :
    x * x = (a * a - 1) * y * y + 1 := by
  have ha : 1 ≤ a * a := Nat.mul_pos (by omega) (by omega)
  have h2 : ((x * x : ℕ) : ℤ) = (((a * a - 1) * y * y + 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub ha]
    linarith
  exact_mod_cast h2

/-- A natural-number solution of the Pell equation in the form `x * x = (a * a - 1) * y * y + 1`
is `(xₙ, yₙ)` for some `n`. -/
private theorem exists_xn_yn_of_nat_mul_self {x y : ℕ} (h : x * x = (a * a - 1) * y * y + 1) :
    ∃ n, x = xn a1 n ∧ y = yn a1 n := by
  refine eq_pell a1 ?_
  rw [h, Nat.add_sub_cancel_left]

/-- **Lemma 2.18**, the other direction: if `(a² − 1) y² + 1` is a square, then `y = yₙ`. -/
theorem exists_yn_eq_of_isSquare {y : ℕ} (h : IsSquare (((a : ℤ) ^ 2 - 1) * (y : ℤ) ^ 2 + 1)) :
    ∃ n, yn a1 n = y := by
  obtain ⟨r, hr⟩ := h
  have hx : ((r.natAbs : ℕ) : ℤ) ^ 2 = ((a : ℤ) ^ 2 - 1) * (y : ℤ) ^ 2 + 1 := by
    rw [sq, Int.natAbs_mul_self']
    exact hr.symm
  obtain ⟨n, -, hn⟩ := exists_xn_yn_of_nat_mul_self a1 (nat_mul_self_of_int_sq a1 hx)
  exact ⟨n, hn.symm⟩

/-- A natural number `x` with `x² = (a² − 1) yₙ² + 1` is `xₙ`. -/
theorem xn_eq_of_sq_eq {n x : ℕ}
    (h : (x : ℤ) ^ 2 = ((a : ℤ) ^ 2 - 1) * (yn a1 n : ℤ) ^ 2 + 1) : x = xn a1 n := by
  obtain ⟨m, hxm, hym⟩ := exists_xn_yn_of_nat_mul_self a1 (nat_mul_self_of_int_sq a1 h)
  have hmn : m = n := (strictMono_y a1).injective hym.symm
  subst hmn
  exact hxm

/-- `x_{n+1} = a y_{n+1} − yₙ`. -/
theorem xn_succ_eq (n : ℕ) : (xn a1 (n + 1) : ℤ) = a * yn a1 (n + 1) - yn a1 n := by
  have ha : 1 ≤ a * a := Nat.mul_pos (by omega) (by omega)
  rw [xn_succ, yn_succ]
  push_cast [Nat.cast_sub ha]
  ring

/-! ### Growth (Lemma 2.19) -/

/-- `y_{n+2} ≤ 2a y_{n+1}`. -/
theorem yn_succ_succ_le (n : ℕ) : yn a1 (n + 2) ≤ 2 * a * yn a1 (n + 1) := by
  have := yn_succ_succ a1 n
  omega

/-- `(2a − 1) y_{n+1} ≤ y_{n+2}`. -/
theorem mul_yn_succ_le (n : ℕ) : (2 * a - 1) * yn a1 (n + 1) ≤ yn a1 (n + 2) := by
  have hmono : yn a1 n ≤ yn a1 (n + 1) := (strictMono_y a1).monotone (Nat.le_succ n)
  obtain ⟨k, hk⟩ : ∃ k, 2 * a = k + 1 := ⟨2 * a - 1, by omega⟩
  have e := yn_succ_succ a1 n
  rw [hk] at e
  have hk' : 2 * a - 1 = k := by omega
  rw [hk']
  nlinarith

/-- Members of the sequence `yₙ` are at least `2a − 2` apart: `yₘ + 2a − 2 ≤ yₙ` for `0 < m < n`. -/
theorem yn_add_two_mul_sub_two_le {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    yn a1 m + (2 * a - 2) ≤ yn a1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine le_trans ?_ ((mul_yn_succ_le a1 k).trans ((strictMono_y a1).monotone hmn))
  have hy : 1 ≤ yn a1 (k + 1) := (Nat.succ_pos k).trans_le (yn_ge_n a1 _)
  rw [show 2 * a - 1 = 1 + (2 * a - 2) by omega, add_mul, one_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hy) _

/-- **Lemma 2.19**, lower bound: `(2a − 1)ⁿ ≤ y_{n+1}`. -/
theorem pow_le_yn_succ (n : ℕ) : (2 * a - 1) ^ n ≤ yn a1 (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (2 * a - 1) ^ (n + 1) = (2 * a - 1) * (2 * a - 1) ^ n := pow_succ' _ _
      _ ≤ (2 * a - 1) * yn a1 (n + 1) := Nat.mul_le_mul_left _ ih
      _ ≤ yn a1 (n + 1 + 1) := mul_yn_succ_le a1 n

/-- **Lemma 2.19**, upper bound: `y_{n+1} ≤ (2a)ⁿ`. -/
theorem yn_succ_le_pow (n : ℕ) : yn a1 (n + 1) ≤ (2 * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc yn a1 (n + 1 + 1) ≤ 2 * a * yn a1 (n + 1) := yn_succ_succ_le a1 n
      _ ≤ 2 * a * (2 * a) ^ n := Nat.mul_le_mul_left _ ih
      _ = (2 * a) ^ (n + 1) := (pow_succ' _ _).symm

/-! ### Congruences modulo `2av − v² − 1` -/

/-- **Lemma 2.21**: `a ≤ 2av − v² − 1` for `0 < v < a`. -/
theorem le_two_mul_mul_sub {v : ℕ} (hv : 0 < v) (hva : v < a) :
    (a : ℤ) ≤ 2 * a * v - (v : ℤ) ^ 2 - 1 := by
  have h1 : 1 ≤ v := by omega
  have h2 : v + 1 ≤ a := by omega
  have h1' : (1 : ℤ) ≤ v := by exact_mod_cast h1
  have h2' : (v : ℤ) + 1 ≤ a := by exact_mod_cast h2
  nlinarith [mul_nonneg (sub_nonneg.2 h1') (show (0 : ℤ) ≤ a - v by linarith),
    mul_nonneg (show (0 : ℤ) ≤ a by positivity) (sub_nonneg.2 h1')]

/-- Modulo `2av − v² − 1`, `(xₙ + (a − v) yₙ) vⁿ ≡ 1`: `a + (a − v)` is the inverse of `v`. -/
theorem dvd_x_add_y_mul_pow_sub_one (v n : ℕ) :
    (2 * a * v - (v : ℤ) ^ 2 - 1) ∣
      ((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) * (v : ℤ) ^ n - 1 := by
  obtain ⟨k, hk⟩ := x_sub_y_dvd_pow a1 v n
  simp only [xz, yz, Nat.cast_pow] at hk
  refine ⟨((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) * k + (yn a1 n : ℤ) ^ 2, ?_⟩
  calc ((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) * (v : ℤ) ^ n - 1
      = (2 * a * v - (v : ℤ) ^ 2 - 1) * (((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) * k
        + (yn a1 n : ℤ) ^ 2) + ((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) *
          ((yn a1 n : ℤ) * ((a : ℤ) - v) + (v : ℤ) ^ n - (xn a1 n : ℤ) -
            (2 * a * v - (v : ℤ) * v - 1) * k) + ((xn a1 n : ℤ) ^ 2 -
            (((a : ℤ) ^ 2 - 1) * (yn a1 n : ℤ) ^ 2 + 1)) := by ring
    _ = (2 * a * v - (v : ℤ) ^ 2 - 1) * (((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) * k
        + (yn a1 n : ℤ) ^ 2) := by rw [hk, xn_sq_eq a1 n]; ring

/-- Modulo `2av − v² − 1`, `(v² − 1) vⁿ yₙ ≡ v (v²ⁿ − 1)`. -/
theorem dvd_y_mul_pow_sub (v n : ℕ) :
    (2 * a * v - (v : ℤ) ^ 2 - 1) ∣
      ((v : ℤ) ^ 2 - 1) * (v : ℤ) ^ n * yn a1 n - v * ((v : ℤ) ^ (2 * n) - 1) := by
  obtain ⟨k₁, hk₁⟩ := x_sub_y_dvd_pow a1 v n
  simp only [xz, yz, Nat.cast_pow] at hk₁
  obtain ⟨k₂, hk₂⟩ := dvd_x_add_y_mul_pow_sub_one a1 v n
  rw [show (v : ℤ) ^ (2 * n) = ((v : ℤ) ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
  refine ⟨(v : ℤ) ^ n * yn a1 n - v * k₂ - v * (v : ℤ) ^ n * k₁, ?_⟩
  calc ((v : ℤ) ^ 2 - 1) * (v : ℤ) ^ n * yn a1 n - v * (((v : ℤ) ^ n) ^ 2 - 1)
      = (2 * a * v - (v : ℤ) ^ 2 - 1) * ((v : ℤ) ^ n * yn a1 n - v * k₂ - v * (v : ℤ) ^ n * k₁)
        + (-(v : ℤ)) * (((xn a1 n : ℤ) + ((a : ℤ) - v) * yn a1 n) * (v : ℤ) ^ n - 1 -
          (2 * a * v - (v : ℤ) ^ 2 - 1) * k₂)
        + (-(v * (v : ℤ) ^ n)) * ((yn a1 n : ℤ) * ((a : ℤ) - v) + (v : ℤ) ^ n - (xn a1 n : ℤ) -
          (2 * a * v - (v : ℤ) * v - 1) * k₁) := by ring
    _ = (2 * a * v - (v : ℤ) ^ 2 - 1) *
        ((v : ℤ) ^ n * yn a1 n - v * k₂ - v * (v : ℤ) ^ n * k₁) := by
        rw [hk₂, hk₁]; ring

/-- Bound for the cofactor: if `0 ≤ p ≤ q`, `1 ≤ q`, then `(pq + 1)(q − p) ≤ q³`. -/
private theorem mul_add_one_mul_sub_le_cube (p q : ℤ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 1 ≤ q) :
    (p * q + 1) * (q - p) ≤ q ^ 3 := by
  rcases eq_or_lt_of_le hp with h0 | hpos
  · rw [← h0]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) (show (0 : ℤ) ≤ q by linarith))
      (show (0 : ℤ) ≤ q + 1 by linarith)]
  · have hp1 : 1 ≤ p := by omega
    have hq0 : (0 : ℤ) ≤ q := by linarith
    have hpq' : p * q ≤ q * q := mul_le_mul_of_nonneg_right hpq hq0
    have h1 : p * q + 1 ≤ q ^ 2 + 1 := by nlinarith [hpq']
    have h2 : (p * q + 1) * (q - p) ≤ (q ^ 2 + 1) * (q - p) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hpq)
    have h3 : (q ^ 2 + 1) * (q - p) ≤ (q ^ 2 + 1) * (q - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [h2, h3, sq_nonneg (q - 1)]

/-- Bound for the cofactor: if `0 ≤ p`, `1 ≤ q`, `p³ < A`, `q³ < A`, then
`|(pq + 1)(p − q)| < A`. -/
private theorem abs_mul_add_one_mul_sub_lt (p q A : ℤ) (hp : 0 ≤ p) (hq : 1 ≤ q) (hp3 : p ^ 3 < A)
    (hq3 : q ^ 3 < A) : |(p * q + 1) * (p - q)| < A := by
  rcases le_total p q with h | h
  · have hb := mul_add_one_mul_sub_le_cube p q hp h hq
    have hf : 0 ≤ (p * q + 1) * (q - p) :=
      mul_nonneg (by nlinarith) (sub_nonneg.2 h)
    rw [abs_lt]
    constructor <;> nlinarith
  · have hb := mul_add_one_mul_sub_le_cube q p (by linarith) h (by linarith)
    have hf : 0 ≤ (p * q + 1) * (p - q) :=
      mul_nonneg (by nlinarith) (sub_nonneg.2 h)
    rw [abs_lt]
    constructor <;> nlinarith

/-- **Lemma 2.22, the `ψ` form** (Jones 1982, (iii)), pointwise in `a`: if `0 < v`, `0 < n`,
`v^{3n} < a` and `w³ < a`, then `w = vⁿ` if and only if
`(v² − 1) w yₙ ≡ v (w² − 1) (mod 2av − v² − 1)`. -/
theorem eq_pow_iff_dvd {v n w : ℕ} (hv : 0 < v) (hn : 0 < n) (hva : v ^ (3 * n) < a)
    (hwa : w ^ 3 < a) :
    w = v ^ n ↔ (2 * a * v - (v : ℤ) ^ 2 - 1) ∣
      ((v : ℤ) ^ 2 - 1) * w * yn a1 n - v * ((w : ℤ) ^ 2 - 1) := by
  have e : (v : ℤ) ^ (2 * n) = ((v : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  have H2 := dvd_y_mul_pow_sub a1 v n
  rw [e] at H2
  constructor
  · rintro rfl
    push_cast
    exact H2
  · intro hdvd
    have hva' : v < a := lt_of_le_of_lt (Nat.le_self_pow (by omega) v) hva
    have hcop : IsCoprime (2 * (a : ℤ) * v - (v : ℤ) ^ 2 - 1) (v : ℤ) :=
      ⟨-1, 2 * a - v, by ring⟩
    have hdiv : (2 * (a : ℤ) * v - (v : ℤ) ^ 2 - 1) ∣
        ((w : ℤ) * (v : ℤ) ^ n + 1) * ((w : ℤ) - (v : ℤ) ^ n) := by
      apply hcop.dvd_of_dvd_mul_left
      have hcomb := dvd_sub (dvd_mul_of_dvd_right hdvd ((v : ℤ) ^ n))
        (dvd_mul_of_dvd_right H2 (w : ℤ))
      convert dvd_neg.mpr hcomb using 1
      ring
    have hw0 : (0 : ℤ) ≤ w := by positivity
    have hu1 : (1 : ℤ) ≤ (v : ℤ) ^ n := by
      have : 1 ≤ v ^ n := Nat.one_le_pow n v (by omega)
      exact_mod_cast this
    have hw3 : (w : ℤ) ^ 3 < a := by exact_mod_cast hwa
    have hu3 : ((v : ℤ) ^ n) ^ 3 < a := by
      have hv3 : (v : ℤ) ^ (3 * n) < a := by exact_mod_cast hva
      have e3 : ((v : ℤ) ^ n) ^ 3 = (v : ℤ) ^ (3 * n) := by rw [← pow_mul, mul_comm n 3]
      rw [e3]
      exact hv3
    have hbnd := abs_mul_add_one_mul_sub_lt (w : ℤ) ((v : ℤ) ^ n) a hw0 hu1 hw3 hu3
    have hJa := le_two_mul_mul_sub hv hva'
    have hX := Int.eq_zero_of_abs_lt_dvd hdiv (lt_of_lt_of_le hbnd hJa)
    rcases mul_eq_zero.1 hX with h | h
    · nlinarith [mul_nonneg hw0 (show (0 : ℤ) ≤ (v : ℤ) ^ n by linarith)]
    · have : (w : ℤ) = (v : ℤ) ^ n := by linarith
      exact_mod_cast this

/-! ### The sign lemma and the `D` form of Lemma 2.22 -/

/-- `x_{n+1} − (a − v) y_{n+1} = v y_{n+1} − yₙ`. -/
theorem xn_sub_mul_yn_succ (v n : ℕ) :
    (xn a1 (n + 1) : ℤ) - ((a : ℤ) - v) * yn a1 (n + 1) = v * yn a1 (n + 1) - yn a1 n := by
  rw [xn_succ_eq a1 n]
  ring

/-- Step of the sign lemma at `n = j + 2`: `v^(j+2) ≤ v y_{j+2} − y_{j+1}`. -/
private theorem pow_le_mul_yn_sub_yn {v j : ℕ} (hv : 0 < v) (h : v ^ (j + 1 + 1) < a) :
    (v : ℤ) ^ (j + 1 + 1) ≤ v * yn a1 (j + 1 + 1) - yn a1 (j + 1) := by
  have hy1 : (2 * a - 1) ^ (j + 1) ≤ yn a1 (j + 1 + 1) := pow_le_yn_succ a1 (j + 1)
  have hy2 : 2 * a - 1 ≤ (2 * a - 1) ^ (j + 1) := le_self_pow (by omega) (by omega)
  have hay : a ≤ yn a1 (j + 1 + 1) := by omega
  have hD : yn a1 (j + 1) < yn a1 (j + 1 + 1) := strictMono_y a1 (by omega)
  have hay' : (a : ℤ) ≤ yn a1 (j + 1 + 1) := by exact_mod_cast hay
  have hD' : (yn a1 (j + 1) : ℤ) + 1 ≤ yn a1 (j + 1 + 1) := by exact_mod_cast hD
  have hpa : (v : ℤ) ^ (j + 1 + 1) < a := by exact_mod_cast h
  have hY0 : (0 : ℤ) ≤ yn a1 (j + 1 + 1) := by positivity
  rcases Nat.lt_or_ge v 2 with hv2 | hv2
  · obtain rfl : v = 1 := by omega
    simp only [Nat.cast_one, one_pow, one_mul]
    linarith
  · have hv2' : (2 : ℤ) ≤ v := by exact_mod_cast hv2
    nlinarith [mul_nonneg (sub_nonneg.2 hv2') hY0]

/-- Strict step of the sign lemma at `n = j + 2`: `v^(j+2) < v y_{j+2} − y_{j+1}`. -/
private theorem pow_lt_mul_yn_sub_yn {v j : ℕ} (hv : 0 < v) (h : v ^ (j + 1 + 1) < a) :
    (v : ℤ) ^ (j + 1 + 1) < v * yn a1 (j + 1 + 1) - yn a1 (j + 1) := by
  have hy1 : (2 * a - 1) ^ (j + 1) ≤ yn a1 (j + 1 + 1) := pow_le_yn_succ a1 (j + 1)
  have hy2 : 2 * a - 1 ≤ (2 * a - 1) ^ (j + 1) := le_self_pow (by omega) (by omega)
  have hay : a ≤ yn a1 (j + 1 + 1) := by omega
  have hD : yn a1 (j + 1) < yn a1 (j + 1 + 1) := strictMono_y a1 (by omega)
  have hay' : (a : ℤ) ≤ yn a1 (j + 1 + 1) := by exact_mod_cast hay
  have hD' : (yn a1 (j + 1) : ℤ) + 1 ≤ yn a1 (j + 1 + 1) := by exact_mod_cast hD
  have hpa : (v : ℤ) ^ (j + 1 + 1) < a := by exact_mod_cast h
  have hY0 : (0 : ℤ) ≤ yn a1 (j + 1 + 1) := by positivity
  rcases Nat.lt_or_ge v 2 with hv2 | hv2
  · obtain rfl : v = 1 := by omega
    have hx := x_pos a1 (j + 1)
    have hW : 0 < yn a1 (j + 1) := by
      have := strictMono_y a1 (by omega : 0 < j + 1)
      rwa [yn_zero] at this
    have hY : yn a1 (j + 1 + 1) = xn a1 (j + 1) + yn a1 (j + 1) * a := yn_succ a1 (j + 1)
    have hmul : yn a1 (j + 1) * 2 ≤ yn a1 (j + 1) * a := Nat.mul_le_mul_left _ (by omega)
    have hD2 : yn a1 (j + 1) + 2 ≤ yn a1 (j + 1 + 1) := by omega
    have hD2' : (yn a1 (j + 1) : ℤ) + 2 ≤ yn a1 (j + 1 + 1) := by exact_mod_cast hD2
    simp only [Nat.cast_one, one_pow, one_mul]
    linarith
  · have hv2' : (2 : ℤ) ≤ v := by exact_mod_cast hv2
    nlinarith [mul_nonneg (sub_nonneg.2 hv2') hY0]

/-- **The sign lemma**: if `0 < v` and `vⁿ < a`, then `vⁿ ≤ xₙ − (a − v) yₙ`. -/
theorem pow_le_xn_sub_mul_yn {v n : ℕ} (hv : 0 < v) (h : v ^ n < a) :
    (v : ℤ) ^ n ≤ xn a1 n - ((a : ℤ) - v) * yn a1 n := by
  rcases n with _ | _ | j
  · simp [xn_zero, yn_zero]
  · norm_num [xn_one, yn_one]
  · rw [xn_sub_mul_yn_succ a1 v (j + 1)]
    exact pow_le_mul_yn_sub_yn a1 hv h

/-- **The sign lemma**, strict form: if `0 < v`, `vⁿ < a` and `2 ≤ n`, then
`vⁿ < xₙ − (a − v) yₙ`. -/
theorem pow_lt_xn_sub_mul_yn {v n : ℕ} (hv : 0 < v) (h : v ^ n < a) (hn : 2 ≤ n) :
    (v : ℤ) ^ n < xn a1 n - ((a : ℤ) - v) * yn a1 n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
  rw [xn_sub_mul_yn_succ a1 v (j + 1)]
  exact pow_lt_mul_yn_sub_yn a1 hv h

/-- The multiplier of the `D` form: if `0 < v` and `vⁿ < a`, then
`xₙ = vⁿ + yₙ (a − v) + γ (2av − v² − 1)` for a natural number `γ`, positive if `2 ≤ n`. -/
theorem exists_xn_eq_pow_add {v n : ℕ} (hv : 0 < v) (h : v ^ n < a) :
    ∃ γ : ℕ, (xn a1 n : ℤ) = (v : ℤ) ^ n + yn a1 n * ((a : ℤ) - v) +
      γ * (2 * a * v - (v : ℤ) ^ 2 - 1) ∧ (2 ≤ n → 0 < γ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨0, by simp [xn_zero, yn_zero], fun h2 => absurd h2 (by norm_num)⟩
  · have hva : v < a := lt_of_le_of_lt (le_self_pow (by omega) hn0.ne') h
    have hJ : (a : ℤ) ≤ 2 * a * v - (v : ℤ) ^ 2 - 1 := le_two_mul_mul_sub hv hva
    have ha1 : (1 : ℤ) < a := by exact_mod_cast a1
    have hJpos : (0 : ℤ) < 2 * a * v - (v : ℤ) ^ 2 - 1 := by linarith
    obtain ⟨k, hk⟩ := x_sub_y_dvd_pow a1 v n
    have hk' : (xn a1 n : ℤ) - ((a : ℤ) - v) * yn a1 n =
        (v : ℤ) ^ n + (-k) * (2 * a * v - (v : ℤ) ^ 2 - 1) := by
      have e : yz a1 n = (yn a1 n : ℤ) := rfl
      have f : xz a1 n = (xn a1 n : ℤ) := rfl
      rw [e, f] at hk
      push_cast at hk
      linarith
    have hγ0 : 0 ≤ -k := by
      have h1 := pow_le_xn_sub_mul_yn a1 hv h
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨(-k).toNat, ?_, fun h2 => ?_⟩
    · rw [Int.toNat_of_nonneg hγ0]
      linarith
    · have hlt := pow_lt_xn_sub_mul_yn a1 hv h h2
      have hkneg : 0 < -k := by
        by_contra hc
        push Not at hc
        nlinarith
      have hpos : (0 : ℤ) < ((-k).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hγ0]
        exact hkneg
      exact_mod_cast hpos

/-- **Lemma 2.22, the `D` form**: if `0 < v < a`, `vⁿ < a` and `w < a`, then `w = vⁿ` if and
only if `xₙ = w + yₙ (a − v) + γ (2av − v² − 1)` for a natural number `γ`. -/
theorem eq_pow_iff_exists_xn_eq {v n w : ℕ} (hv : 0 < v) (hva : v < a) (h : v ^ n < a)
    (hw : w < a) :
    w = v ^ n ↔ ∃ γ : ℕ, (xn a1 n : ℤ) = w + yn a1 n * ((a : ℤ) - v) +
      γ * (2 * a * v - (v : ℤ) ^ 2 - 1) := by
  constructor
  · rintro rfl
    obtain ⟨γ, hγ, -⟩ := exists_xn_eq_pow_add a1 hv h
    exact ⟨γ, by push_cast; exact hγ⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨γ', hγ', -⟩ := exists_xn_eq_pow_add a1 hv h
    have hJ : (a : ℤ) ≤ 2 * a * v - (v : ℤ) ^ 2 - 1 := le_two_mul_mul_sub hv hva
    have hdvd : (2 * a * v - (v : ℤ) ^ 2 - 1) ∣ (w : ℤ) - (v : ℤ) ^ n :=
      ⟨(γ' : ℤ) - γ, by linarith⟩
    have hlt1 : (w : ℤ) < a := by exact_mod_cast hw
    have hlt2 : (v : ℤ) ^ n < a := by exact_mod_cast h
    have hw0 : (0 : ℤ) ≤ w := by positivity
    have hv0 : (0 : ℤ) ≤ (v : ℤ) ^ n := by positivity
    have h0 : (w : ℤ) - (v : ℤ) ^ n = 0 :=
      Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> linarith)
    have hwv : (w : ℤ) = (v : ℤ) ^ n := by linarith
    exact_mod_cast hwv

/-! ### Lemma 2.23 -/

/-- Modulo `a − 1`, `yₙ ≡ n`: `(a − 1) ∣ yₙ − n` in `ℤ`. -/
private theorem dvd_yn_sub_self (b : ℕ) : ((a : ℤ) - 1) ∣ (yn a1 b : ℤ) - b := by
  have h := (Nat.modEq_iff_dvd).1 (yn_modEq_a_sub_one a1 b)
  have e : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  rw [e] at h
  have h2 := _root_.dvd_neg.2 h
  rwa [neg_sub] at h2

/-- **Lemma 2.23**, corrected: for `0 < b₁ ≤ b < a`, `c₁ = y_{b₁}` if and only if
`(a² − 1) c₁² + 1` is a square, `c₁ ≡ b₁ (mod a − 1)`, `c₁ ≤ y_b` and `0 < c₁`. -/
theorem yn_eq_iff {b b₁ c₁ : ℕ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b) (hba : b < a) :
    yn a1 b₁ = c₁ ↔ IsSquare (((a : ℤ) ^ 2 - 1) * (c₁ : ℤ) ^ 2 + 1) ∧
      ((a : ℤ) - 1) ∣ (c₁ : ℤ) - b₁ ∧ c₁ ≤ yn a1 b ∧ 0 < c₁ := by
  constructor
  · rintro rfl
    refine ⟨isSquare_yn a1 b₁, dvd_yn_sub_self a1 b₁, (strictMono_y a1).monotone hb, ?_⟩
    have := strictMono_y a1 hb₁
    rwa [yn_zero] at this
  · rintro ⟨hsq, hdvd, hle, hpos⟩
    obtain ⟨m, hm⟩ := exists_yn_eq_of_isSquare a1 hsq
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [yn_zero] at hm
      omega
    have hmb : m ≤ b := (strictMono_y a1).le_iff_le.1 (by rw [hm]; exact hle)
    have hdm : ((a : ℤ) - 1) ∣ (m : ℤ) - b₁ := by
      have h1 := _root_.dvd_sub hdvd (dvd_yn_sub_self a1 m)
      have e : ((c₁ : ℤ) - b₁) - ((yn a1 m : ℤ) - m) = (m : ℤ) - b₁ := by
        rw [hm]
        ring
      rwa [e] at h1
    have hz : (m : ℤ) - b₁ = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdm
      rw [abs_lt]
      constructor <;> omega
    have hmb₁ : m = b₁ := by omega
    subst hmb₁
    exact hm

/-! ### Monotonicity in `a` -/

/-- Strict monotonicity of `xₙ₊₁` in `a`, together with monotonicity of `yₙ₊₁`, by induction. -/
private theorem xn_yn_lt_of_lt {a' : ℕ} (a1' : 1 < a') (h : a < a') (n : ℕ) :
    xn a1 (n + 1) < xn a1' (n + 1) ∧ yn a1 (n + 1) ≤ yn a1' (n + 1) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · change xn a1 1 < xn a1' 1
      rw [xn_one, xn_one]
      exact h
    · change yn a1 1 ≤ yn a1' 1
      simp
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    rw [xn_succ, xn_succ, yn_succ, yn_succ]
    have ha'pos : 0 < a' := by omega
    have h1a : xn a1 (n + 1) * a ≤ xn a1 (n + 1) * a' := Nat.mul_le_mul_left _ h.le
    have h1b : xn a1 (n + 1) * a' < xn a1' (n + 1) * a' := by nlinarith
    have h1 : xn a1 (n + 1) * a < xn a1' (n + 1) * a' := lt_of_le_of_lt h1a h1b
    have h2 : (a * a - 1) * yn a1 (n + 1) ≤ (a' * a' - 1) * yn a1' (n + 1) :=
      Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul h.le h.le) 1) hy
    exact ⟨add_lt_add_of_lt_of_le h1 h2, Nat.add_le_add hx.le (Nat.mul_le_mul hy h.le)⟩

/-- `xₙ` is strictly monotone in `a` for `n ≥ 1`. -/
theorem xn_lt_xn_of_lt {a' : ℕ} (a1' : 1 < a') (h : a < a') {n : ℕ} (hn : 0 < n) :
    xn a1 n < xn a1' n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (xn_yn_lt_of_lt a1 a1' h k).1

end Pell
