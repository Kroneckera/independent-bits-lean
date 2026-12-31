/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mrdp.Data.Nat.Bitwise.NoCarry

/-!
# Kummer's theorem at the prime `2`

At `p = 2` Kummer's theorem says that the binomial coefficient `C(a + b, a)` is odd exactly when
`a` and `b` are added in base `2` without a carry, `a &&& b = 0`, and that the `2`-adic valuation
of the central binomial coefficient `C(2R, R)` is the binary digit sum `σ(R)` of `R`. This file
proves these facts, and Jones's criterion for a no-carry condition as one divisibility, in the
notation of J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982),
549–571, §2 (Theorem 2.14, Lemmas 2.2, 2.4–2.6, 2.15 and 2.16). The binary digit sum is
`(Nat.digits 2 R).sum`.

## Main statements

* `Nat.odd_choose_add_iff`: Theorem 2.14 at `B = 2`, `Odd (C(a + b, a)) ↔ a &&& b = 0`.
* `Nat.land_eq_zero_iff_digits_sum_le`: Lemma 2.2 at `τ₂ = 0`,
  `a &&& b = 0 ↔ σ(a) + σ(b) ≤ σ(a + b)`.
* `Nat.digits_sum_add_pow_mul`, `Nat.digits_sum_pow_sub_one_sub_add`: Lemmas 2.5 and 2.6, in any
  base `b`, `σ(a + b ^ n c) = σ(a) + σ(c)` and `σ(b ^ n - 1 - a) + σ(a) = n (b - 1)` for
  `a < b ^ n`.
* `Nat.two_pow_dvd_centralBinom_iff`: Lemma 2.15, `2 ^ n ∣ C(2R, R) ↔ n ≤ σ(R)`.
* `Nat.land_eq_zero_iff_sq_dvd_centralBinom`: Lemma 2.16, for `S, T < N = 2 ^ n` and
  `R = S (N ^ 2 - N) + (T + 1) (N ^ 2 - 1)`, `τ₂(S, T) = 0 ↔ N ^ 2 ∣ C(2R, R)`.
-/

@[expose] public section

namespace Nat

/-- **Kummer's theorem at `2`** (Jones (1982), Theorem 2.14 for `B = 2`): `C(a + b, a)` is odd if
and only if `a` and `b` have no common binary digit. -/
theorem odd_choose_add_iff (a b : ℕ) : Odd ((a + b).choose a) ↔ a &&& b = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hbit : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
    have := @Nat.and_mod_two_pow a b 1
    simpa using this
  have hdiv : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
    have := @Nat.and_div_two_pow a b 1
    simpa using this
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := a + b) (k := a)
  unfold Nat.ModEq at hlucas
  rw [Nat.odd_iff]
  by_cases hboth : a % 2 = 1 ∧ b % 2 = 1
  · obtain ⟨h1, h2⟩ := hboth
    have h0 : (a + b) % 2 = 0 := by omega
    have hc : (0 : ℕ).choose 1 = 0 := by decide
    rw [h0, h1, hc, zero_mul] at hlucas
    have hbit1 : (a &&& b) % 2 = 1 := by rw [hbit, h1, h2]; decide
    omega
  · have hz : (a % 2) &&& (b % 2) = 0 := by
      rcases (by omega : (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 1 ∧ b % 2 = 0) ∨
          (a % 2 = 0 ∧ b % 2 = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
    have hc : ((a + b) % 2).choose (a % 2) = 1 := by
      have hs : (a + b) % 2 = a % 2 + b % 2 := by omega
      rw [hs]
      rcases (by omega : (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 1 ∧ b % 2 = 0) ∨
          (a % 2 = 0 ∧ b % 2 = 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
    have hd : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [hc, one_mul, hd] at hlucas
    have ih' := ih (a / 2) (by omega) (b / 2)
    rw [Nat.odd_iff] at ih'
    have hbit0 : (a &&& b) % 2 = 0 := by rw [hbit, hz]
    omega

/-- The `2`-adic valuation of `C(a + b, a)` is `σ(a) + σ(b) - σ(a + b)` (Kummer's theorem at
`2`, Mathlib's `sub_one_mul_multiplicity_choose_eq_sub_sum_digits'`). -/
theorem multiplicity_two_choose_add (a b : ℕ) :
    multiplicity 2 ((a + b).choose a) =
      (digits 2 a).sum + (digits 2 b).sum - (digits 2 (a + b)).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_multiplicity_choose_eq_sub_sum_digits' (p := 2) (k := a) (n := b)
  rw [add_comm b a] at h
  simpa [add_comm (digits 2 b).sum] using h

/-- **Jones (1982), Lemma 2.2** at `τ₂(a, b) = 0`: `a` and `b` have no common binary digit if
and only if `σ(a) + σ(b) ≤ σ(a + b)` (then, in fact, `σ(a + b) = σ(a) + σ(b)`). -/
theorem land_eq_zero_iff_digits_sum_le (a b : ℕ) :
    a &&& b = 0 ↔ (digits 2 a).sum + (digits 2 b).sum ≤ (digits 2 (a + b)).sum := by
  have hfin : FiniteMultiplicity 2 ((a + b).choose a) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, choose_pos (Nat.le_add_right a b)⟩
  rw [← odd_choose_add_iff, ← Nat.not_even_iff_odd, even_iff_two_dvd,
    ← multiplicity_eq_zero hfin, multiplicity_two_choose_add]
  omega

/-- The base-`b` digit sum satisfies `σ(m) = m % b + σ(m / b)` for every `m`. -/
theorem digits_sum_eq_mod_add {b : ℕ} (hb : 1 < b) (m : ℕ) :
    (digits b m).sum = m % b + (digits b (m / b)).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' hb hm, List.sum_cons]

/-- A single base-`b` digit is its own digit sum. -/
theorem digits_sum_of_lt {b a : ℕ} (ha : a < b) : (digits b a).sum = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · simp
  · rw [Nat.digits_of_lt b a ha0.ne' ha, List.sum_singleton]

/-- **Jones (1982), Lemma 2.5**, in any base `b`: for `a < b ^ n`,
`σ(a + b ^ n c) = σ(a) + σ(c)`. -/
theorem digits_sum_add_pow_mul {b n a : ℕ} (hb : 1 < b) (c : ℕ) (ha : a < b ^ n) :
    (digits b (a + b ^ n * c)).sum = (digits b a).sum + (digits b c).sum := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    simp
  | succ n ih =>
    have hlt : a / b < b ^ n := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have e : a + b ^ (n + 1) * c = a + b * (b ^ n * c) := by ring
    rw [e, digits_sum_eq_mod_add hb, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by omega), ih hlt, digits_sum_eq_mod_add hb a, add_assoc]

/-- **Jones (1982), Lemma 2.6**, in any base `b`: for `a < b ^ n`, the digits of
`b ^ n - 1 - a` are the complements `b - 1 - aᵢ` of those of `a`, so
`σ(b ^ n - 1 - a) + σ(a) = n (b - 1)`. -/
theorem digits_sum_pow_sub_one_sub_add {b n a : ℕ} (hb : 1 < b) (ha : a < b ^ n) :
    (digits b (b ^ n - 1 - a)).sum + (digits b a).sum = n * (b - 1) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    simp
  | succ n ih =>
    have hr : a % b < b := Nat.mod_lt _ (by omega)
    have hq : a / b < b ^ n := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    -- `b ^ (n + 1) - 1 - a = (b - 1 - a % b) + b (b ^ n - 1 - a / b)`
    have hle : b * (a / b) + b ≤ b * b ^ n := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left b hq
    have e : b ^ (n + 1) - 1 - a = (b - 1 - a % b) + b ^ 1 * (b ^ n - 1 - a / b) := by
      have hdiv := Nat.mod_add_div a b
      rw [pow_succ', pow_one, Nat.mul_sub, Nat.mul_sub_one]
      omega
    have hr' : b - 1 - a % b < b ^ 1 := by rw [pow_one]; omega
    rw [e, digits_sum_add_pow_mul hb _ hr', digits_sum_of_lt (by omega : b - 1 - a % b < b),
      digits_sum_eq_mod_add hb a]
    have := ih hq
    rw [add_mul, one_mul]
    omega

/-- The `2`-adic valuation of the central binomial coefficient `C(2R, R)` is the binary digit
sum of `R`. -/
theorem multiplicity_two_centralBinom (R : ℕ) :
    multiplicity 2 (centralBinom R) = (digits 2 R).sum := by
  have h2 : (digits 2 (R + R)).sum = (digits 2 R).sum := by
    simpa [two_mul] using digits_sum_add_pow_mul (n := 1) one_lt_two R (by norm_num : 0 < 2 ^ 1)
  rw [centralBinom_eq_two_mul_choose, two_mul, multiplicity_two_choose_add, h2]
  omega

/-- **Jones (1982), Lemma 2.15**: `2 ^ n ∣ C(2R, R)` if and only if `n ≤ σ(R)`. -/
theorem two_pow_dvd_centralBinom_iff (n R : ℕ) :
    2 ^ n ∣ centralBinom R ↔ n ≤ (digits 2 R).sum := by
  have hfin : FiniteMultiplicity 2 (centralBinom R) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, centralBinom_pos R⟩
  rw [hfin.pow_dvd_iff_le_multiplicity, multiplicity_two_centralBinom]

/-- The number `R` of Jones's Lemma 2.16, written in base `N = 2 ^ n`:
`S (N ^ 2 - N) + (T + 1) (N ^ 2 - 1) = (N - 1 - T) + N ((N - 1 - S) + N (S + T))`. -/
theorem mul_sq_sub_add_succ_mul_sq_sub_one_eq {n S T : ℕ} (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    S * ((2 ^ n) ^ 2 - 2 ^ n) + (T + 1) * ((2 ^ n) ^ 2 - 1) =
      (2 ^ n - 1 - T) + 2 ^ n * ((2 ^ n - 1 - S) + 2 ^ n * (S + T)) := by
  have hN := Nat.two_pow_pos n
  have h1 : 2 ^ n ≤ (2 ^ n) ^ 2 := by nlinarith
  have h2 : 1 ≤ (2 ^ n) ^ 2 := by nlinarith
  zify [h1, h2, (by omega : T ≤ 2 ^ n - 1), (by omega : 1 ≤ 2 ^ n),
    (by omega : S ≤ 2 ^ n - 1)]
  ring

/-- **Jones (1982), Lemma 2.16**: if `N = 2 ^ n`, `S < N`, `T < N` and
`R = S (N ^ 2 - N) + (T + 1) (N ^ 2 - 1)`, then `S &&& T = 0` if and only if `N ^ 2 ∣ C(2R, R)`. -/
theorem land_eq_zero_iff_sq_dvd_centralBinom {n S T : ℕ} (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    S &&& T = 0 ↔
      (2 ^ n) ^ 2 ∣ centralBinom (S * ((2 ^ n) ^ 2 - 2 ^ n) + (T + 1) * ((2 ^ n) ^ 2 - 1)) := by
  have hN := Nat.two_pow_pos n
  rw [mul_sq_sub_add_succ_mul_sq_sub_one_eq hS hT, ← pow_mul, two_pow_dvd_centralBinom_iff,
    digits_sum_add_pow_mul one_lt_two _ (by omega : 2 ^ n - 1 - T < 2 ^ n),
    digits_sum_add_pow_mul one_lt_two _ (by omega : 2 ^ n - 1 - S < 2 ^ n),
    land_eq_zero_iff_digits_sum_le]
  have e1 := digits_sum_pow_sub_one_sub_add one_lt_two hS
  have e2 := digits_sum_pow_sub_one_sub_add one_lt_two hT
  norm_num at e1 e2
  omega

end Nat
