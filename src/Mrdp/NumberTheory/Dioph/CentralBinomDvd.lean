/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.PellMatiyasevic.Exponential
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The central binomial coefficient through the Pell equation

Let `ρ = (U + 1)^{2R} / U^R`. By the binomial theorem (J. P. Jones, *Universal Diophantine
equation*, J. Symbolic Logic 47 (1982), Lemma 2.24), `ρ = I + F / U^R` with an integer
`I ≡ C(2R, R) (mod U)` and `0 ≤ F / U^R < 4^R / U`. So for `U > 4^{R+1}`, the integer nearest
to `ρ` is congruent to `C(2R, R)` modulo `U`.

Jones approximates `ρ` by a quotient of two solutions of Pell equations: with `A = M (U + 1)`
and `P = 2 M² U`,
`ψ_A(2R + 1) / ψ_P(R + 1) ≈ (2A)^{2R} / (2P)^R = ρ`, with relative error at most `R / (M (U + 1))`.
Taking `M = R Y` with `Y` the integer nearest to `ρ` makes the error less than `1/4`. These are
the facts behind the Diophantine definition of `N² ∣ C(2R, R)` (Jones 1982, Lemma 2.25,
pp. 556–558).

## Main statements

* `Nat.exists_add_one_pow_two_mul_eq` (Jones, Lemma 2.24): `(U + 1)^{2R} = U^R I + F` with
  `U^R ≤ I`, `I ≡ C(2R, R) (mod U)` and `F U < 4^R U^R`.
* `Pell.le_yn_div_yn`, `Pell.yn_div_yn_le`: `ρ (1 − R/(M(U+1))) ≤ ψ_A(2R+1)/ψ_P(R+1)
  ≤ ρ (1 + R/(2M²U))` (Jones's inequalities (1), (2) and (10)).
* `Pell.yn_eq_of_isSquare_of_sq_lt`: under (B2)–(B4) the solution `K` of the `P`-Pell equation
  is `ψ_P(R + 1)`.
* `Pell.add_one_pow_lt_of_sq_lt`, `Pell.modEq_centralBinom_of_sq_lt` (sufficiency in Lemma 2.25):
  if `4 (C − K Y)² < K²` then `ρ < 2Y + 1`, and if moreover `U > 4^{R+1}` then
  `Y ≡ C(2R, R) (mod U)`.
* `Pell.sixteen_mul_sq_lt` (necessity in Lemma 2.25): if `Y` is the integer part `I` of
  Lemma 2.24 and `U ≥ 8 · 4^R`, then `16 (C − K Y)² < K²`.
-/

@[expose] public section

/-! ### Lemma 2.24 -/

/-- Splitting the sum `∑_{k ≤ 2R}` at `R`: the lower part is `∑_{k < R}` and the upper part is
`∑_{i ≤ R} f (R + i)`. -/
private theorem Nat.sum_range_two_mul_add_one_eq_add (f : ℕ → ℕ) (R : ℕ) :
    ∑ k ∈ Finset.range (2 * R + 1), f k =
      ∑ k ∈ Finset.range R, f k + ∑ i ∈ Finset.range (R + 1), f (R + i) := by
  rw [show 2 * R + 1 = R + (R + 1) by ring, Finset.sum_range_add]

/-- The sum `∑_{i ≤ R} C(2R, R + i) U^i` is congruent to `C(2R, R)` modulo `U`. -/
private theorem Nat.sum_pow_mul_choose_add_modEq (U R : ℕ) :
    ∑ i ∈ Finset.range (R + 1), U ^ i * (2 * R).choose (R + i) ≡
      (2 * R).choose R [MOD U] := by
  rw [Finset.sum_range_succ']
  have hdiv : U ∣ ∑ i ∈ Finset.range R, U ^ (i + 1) * (2 * R).choose (R + (i + 1)) :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (dvd_pow_self U (Nat.succ_ne_zero i)) _
  have h := (Nat.modEq_zero_iff_dvd.2 hdiv).add_right ((2 * R).choose R)
  simp only [pow_zero, one_mul, add_zero]
  rw [zero_add] at h
  exact h

/-- The bound `F U < 4^R U^R` of Lemma 2.24, for `R = m + 1` (the case `R = 0` is trivial). -/
private theorem Nat.sum_pow_mul_choose_mul_lt (U m : ℕ) (hU : 0 < U) :
    (∑ k ∈ Finset.range (m + 1), U ^ k * (2 * (m + 1)).choose k) * U <
      4 ^ (m + 1) * U ^ (m + 1) := by
  have hle : ∑ k ∈ Finset.range (m + 1), U ^ k * (2 * (m + 1)).choose k ≤
      U ^ m * ∑ k ∈ Finset.range (m + 1), (2 * (m + 1)).choose k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.1 hk)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hU hk') (le_refl _)
  have h2 := Nat.sum_range_choose (2 * (m + 1))
  rw [show 2 * (m + 1) + 1 = (m + 1) + ((m + 1) + 1) by ring, Finset.sum_range_add] at h2
  have hpos : 0 < ∑ x ∈ Finset.range (m + 1 + 1), (2 * (m + 1)).choose ((m + 1) + x) :=
    lt_of_lt_of_le (Nat.choose_pos (by omega : (m + 1) + 0 ≤ 2 * (m + 1)))
      (Finset.single_le_sum (f := fun x => (2 * (m + 1)).choose ((m + 1) + x))
        (fun x _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos _)))
  have h4 : (4 : ℕ) ^ (m + 1) = 2 ^ (2 * (m + 1)) := by
    rw [pow_mul]; norm_num
  have hS : ∑ k ∈ Finset.range (m + 1), (2 * (m + 1)).choose k < 4 ^ (m + 1) := by
    rw [h4, ← h2]; omega
  calc (∑ k ∈ Finset.range (m + 1), U ^ k * (2 * (m + 1)).choose k) * U
      ≤ (U ^ m * ∑ k ∈ Finset.range (m + 1), (2 * (m + 1)).choose k) * U :=
        Nat.mul_le_mul hle (le_refl _)
    _ = U ^ (m + 1) * ∑ k ∈ Finset.range (m + 1), (2 * (m + 1)).choose k := by ring
    _ < U ^ (m + 1) * 4 ^ (m + 1) := mul_lt_mul_of_pos_left hS (pow_pos hU _)
    _ = 4 ^ (m + 1) * U ^ (m + 1) := by ring

/-- **Jones's Lemma 2.24**: `(U + 1)^{2R} = U^R I + F` with `U^R ≤ I`, `I ≡ C(2R, R) (mod U)`
and `F U < 4^R U^R`. Here `I = ∑_{i ≤ R} C(2R, R + i) U^i` and `F = ∑_{k < R} C(2R, k) U^k`. -/
theorem Nat.exists_add_one_pow_two_mul_eq {U : ℕ} (hU : 0 < U) (R : ℕ) :
    ∃ I F, (U + 1) ^ (2 * R) = U ^ R * I + F ∧ U ^ R ≤ I ∧ I ≡ R.centralBinom [MOD U] ∧
      F * U < 4 ^ R * U ^ R := by
  refine ⟨∑ i ∈ Finset.range (R + 1), U ^ i * (2 * R).choose (R + i),
    ∑ k ∈ Finset.range R, U ^ k * (2 * R).choose k, ?_, ?_, ?_, ?_⟩
  · have key : (U + 1) ^ (2 * R) =
        ∑ k ∈ Finset.range (2 * R + 1), U ^ k * (2 * R).choose k := by
      rw [add_pow]
      simp only [one_pow, mul_one, Nat.cast_id]
    rw [key, Nat.sum_range_two_mul_add_one_eq_add, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (R + 1),
        U ^ (R + i) * (2 * R).choose (R + i) = U ^ R * (U ^ i * (2 * R).choose (R + i)) :=
      fun i _ => by rw [pow_add]; ring
    rw [Finset.sum_congr rfl hterm]
    ring
  · have h1 : (2 * R).choose (R + R) = 1 := by
      rw [← two_mul]; exact Nat.choose_self _
    calc U ^ R = U ^ R * (2 * R).choose (R + R) := by rw [h1, mul_one]
      _ ≤ ∑ i ∈ Finset.range (R + 1), U ^ i * (2 * R).choose (R + i) :=
        Finset.single_le_sum (f := fun i => U ^ i * (2 * R).choose (R + i))
          (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.sum_pow_mul_choose_add_modEq U R
  · cases R with
    | zero => simp
    | succ m => exact Nat.sum_pow_mul_choose_mul_lt U m hU

namespace Pell

/-! ### The approximation -/

/-- Casting the natural number `2 n - 1` to `ℚ`, when `1 ≤ n`. -/
private theorem cast_two_mul_sub_one (n : ℕ) (hn : 1 ≤ n) :
    ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Bernoulli's inequality for the lower approximation: `1 - R / s ≤ (1 - 1 / (2 s))^(2R)`. -/
private theorem one_sub_div_le_one_sub_inv_pow (s : ℚ) (hs : 1 ≤ s) (R : ℕ) :
    1 - (R : ℚ) / s ≤ (1 - 1 / (2 * s)) ^ (2 * R) := by
  have hs0 : 0 < s := by linarith
  have ha : (0 : ℚ) ≤ 1 + -(1 / (2 * s)) := by
    have h1 : 1 / (2 * s) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ -(1 / (2 * s)) by linarith) (2 * R)
  have e1 : (1 : ℚ) + ((2 * R : ℕ) : ℚ) * -(1 / (2 * s)) = 1 - (R : ℚ) / s := by
    push_cast
    field_simp
    ring
  have e2 : (1 : ℚ) + -(1 / (2 * s)) = 1 - 1 / (2 * s) := by ring
  rw [e1, e2] at h
  exact h

/-- The product of `1 - R / s` and `(2 s)^(2R)` is at most `(2 s - 1)^(2R)`, for `1 ≤ s`. -/
private theorem one_sub_div_mul_two_mul_pow_le (s : ℚ) (hs : 1 ≤ s) (R : ℕ) :
    (1 - (R : ℚ) / s) * (2 * s) ^ (2 * R) ≤ (2 * s - 1) ^ (2 * R) := by
  have hs0 : 0 < s := by linarith
  have e : 2 * s - 1 = (2 * s) * (1 - 1 / (2 * s)) := by
    field_simp
  have hpow : (2 * s - 1) ^ (2 * R) = (2 * s) ^ (2 * R) * (1 - 1 / (2 * s)) ^ (2 * R) := by
    rw [e, mul_pow]
  rw [hpow]
  have hb := one_sub_div_le_one_sub_inv_pow s hs R
  have hpos : (0 : ℚ) ≤ (2 * s) ^ (2 * R) := by positivity
  calc (1 - (R : ℚ) / s) * (2 * s) ^ (2 * R) = (2 * s) ^ (2 * R) * (1 - (R : ℚ) / s) := by ring
    _ ≤ (2 * s) ^ (2 * R) * (1 - 1 / (2 * s)) ^ (2 * R) := mul_le_mul_of_nonneg_left hb hpos

/-- The identity `(2 (M (U + 1)))^(2R) = ρ (4 M^2 U)^R` with `ρ = (U + 1)^(2R) / U^R`. -/
private theorem two_mul_mul_add_one_pow_eq (M U : ℚ) (R : ℕ) (hU : U ≠ 0) :
    (2 * (M * (U + 1))) ^ (2 * R) = (U + 1) ^ (2 * R) / U ^ R * (4 * M ^ 2 * U) ^ R := by
  have h4 : (2 * M) ^ (2 * R) = (4 * M ^ 2) ^ R := by
    rw [pow_mul]
    congr 1
    ring
  have e1 : (2 * (M * (U + 1))) ^ (2 * R) = (2 * M) ^ (2 * R) * (U + 1) ^ (2 * R) := by
    rw [show 2 * (M * (U + 1)) = 2 * M * (U + 1) by ring, mul_pow]
  have e2 : (4 * M ^ 2 * U) ^ R = (4 * M ^ 2) ^ R * U ^ R := by
    rw [mul_pow]
  rw [e1, h4, e2]
  field_simp

/-- Bernoulli's inequality for the upper approximation: `X^R (1 - R / X) ≤ (X - 1)^R`,
for `2 ≤ X`. -/
private theorem pow_mul_one_sub_div_le_sub_one_pow (X : ℚ) (hX : 2 ≤ X) (R : ℕ) :
    X ^ R * (1 - (R : ℚ) / X) ≤ (X - 1) ^ R := by
  have hX0 : 0 < X := by linarith
  have ha : (0 : ℚ) ≤ 1 + -(1 / X) := by
    have h1 : 1 / X ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hX
    linarith
  have hb := one_add_mul_le_pow (show (-2 : ℚ) ≤ -(1 / X) by linarith) R
  have e1 : (1 : ℚ) + (R : ℚ) * -(1 / X) = 1 - (R : ℚ) / X := by ring
  have e2 : X - 1 = X * (1 + -(1 / X)) := by
    field_simp
    ring
  rw [e1] at hb
  rw [e2, mul_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- **Lower approximation** (Jones's inequality (2)): with `A = M (U + 1)`, `P = 2 M² U` and
`ρ = (U + 1)^{2R} / U^R`, `ρ (1 − R / (M (U + 1))) ≤ ψ_A(2R + 1) / ψ_P(R + 1)`. -/
theorem le_yn_div_yn {A P M U R : ℕ} (hA : 1 < A) (hP : 1 < P) (hAe : A = M * (U + 1))
    (hPe : P = 2 * M ^ 2 * U) :
    ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 - R / (M * ((U : ℚ) + 1))) ≤
      (yn hA (2 * R + 1) : ℚ) / yn hP (R + 1) := by
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      simp at hAe
      omega
    · exact h
  have hU : 1 ≤ U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · subst h
      simp at hPe
      omega
    · exact h
  have hMQ : (1 : ℚ) ≤ M := by exact_mod_cast hM
  have hUQ : (1 : ℚ) ≤ U := by exact_mod_cast hU
  have hU0 : (U : ℚ) ≠ 0 := by positivity
  have hs : (1 : ℚ) ≤ M * ((U : ℚ) + 1) := by nlinarith
  have hAQ : (A : ℚ) = M * ((U : ℚ) + 1) := by
    rw [hAe]
    push_cast
    ring
  have hPQ : (P : ℚ) = 2 * M ^ 2 * U := by
    rw [hPe]
    push_cast
    ring
  have hKpos : 0 < yn hP (R + 1) :=
    lt_of_lt_of_le (pow_pos (by omega) R) (pow_le_yn_succ hP R)
  have hKposQ : (0 : ℚ) < yn hP (R + 1) := by exact_mod_cast hKpos
  have hKup : (yn hP (R + 1) : ℚ) ≤ (2 * (P : ℚ)) ^ R := by
    exact_mod_cast yn_succ_le_pow hP R
  have hCf : (2 * (A : ℚ) - 1) ^ (2 * R) ≤ (yn hA (2 * R + 1) : ℚ) := by
    have h2 : ((2 * A - 1 : ℕ) : ℚ) ^ (2 * R) ≤ (yn hA (2 * R + 1) : ℚ) := by
      exact_mod_cast pow_le_yn_succ hA (2 * R)
    rwa [cast_two_mul_sub_one A (by omega)] at h2
  have hC0 : (0 : ℚ) ≤ yn hA (2 * R + 1) := Nat.cast_nonneg _
  have e := two_mul_mul_add_one_pow_eq (M : ℚ) (U : ℚ) R hU0
  have e2 : 2 * (2 * (M : ℚ) ^ 2 * U) = 4 * M ^ 2 * U := by ring
  have hkey : ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 - R / (M * ((U : ℚ) + 1))) *
      (2 * (P : ℚ)) ^ R ≤ (2 * (A : ℚ) - 1) ^ (2 * R) := by
    rw [hPQ, hAQ, e2]
    have hb := one_sub_div_mul_two_mul_pow_le (M * ((U : ℚ) + 1)) hs R
    calc ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 - R / (M * ((U : ℚ) + 1))) *
          (4 * M ^ 2 * U) ^ R
        = (1 - R / (M * ((U : ℚ) + 1))) * (2 * (M * ((U : ℚ) + 1))) ^ (2 * R) := by
          rw [e]
          ring
      _ ≤ (2 * (M * ((U : ℚ) + 1)) - 1) ^ (2 * R) := hb
  rw [le_div_iff₀ hKposQ]
  rcases le_total 0 (((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R *
      (1 - R / (M * ((U : ℚ) + 1)))) with h0 | h0
  · calc ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 - R / (M * ((U : ℚ) + 1))) *
          (yn hP (R + 1) : ℚ)
        ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 - R / (M * ((U : ℚ) + 1))) *
            (2 * (P : ℚ)) ^ R := mul_le_mul_of_nonneg_left hKup h0
      _ ≤ (2 * (A : ℚ) - 1) ^ (2 * R) := hkey
      _ ≤ (yn hA (2 * R + 1) : ℚ) := hCf
  · have hK0 : (0 : ℚ) ≤ yn hP (R + 1) := hKposQ.le
    nlinarith

/-- If `2 ≤ X` and `0 ≤ R / X ≤ 1 / 2`, then `X ^ R ≤ (1 + 2 R / X) (X - 1) ^ R`. -/
private theorem pow_le_one_add_mul_sub_one_pow (X : ℚ) (hX : 2 ≤ X) (R : ℕ)
    (hα : (R : ℚ) / X ≤ 1 / 2) (hα0 : 0 ≤ (R : ℚ) / X) :
    X ^ R ≤ (1 + 2 * ((R : ℚ) / X)) * (X - 1) ^ R := by
  have hH2 := pow_mul_one_sub_div_le_sub_one_pow X hX R
  have hXR : (0 : ℚ) ≤ X ^ R := pow_nonneg (by linarith) R
  have hprod : 0 ≤ X ^ R * ((R : ℚ) / X) * (1 - 2 * ((R : ℚ) / X)) :=
    mul_nonneg (mul_nonneg hXR hα0) (by linarith)
  have e : X ^ R * (1 + 2 * ((R : ℚ) / X)) * (1 - (R : ℚ) / X) - X ^ R =
      X ^ R * ((R : ℚ) / X) * (1 - 2 * ((R : ℚ) / X)) := by ring
  have h1 : X ^ R ≤ X ^ R * (1 + 2 * ((R : ℚ) / X)) * (1 - (R : ℚ) / X) := by linarith
  have h2 : (1 + 2 * ((R : ℚ) / X)) * (X ^ R * (1 - (R : ℚ) / X)) ≤
      (1 + 2 * ((R : ℚ) / X)) * (X - 1) ^ R :=
    mul_le_mul_of_nonneg_left hH2 (by linarith)
  calc X ^ R ≤ X ^ R * (1 + 2 * ((R : ℚ) / X)) * (1 - (R : ℚ) / X) := h1
    _ = (1 + 2 * ((R : ℚ) / X)) * (X ^ R * (1 - (R : ℚ) / X)) := by ring
    _ ≤ (1 + 2 * ((R : ℚ) / X)) * (X - 1) ^ R := h2

/-- **Upper approximation** (Jones's inequality (1)): with `A = M (U + 1)`, `P = 2 M² U`,
`ρ = (U + 1)^{2R} / U^R` and `R ≤ M`, `ψ_A(2R + 1) / ψ_P(R + 1) ≤ ρ (1 + R / (2 M² U))`. -/
theorem yn_div_yn_le {A P M U R : ℕ} (hA : 1 < A) (hP : 1 < P) (hAe : A = M * (U + 1))
    (hPe : P = 2 * M ^ 2 * U) (hRM : R ≤ M) :
    (yn hA (2 * R + 1) : ℚ) / yn hP (R + 1) ≤
      ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 + R / (2 * M ^ 2 * (U : ℚ))) := by
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      simp at hAe
      omega
    · exact h
  have hU : 1 ≤ U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · subst h
      simp at hPe
      omega
    · exact h
  have hMQ : (1 : ℚ) ≤ M := by exact_mod_cast hM
  have hUQ : (1 : ℚ) ≤ U := by exact_mod_cast hU
  have hRMQ : (R : ℚ) ≤ M := by exact_mod_cast hRM
  have hM0 : (M : ℚ) ≠ 0 := by positivity
  have hU0 : (U : ℚ) ≠ 0 := by positivity
  have hAQ : (A : ℚ) = M * ((U : ℚ) + 1) := by
    rw [hAe]
    push_cast
    ring
  have hPQ : (P : ℚ) = 2 * M ^ 2 * U := by
    rw [hPe]
    push_cast
    ring
  have hP2 : (2 : ℚ) ≤ P := by
    have : 2 ≤ P := by omega
    exact_mod_cast this
  have hCu : (yn hA (2 * R + 1) : ℚ) ≤ (2 * (A : ℚ)) ^ (2 * R) := by
    exact_mod_cast yn_succ_le_pow hA (2 * R)
  have hKl : (4 * (M : ℚ) ^ 2 * U - 1) ^ R ≤ (yn hP (R + 1) : ℚ) := by
    have h2 : ((2 * P - 1 : ℕ) : ℚ) ^ R ≤ (yn hP (R + 1) : ℚ) := by
      exact_mod_cast pow_le_yn_succ hP R
    rw [cast_two_mul_sub_one P (by omega), hPQ] at h2
    have e : 2 * (2 * (M : ℚ) ^ 2 * U) - 1 = 4 * M ^ 2 * U - 1 := by ring
    rwa [e] at h2
  have hM2 : (1 : ℚ) ≤ (M : ℚ) ^ 2 := one_le_pow₀ hMQ
  have hM2U : (1 : ℚ) ≤ (M : ℚ) ^ 2 * U := one_le_mul_of_one_le_of_one_le hM2 hUQ
  have hX2 : (2 : ℚ) ≤ 4 * M ^ 2 * U := by linarith
  have hKpos : (0 : ℚ) < yn hP (R + 1) := by
    have hX1 : (0 : ℚ) < 4 * M ^ 2 * U - 1 := by linarith
    have := pow_pos hX1 R
    linarith
  have hMM : (M : ℚ) * 1 ≤ M * M := mul_le_mul_of_nonneg_left hMQ (by linarith)
  have hMU : (M : ℚ) ≤ M ^ 2 * U := by
    have h := le_mul_of_one_le_right (by positivity : (0 : ℚ) ≤ M ^ 2) hUQ
    linarith
  have hα1 : (R : ℚ) / (4 * M ^ 2 * U) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hα0 : (0 : ℚ) ≤ (R : ℚ) / (4 * M ^ 2 * U) := by positivity
  have hineq := pow_le_one_add_mul_sub_one_pow (4 * (M : ℚ) ^ 2 * U) hX2 R hα1 hα0
  have hRe : (R : ℚ) / (2 * M ^ 2 * (U : ℚ)) = 2 * ((R : ℚ) / (4 * M ^ 2 * U)) := by
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hCu' : (yn hA (2 * R + 1) : ℚ) ≤ (2 * (M * ((U : ℚ) + 1))) ^ (2 * R) := by
    rw [hAQ] at hCu
    exact hCu
  rw [two_mul_mul_add_one_pow_eq (M : ℚ) (U : ℚ) R hU0] at hCu'
  have hρ0 : (0 : ℚ) ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R := by positivity
  rw [hRe, div_le_iff₀ hKpos]
  calc (yn hA (2 * R + 1) : ℚ)
      ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (4 * M ^ 2 * U) ^ R := hCu'
    _ ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R *
          ((1 + 2 * ((R : ℚ) / (4 * M ^ 2 * U))) * (4 * (M : ℚ) ^ 2 * U - 1) ^ R) :=
        mul_le_mul_of_nonneg_left hineq hρ0
    _ ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 + 2 * ((R : ℚ) / (4 * M ^ 2 * U))) *
          (yn hP (R + 1) : ℚ) := by
        have hh : (0 : ℚ) ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R *
            (1 + 2 * ((R : ℚ) / (4 * M ^ 2 * U))) :=
          mul_nonneg hρ0 (by linarith)
        calc ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R *
              ((1 + 2 * ((R : ℚ) / (4 * M ^ 2 * U))) * (4 * (M : ℚ) ^ 2 * U - 1) ^ R)
            = ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R * (1 + 2 * ((R : ℚ) / (4 * M ^ 2 * U))) *
                (4 * (M : ℚ) ^ 2 * U - 1) ^ R := by ring
          _ ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R *
                (1 + 2 * ((R : ℚ) / (4 * M ^ 2 * U))) * (yn hP (R + 1) : ℚ) :=
                mul_le_mul_of_nonneg_left hKl hh

/-! ### Sufficiency -/

/-- With `A = M (U + 1)`, `P = 2 M² U`, `M, U ≥ 2`, `1 ≤ R` and `R + 1 ≤ P`, a solution of the
`P`-Pell equation of index at least `R + P` is more than twice `ψ_A(2R + 1)`. -/
theorem two_mul_yn_lt_yn {A P M U R k : ℕ} (hA : 1 < A) (hP : 1 < P) (hAe : A = M * (U + 1))
    (hPe : P = 2 * M ^ 2 * U) (hM : 2 ≤ M) (hU : 2 ≤ U) (hR : 1 ≤ R) (hRP : R + 1 ≤ P)
    (hk : R + P ≤ k) : 2 * yn hA (2 * R + 1) < yn hP k := by
  have h1 : 4 * A + 1 ≤ 2 * P := by
    rw [hAe, hPe]
    nlinarith [Nat.mul_le_mul hM (le_refl (M * U)), Nat.mul_le_mul_left (4 * M) hU]
  have h2 : 4 * A ≤ 2 * P - 1 := by omega
  have h3 : (4 * A) ^ (2 * R) ≤ (2 * P - 1) ^ (2 * R) := Nat.pow_le_pow_left h2 _
  have e : (4 * A) ^ (2 * R) = 4 ^ R * (2 * A) ^ (2 * R) := by
    rw [pow_mul, pow_mul, show (4 * A) ^ 2 = 4 * (2 * A) ^ 2 by ring, mul_pow]
  have h4 : 4 ≤ 4 ^ R := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have h5 : 4 * (2 * A) ^ (2 * R) ≤ 4 ^ R * (2 * A) ^ (2 * R) := Nat.mul_le_mul_right _ h4
  have h6 : yn hA (2 * R + 1) ≤ (2 * A) ^ (2 * R) := yn_succ_le_pow hA (2 * R)
  have h7 : (2 * P - 1) ^ (2 * R) ≤ yn hP (2 * R + 1) := pow_le_yn_succ hP (2 * R)
  have h8 : yn hP (2 * R + 1) ≤ yn hP k := (strictMono_y hP).monotone (by omega)
  have hpos : 0 < (2 * A) ^ (2 * R) := by positivity
  omega

/-- **The index of `K`** (sufficiency in Jones's Lemma 2.25): if `A = M (U + 1)`, `P = 2 M² U`,
`M = R Y` with `R ≥ 2`, `Y > 0`, `U ≥ 2`, `C = ψ_A(2R + 1)`, `(P² − 1) K² + 1` is a square,
`K = R + 1 + h (P − 1)` and `4 (C − K Y)² < K²`, then `K = ψ_P(R + 1)`. -/
theorem yn_eq_of_isSquare_of_sq_lt {A P M U R Y K C h : ℕ} (hA : 1 < A) (hP : 1 < P)
    (hAe : A = M * (U + 1)) (hPe : P = 2 * M ^ 2 * U) (hMe : M = R * Y) (hR : 2 ≤ R)
    (hY : 0 < Y) (hU : 2 ≤ U) (hC : yn hA (2 * R + 1) = C)
    (hsq : IsSquare (((P : ℤ) ^ 2 - 1) * K ^ 2 + 1)) (hK : (K : ℤ) = R + 1 + h * ((P : ℤ) - 1))
    (h3 : 4 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2) : yn hP (R + 1) = K := by
  have hY1 : 1 ≤ Y := hY
  have hM2 : 2 ≤ M := by
    rw [hMe]
    exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul hR hY1)
  have hMR : R ≤ M := by
    rw [hMe]
    exact le_trans (by norm_num : R ≤ R * 1) (Nat.mul_le_mul_left R hY1)
  have hPR : R + 3 ≤ P := by
    have h1 : M * 2 ≤ M * M := Nat.mul_le_mul_left M hM2
    have h2 : M * M * 2 ≤ M * M * U := Nat.mul_le_mul_left _ hU
    have e : P = M * M * U * 2 := by rw [hPe]; ring
    have h3 : M * M * 2 * 2 ≤ M * M * U * 2 := Nat.mul_le_mul_right 2 h2
    omega
  obtain ⟨k, hk⟩ := exists_yn_eq_of_isSquare hP hsq
  have hmod := yn_modEq_a_sub_one hP k
  rw [hk] at hmod
  have hcast : ((P - 1 : ℕ) : ℤ) = (P : ℤ) - 1 := by omega
  have hd1 : ((P - 1 : ℕ) : ℤ) ∣ (k : ℤ) - K := Nat.modEq_iff_dvd.1 hmod
  have hd : ((P - 1 : ℕ) : ℤ) ∣ (k : ℤ) - ((R + 1 : ℕ) : ℤ) := by
    have e : (k : ℤ) - ((R + 1 : ℕ) : ℤ) = ((k : ℤ) - K) + (h : ℤ) * ((P : ℤ) - 1) := by
      push_cast
      linear_combination hK
    rw [e, hcast]
    rw [hcast] at hd1
    exact dvd_add hd1 (dvd_mul_left _ _)
  have hm : (R + 1) % (P - 1) = k % (P - 1) := Nat.modEq_iff_dvd.2 hd
  have hlt1 : R + 1 < P - 1 := by omega
  have hkmod : k % (P - 1) = R + 1 := by rw [← hm, Nat.mod_eq_of_lt hlt1]
  have hdm := Nat.div_add_mod k (P - 1)
  rw [hkmod] at hdm
  rcases Nat.eq_zero_or_pos (k / (P - 1)) with ht | ht
  · rw [ht] at hdm
    have hRk : R + 1 = k := by omega
    rw [hRk]
    exact hk
  · exfalso
    have hk2 : 1 ≤ k / (P - 1) := ht
    have hmul : (P - 1) * 1 ≤ (P - 1) * (k / (P - 1)) := Nat.mul_le_mul_left _ hk2
    have hRPk : R + P ≤ k := by omega
    have hR1 : 1 ≤ R := by omega
    have hlt : 2 * yn hA (2 * R + 1) < yn hP k :=
      two_mul_yn_lt_yn hA hP hAe hPe hM2 hU hR1 (by omega) hRPk
    rw [hC, hk] at hlt
    have hKC : (2 : ℤ) * C < K := by exact_mod_cast hlt
    have hY1' : (1 : ℤ) ≤ Y := by exact_mod_cast hY
    have hK0 : (0 : ℤ) ≤ K := by positivity
    have hKY : (K : ℤ) * 1 ≤ K * Y := mul_le_mul_of_nonneg_left hY1' hK0
    have hD : (K : ℤ) < 2 * ((K : ℤ) * Y - C) := by linarith
    have h4 : (0 : ℤ) < (2 * ((K : ℤ) * Y - C) - K) * (2 * ((K : ℤ) * Y - C) + K) :=
      mul_pos (by linarith) (by linarith)
    linarith [h4, h3]

/-- Jones's inequality (3): if `A = M (U + 1)`, `P = 2 M² U`, `M = R Y`, `Y > 0`, `U > 0`,
`C = ψ_A(2R + 1)`, `K = ψ_P(R + 1)` and `4 (C − K Y)² < K²`, then `ρ < 2Y + 1`, that is,
`(U + 1)^{2R} < (2Y + 1) U^R`. -/
theorem add_one_pow_lt_of_sq_lt {A P M U R Y K C : ℕ} (hA : 1 < A) (hP : 1 < P)
    (hAe : A = M * (U + 1)) (hPe : P = 2 * M ^ 2 * U) (hMe : M = R * Y) (hY : 0 < Y)
    (hU : 0 < U) (hC : yn hA (2 * R + 1) = C) (hK : yn hP (R + 1) = K)
    (h3 : 4 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2) :
    (U + 1) ^ (2 * R) < (2 * Y + 1) * U ^ R := by
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hAe; omega)
  have hR : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at hMe; omega)
  have hY1 : 1 ≤ Y := hY
  have hU1 : 1 ≤ U := hU
  have hKpos : (0 : ℤ) < K := by
    by_contra hc
    have h0 : (K : ℤ) = 0 := by omega
    have hK2 : (K : ℤ) ^ 2 = 0 := by rw [h0]; ring
    have hX : (0 : ℤ) ≤ 4 * ((C : ℤ) - K * Y) ^ 2 := by positivity
    linarith
  have hab := abs_lt_of_sq_lt_sq' (a := 2 * ((C : ℤ) - K * Y)) (b := (K : ℤ))
    (by rw [show (2 * ((C : ℤ) - K * Y)) ^ 2 = 4 * ((C : ℤ) - K * Y) ^ 2 by ring]; exact h3)
    hKpos.le
  have h2' : -(K : ℤ) < 2 * ((C : ℤ) - K * Y) := hab.1
  have h2 : 2 * ((C : ℤ) - K * Y) < K := hab.2
  have hKq : (0 : ℚ) < K := by exact_mod_cast hKpos
  have hdiv : (C : ℚ) / K < Y + 1 / 2 := by
    rw [div_lt_iff₀ hKq]
    have h2q : 2 * ((C : ℚ) - K * Y) < K := by exact_mod_cast h2
    linarith
  have hi := le_yn_div_yn (R := R) hA hP hAe hPe
  rw [hC, hK] at hi
  have hUq : (1 : ℚ) ≤ U := by exact_mod_cast hU1
  have hUpos : (0 : ℚ) < U := by linarith
  have hMq : (M : ℚ) = R * Y := by exact_mod_cast hMe
  have hYq : (1 : ℚ) ≤ Y := by exact_mod_cast hY1
  have hRq : (0 : ℚ) ≤ R := by positivity
  have hRpos : (0 : ℚ) < R := by exact_mod_cast hR
  have hYU : (2 : ℚ) ≤ Y * ((U : ℚ) + 1) := by
    have := mul_le_mul_of_nonneg_right hYq (by linarith : (0 : ℚ) ≤ (U : ℚ) + 1)
    linarith
  have hx : (R : ℚ) / (M * ((U : ℚ) + 1)) ≤ 1 / 2 := by
    rw [hMq, div_le_iff₀ (mul_pos (mul_pos hRpos (by linarith)) (by linarith))]
    have := mul_le_mul_of_nonneg_left hYU hRq
    linarith
  have hUR : (0 : ℚ) < (U : ℚ) ^ R := pow_pos hUpos R
  set ρ : ℚ := ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have h5 : ρ / 2 ≤ ρ * (1 - (R : ℚ) / (M * ((U : ℚ) + 1))) := by
    have := mul_le_mul_of_nonneg_left
      (show (1 / 2 : ℚ) ≤ 1 - (R : ℚ) / (M * ((U : ℚ) + 1)) by linarith) hρ0
    linarith
  have h6 : ρ < 2 * Y + 1 := by linarith
  rw [hρdef, div_lt_iff₀ hUR] at h6
  exact_mod_cast h6

/-- Two approximations of Jones's inequalities (1), (2), for `M = R Y` with `R, Y, U ≥ 1`: a
quotient `q` with `ρ (1 − R / (M (U + 1))) ≤ q ≤ ρ (1 + R / (2 M² U))` satisfies
`|q − ρ| ≤ ρ / (Y (U + 1))`. -/
private theorem abs_sub_le_of_approx (R Y U M : ℕ) (hMe : M = R * Y) (hR : 1 ≤ R) (hY : 1 ≤ Y)
    (hU : 1 ≤ U) (q ρ : ℚ) (hρ : 0 ≤ ρ)
    (hlo : ρ * (1 - (R : ℚ) / ((M : ℚ) * ((U : ℚ) + 1))) ≤ q)
    (hhi : q ≤ ρ * (1 + (R : ℚ) / (2 * (M : ℚ) ^ 2 * (U : ℚ)))) :
    |q - ρ| ≤ ρ * (1 / ((Y : ℚ) * ((U : ℚ) + 1))) := by
  have hRQ : (1 : ℚ) ≤ R := by exact_mod_cast hR
  have hYQ : (1 : ℚ) ≤ Y := by exact_mod_cast hY
  have hUQ : (1 : ℚ) ≤ U := by exact_mod_cast hU
  have hR0 : (0 : ℚ) < R := by linarith
  have hY0 : (0 : ℚ) < Y := by linarith
  have hU0 : (0 : ℚ) < U := by linarith
  have hU1 : (0 : ℚ) < (U : ℚ) + 1 := by linarith
  have hMq : (M : ℚ) = R * Y := by
    rw [hMe]
    push_cast
    ring
  have hRY : (1 : ℚ) ≤ R * Y := one_le_mul_of_one_le_of_one_le hRQ hYQ
  have hRY0 : (0 : ℚ) < R * Y := by linarith
  have hD1 : (0 : ℚ) < (R : ℚ) * Y * ((U : ℚ) + 1) := mul_pos hRY0 hU1
  have hD2 : (0 : ℚ) < 2 * ((R : ℚ) * Y) ^ 2 * U :=
    mul_pos (mul_pos two_pos (pow_pos hRY0 2)) hU0
  have hD3 : (0 : ℚ) < (Y : ℚ) * ((U : ℚ) + 1) := mul_pos hY0 hU1
  have e1 : (R : ℚ) / ((M : ℚ) * ((U : ℚ) + 1)) = 1 / ((Y : ℚ) * ((U : ℚ) + 1)) := by
    rw [hMq, div_eq_div_iff hD1.ne' hD3.ne']
    ring
  have hU2 : (U : ℚ) + 1 ≤ 2 * (R * Y) * U := by
    have h := mul_le_mul_of_nonneg_right hRY hU0.le
    linarith
  have e2 : (R : ℚ) / (2 * (M : ℚ) ^ 2 * (U : ℚ)) ≤ 1 / ((Y : ℚ) * ((U : ℚ) + 1)) := by
    rw [hMq, div_le_div_iff₀ hD2 hD3]
    have h := mul_le_mul_of_nonneg_left hU2 hRY0.le
    linarith
  rw [e1] at hlo
  have hhi' : q ≤ ρ * (1 + 1 / ((Y : ℚ) * ((U : ℚ) + 1))) := by
    have h := mul_le_mul_of_nonneg_left e2 hρ
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- If `4 (C − K Y)² < K²` and `K > 0`, then `|C / K − Y| < 1 / 2`. -/
private theorem abs_div_sub_lt_half_of_sq_lt (C K Y : ℚ) (hK : 0 < K)
    (h : 4 * (C - K * Y) ^ 2 < K ^ 2) : |C / K - Y| < 1 / 2 := by
  have hK0 : K ≠ 0 := hK.ne'
  have hd : |C - K * Y| < K / 2 := abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  have e : C / K - Y = (C - K * Y) / K := by field_simp
  rw [e, abs_div, abs_of_pos hK, div_lt_iff₀ hK]
  linarith

/-- **Sufficiency in Jones's Lemma 2.25**: if `A = M (U + 1)`, `P = 2 M² U`, `M = R Y`, `Y > 0`,
`U > 4^{R+1}`, `C = ψ_A(2R + 1)`, `K = ψ_P(R + 1)` and `4 (C − K Y)² < K²`, then `Y` is the
integer part of `(U + 1)^{2R} / U^R`, so `Y ≡ C(2R, R) (mod U)`. -/
theorem modEq_centralBinom_of_sq_lt {A P M U R Y K C : ℕ} (hA : 1 < A) (hP : 1 < P)
    (hAe : A = M * (U + 1)) (hPe : P = 2 * M ^ 2 * U) (hMe : M = R * Y) (hY : 0 < Y)
    (hU : 4 * 4 ^ R < U) (hC : yn hA (2 * R + 1) = C) (hK : yn hP (R + 1) = K)
    (h3 : 4 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2) : Y ≡ R.centralBinom [MOD U] := by
  have hU0 : 0 < U := (Nat.zero_le _).trans_lt hU
  obtain ⟨I, F, hI, -, hImod, hF⟩ := Nat.exists_add_one_pow_two_mul_eq hU0 R
  suffices hYI : Y = I by
    rw [hYI]
    exact hImod
  have hR : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h
      have hM0 : M = 0 := by simpa using hMe
      subst hM0
      simp at hAe
      omega
    · exact h
  have h4R : 4 ≤ 4 ^ R := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hU17 : 17 ≤ U := by linarith only [hU, h4R]
  have hRM : R ≤ M := by
    rw [hMe]
    exact Nat.le_mul_of_pos_right R hY
  have hKpos : 0 < K := by
    rw [← hK]
    exact lt_of_lt_of_le (pow_pos (Nat.sub_pos_of_lt (by linarith only [hP] : 1 < 2 * P)) R)
      (pow_le_yn_succ hP R)
  have hlt := add_one_pow_lt_of_sq_lt hA hP hAe hPe hMe hY hU0 hC hK h3
  have hi := le_yn_div_yn (R := R) hA hP hAe hPe
  have hh := yn_div_yn_le (R := R) hA hP hAe hPe hRM
  rw [hC, hK] at hi hh
  have hUQ0 : (0 : ℚ) < U := by exact_mod_cast hU0
  have hUR : (0 : ℚ) < (U : ℚ) ^ R := pow_pos hUQ0 R
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hKpos
  have hρ0 : (0 : ℚ) ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R := by positivity
  have hq := abs_sub_le_of_approx R Y U M hMe hR hY (Nat.le_trans (by norm_num) hU17) ((C : ℚ) / K)
    (((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R) hρ0 hi hh
  have hltQ : ((U : ℚ) + 1) ^ (2 * R) < (2 * Y + 1) * (U : ℚ) ^ R := by
    exact_mod_cast hlt
  have hIQ : ((U : ℚ) + 1) ^ (2 * R) = (U : ℚ) ^ R * I + F := by exact_mod_cast hI
  have hFQ : (F : ℚ) * U < 4 ^ R * (U : ℚ) ^ R := by exact_mod_cast hF
  have h4U : (4 : ℚ) * 4 ^ R < U := by exact_mod_cast hU
  have h3q : 4 * ((C : ℚ) - K * Y) ^ 2 < (K : ℚ) ^ 2 := by exact_mod_cast h3
  have hA1 : |(C : ℚ) / K - Y| < 1 / 2 := abs_div_sub_lt_half_of_sq_lt _ _ _ hKQ h3q
  have hρlt : ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R < 2 * Y + 1 := by
    rw [div_lt_iff₀ hUR]
    exact hltQ
  set ρ : ℚ := ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R with hρdef
  have hρU : ρ * (U : ℚ) ^ R = (U : ℚ) ^ R * I + F := by
    rw [hρdef, div_mul_cancel₀ _ hUR.ne']
    exact hIQ
  have hs : (ρ - I) * (U : ℚ) ^ R = F := by linear_combination hρU
  have hs0 : 0 ≤ ρ - I := by
    have h1 : (0 : ℚ) * (U : ℚ) ^ R ≤ (ρ - I) * (U : ℚ) ^ R := by
      rw [zero_mul, hs]
      positivity
    exact le_of_mul_le_mul_right h1 hUR
  have h4F : 4 * (F : ℚ) < (U : ℚ) ^ R := by
    have h2 : 4 * (4 : ℚ) ^ R * (U : ℚ) ^ R < U * (U : ℚ) ^ R :=
      mul_lt_mul_of_pos_right h4U hUR
    have h1 : (4 * (F : ℚ)) * U < (U : ℚ) ^ R * U := by linarith only [hFQ, h2]
    exact lt_of_mul_lt_mul_right h1 hUQ0.le
  have hsl : ρ - I < 1 / 4 := by
    have h1 : (4 * (ρ - I)) * (U : ℚ) ^ R < 1 * (U : ℚ) ^ R := by linarith only [hs, h4F]
    have h2 := lt_of_mul_lt_mul_right h1 hUR.le
    linarith only [h2]
  have hYU : 18 * (Y : ℚ) ≤ Y * ((U : ℚ) + 1) := by
    have hY1 : (1 : ℚ) ≤ Y := by exact_mod_cast hY
    have hU18 : (18 : ℚ) ≤ (U : ℚ) + 1 := by
      have hU17Q : (17 : ℚ) ≤ U := by exact_mod_cast hU17
      linarith only [hU17Q]
    have h := mul_le_mul_of_nonneg_left hU18 (Nat.cast_nonneg Y)
    linarith only [h]
  have hYpos : (0 : ℚ) < Y * ((U : ℚ) + 1) := by
    have hY0 : (0 : ℚ) < Y := by exact_mod_cast hY
    exact mul_pos hY0 (by positivity)
  have hY1 : (1 : ℚ) ≤ Y := by exact_mod_cast hY
  have ht : ρ * (1 / ((Y : ℚ) * ((U : ℚ) + 1))) < 1 / 4 := by
    rw [mul_one_div, div_lt_iff₀ hYpos]
    linarith only [hρlt, hYU, hY1]
  have hd := abs_lt.1 (lt_of_le_of_lt hq ht)
  have hd1 := abs_lt.1 hA1
  have hzU : (((Y : ℤ) - I : ℤ) : ℚ) < ((1 : ℤ) : ℚ) := by
    push_cast
    linarith only [hd.1, hd.2, hd1.1, hd1.2, hs0, hsl]
  have hzL : ((-1 : ℤ) : ℚ) < (((Y : ℤ) - I : ℤ) : ℚ) := by
    push_cast
    linarith only [hd.1, hd.2, hd1.1, hd1.2, hs0, hsl]
  have hz1 := Int.cast_lt.mp hzU
  have hz2 := Int.cast_lt.mp hzL
  have hz : (Y : ℤ) = I := by linarith only [hz1, hz2]
  exact_mod_cast hz

/-! ### Necessity -/

/-- If `|C / K − Y| < 1 / 4` and `K > 0`, then `16 (C − K Y)² < K²`. -/
private theorem sixteen_mul_sq_lt_of_abs_div_sub_lt (C K Y : ℚ) (hK : 0 < K)
    (h : |C / K - Y| < 1 / 4) : 16 * (C - K * Y) ^ 2 < K ^ 2 := by
  have hK0 : K ≠ 0 := hK.ne'
  have e : C / K - Y = (C - K * Y) / K := by field_simp
  rw [e, abs_div, abs_of_pos hK, div_lt_iff₀ hK] at h
  have h4 : 0 < K / 4 := by linarith
  have hsq : (C - K * Y) ^ 2 < (K / 4) ^ 2 := by
    rw [sq_lt_sq, abs_of_pos h4]
    linarith
  nlinarith

/-- **Necessity in Jones's Lemma 2.25**: if `(U + 1)^{2R} = U^R Y + F` with `F U < 4^R U^R`,
`Y > 0` and `U ≥ 8 · 4^R`, and `A = M (U + 1)`, `P = 2 M² U`, `M = R Y`, `C = ψ_A(2R + 1)`,
`K = ψ_P(R + 1)`, then `|C / K − Y| < 1/4`, that is, `16 (C − K Y)² < K²`. -/
theorem sixteen_mul_sq_lt {A P M U R Y K C F : ℕ} (hA : 1 < A) (hP : 1 < P)
    (hAe : A = M * (U + 1)) (hPe : P = 2 * M ^ 2 * U) (hMe : M = R * Y) (hY : 0 < Y)
    (hU : 8 * 4 ^ R ≤ U) (hI : (U + 1) ^ (2 * R) = U ^ R * Y + F) (hF : F * U < 4 ^ R * U ^ R)
    (hC : yn hA (2 * R + 1) = C) (hK : yn hP (R + 1) = K) :
    16 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2 := by
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hR : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h
      have hM0 : M = 0 := by simpa using hMe
      subst hM0
      simp at hAe
      omega
    · exact h
  have h4R : 4 ≤ 4 ^ R := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hU32 : 32 ≤ U := by omega
  have hRM : R ≤ M := by
    rw [hMe]
    exact Nat.le_mul_of_pos_right R hY
  have hKpos : 0 < K := by
    rw [← hK]
    exact lt_of_lt_of_le (pow_pos (by omega) R) (pow_le_yn_succ hP R)
  have hi := le_yn_div_yn (R := R) hA hP hAe hPe
  have hh := yn_div_yn_le (R := R) hA hP hAe hPe hRM
  rw [hC, hK] at hi hh
  have hUQ0 : (0 : ℚ) < U := by exact_mod_cast hU0
  have hUR : (0 : ℚ) < (U : ℚ) ^ R := pow_pos hUQ0 R
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hKpos
  have hρ0 : (0 : ℚ) ≤ ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R := by positivity
  have hq := abs_sub_le_of_approx R Y U M hMe hR hY (Nat.le_trans (by norm_num) hU32) ((C : ℚ) / K)
    (((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R) hρ0 hi hh
  have hIQ : ((U : ℚ) + 1) ^ (2 * R) = (U : ℚ) ^ R * Y + F := by exact_mod_cast hI
  have hFQ : (F : ℚ) * U < 4 ^ R * (U : ℚ) ^ R := by exact_mod_cast hF
  have h8U : (8 : ℚ) * 4 ^ R ≤ U := by exact_mod_cast hU
  have hY1 : (1 : ℚ) ≤ Y := by exact_mod_cast hY
  have hYpos : (0 : ℚ) < Y * ((U : ℚ) + 1) := mul_pos (by linarith) (by positivity)
  set ρ : ℚ := ((U : ℚ) + 1) ^ (2 * R) / (U : ℚ) ^ R with hρdef
  have hρU : ρ * (U : ℚ) ^ R = (U : ℚ) ^ R * Y + F := by
    rw [hρdef, div_mul_cancel₀ _ hUR.ne']
    exact hIQ
  have hs : (ρ - Y) * (U : ℚ) ^ R = F := by linear_combination hρU
  have hs0 : 0 ≤ ρ - Y := by
    have h1 : (0 : ℚ) * (U : ℚ) ^ R ≤ (ρ - Y) * (U : ℚ) ^ R := by
      rw [zero_mul, hs]
      positivity
    exact le_of_mul_le_mul_right h1 hUR
  have h8F : 8 * (F : ℚ) < (U : ℚ) ^ R := by
    have h2 : 8 * (4 : ℚ) ^ R * (U : ℚ) ^ R ≤ U * (U : ℚ) ^ R :=
      mul_le_mul_of_nonneg_right h8U hUR.le
    have h1 : (8 * (F : ℚ)) * U < (U : ℚ) ^ R * U := by linarith
    exact lt_of_mul_lt_mul_right h1 hUQ0.le
  have hsl : ρ - Y < 1 / 8 := by
    have h1 : (8 * (ρ - Y)) * (U : ℚ) ^ R < 1 * (U : ℚ) ^ R := by linarith
    have h2 := lt_of_mul_lt_mul_right h1 hUR.le
    linarith
  have hYU : 33 * (Y : ℚ) ≤ Y * ((U : ℚ) + 1) := by
    have hU33 : (33 : ℚ) ≤ (U : ℚ) + 1 := by
      have hU32Q : (32 : ℚ) ≤ U := by exact_mod_cast hU32
      linarith
    have h := mul_le_mul_of_nonneg_left hU33 (by linarith : (0 : ℚ) ≤ Y)
    linarith
  have ht : ρ * (1 / ((Y : ℚ) * ((U : ℚ) + 1))) < 1 / 8 := by
    rw [mul_one_div, div_lt_iff₀ hYpos]
    linarith
  have hd := abs_lt.1 (lt_of_le_of_lt hq ht)
  have hfin : |(C : ℚ) / K - Y| < 1 / 4 :=
    abs_lt.2 ⟨by linarith [hd.1, hd.2, hs0, hsl], by linarith [hd.2, hsl]⟩
  have hfin2 : 16 * ((C : ℚ) - K * Y) ^ 2 < (K : ℚ) ^ 2 :=
    sixteen_mul_sq_lt_of_abs_div_sub_lt _ _ _ hKQ hfin
  exact_mod_cast hfin2

end Pell
