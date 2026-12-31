/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.CentralBinomDvd
public import Mrdp.NumberTheory.PellMatiyasevic.StepDown
public import Mathlib.Data.Nat.Prime.Basic

/-!
# `N² ∣ C(2R, R)` and powers of `2` through the Pell equation (Jones (1982), Lemma 2.25)

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §2, expresses
"`N²` divides the central binomial coefficient `C(2R, R)` and `b` is a power of `2`" by equations
between unknowns, among them the solutions of two Pell equations. This file proves his Lemma 2.25
in the form with (B8′) of §3, and the two estimates behind it, which Lemma 2.26
(`Mrdp.Jones.Pell.EqPow`) uses as well. The approximation of `(U + 1)^{2R} / U^R` by a quotient of
solutions of Pell equations is in `Mrdp.NumberTheory.Dioph.CentralBinomDvd`.

## Conventions

* As in `Mrdp.Jones.Pell.StepDown`, Jones's `ψ_A(n)`, `χ_A(n)` are `Pell.yn`, `Pell.xn`; unknowns
  are natural numbers, and equations with a sign are stated in `ℤ`. "`b` pow 2" is
  `∃ k, b = 2 ^ k`; `C(2R, R)` is `Nat.centralBinom R`.
* Jones's rational inequality (B3), `((C/K) − Y)² < 1/4`, is stated as `q (C − K Y)² < K²` with a
  parameter `4 ≤ q ≤ 16`: `q = 4` is (B3); `q = 16` is the sharper bound `|C/K − Y| < 1/4` of
  the necessity proof (p. 558), which the stacked inequality (B3′) of §3 needs.

## Main statements

* `Mrdp.Jones.sq_dvd_centralBinom_and_eq_two_pow_iff`: Lemma 2.25 with (B8′).
-/

@[expose] public section

namespace Mrdp.Jones

/-! ### The two estimates -/

/-- `2 ^ (3 (2R + 1)) = 8 · 64 ^ R`. -/
private theorem two_pow_three_mul_two_mul_succ_eq (R : ℕ) : 2 ^ (3 * (2 * R + 1)) = 8 * 64 ^ R := by
  rw [pow_mul, pow_succ, pow_mul]
  norm_num
  ring

/-- `2 ^ (2R + 1) = 2 · 4 ^ R`. -/
private theorem two_pow_two_mul_succ_eq (R : ℕ) : 2 ^ (2 * R + 1) = 2 * 4 ^ R := by
  rw [pow_succ, pow_mul, mul_comm]
  norm_num

/-- **The common sufficiency part of Lemmas 2.25 and 2.26**: from (B1)–(B6), (B9), (B10), (B14)
and `4 (C − K Y)² < K²` (with `R, N ≥ 8`, `b ≤ N`, `s, w > 0`) it follows that `A` is large
(`8^{2R+1} < A`, `(bw)³ < A`, `U^R < A`, `N ≤ U`) and that `bw = 2^{2R+1}` implies
`N² ∣ C(2R, R)`. -/
theorem sq_dvd_centralBinom_of_pell_data {N R b A C K M P U Y h s w : ℕ} (hR : 8 ≤ R)
    (hN : 8 ≤ N) (hbN : b ≤ N) (hs : 0 < s) (hw : 0 < w) (hP : P = 2 * M ^ 2 * U)
    (hsq : IsSquare (((P : ℤ) ^ 2 - 1) * K ^ 2 + 1))
    (h3 : 4 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2) (hK : (K : ℤ) = R + 1 + h * ((P : ℤ) - 1))
    (hM : M = R * Y) (hA : A = M * (U + 1)) (hU : U = N ^ 2 * w) (hY : Y = N ^ 2 * s)
    (hA1 : 1 < A) (hC : Pell.yn hA1 (2 * R + 1) = C) :
    2 ^ (3 * (2 * R + 1)) < A ∧ (b * w) ^ 3 < A ∧ U ^ R < A ∧ N ≤ U ∧
      (b * w = 2 ^ (2 * R + 1) → N ^ 2 ∣ R.centralBinom) := by
  have hN1 : 1 ≤ N := by omega
  have hwpos : 1 ≤ w := hw
  have hNN2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have hN64 : 64 ≤ N ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hN 2)
  have hUw : N ^ 2 ≤ U := by
    rw [hU]
    have := Nat.mul_le_mul_left (N ^ 2) hwpos
    linarith
  have hU64 : 64 ≤ U := le_trans hN64 hUw
  have hYpos : 0 < Y := by rw [hY]; exact Nat.mul_pos (pow_pos (by omega) 2) hs
  have hY64 : 64 ≤ Y := by
    rw [hY]
    have := Nat.mul_le_mul_left (N ^ 2) (show 1 ≤ s from hs)
    linarith
  have hM0 : 0 < M := by rw [hM]; exact Nat.mul_pos (by omega) hYpos
  have hP1 : 1 < P := by
    have := Nat.mul_pos (pow_pos hM0 2) (show 0 < U by omega)
    rw [hP]
    linarith
  have hK1 : Pell.yn hP1 (R + 1) = K :=
    Pell.yn_eq_of_isSquare_of_sq_lt hA1 hP1 hA hP hM (by omega) hYpos (by omega) hC hsq hK h3
  have hlt := Pell.add_one_pow_lt_of_sq_lt hA1 hP1 hA hP hM hYpos (by omega) hC hK1 h3
  have hsq2 : U ^ R * U ^ R ≤ (U + 1) ^ (2 * R) := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hUlt : U ^ R < 2 * Y + 1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hsq2 hlt) (Nat.zero_le _)
  have hUR2Y : U ^ R ≤ 2 * Y := by omega
  have hAeq : A = R * Y * (U + 1) := by rw [hA, hM]
  have hR8Y : 8 * Y ≤ R * Y := Nat.mul_le_mul_right Y hR
  have hRYU : R * Y * 65 ≤ A := by rw [hAeq]; exact Nat.mul_le_mul_left _ (by omega)
  have hUA : U ^ R < A := by linarith
  have h5 : (b * w) ^ 3 < A := by
    have hbwU : b * w ≤ U := by
      rw [hU]
      calc b * w ≤ N * w := Nat.mul_le_mul_right w hbN
        _ ≤ N ^ 2 * w := Nat.mul_le_mul_right w hNN2
    calc (b * w) ^ 3 ≤ U ^ 3 := Nat.pow_le_pow_left hbwU 3
      _ ≤ U ^ R := Nat.pow_le_pow_right (by omega) (by omega)
      _ < A := hUA
  have h6 : 2 ^ (3 * (2 * R + 1)) < A := by
    have h64U : 64 ^ R ≤ U ^ R := Nat.pow_le_pow_left hU64 R
    rw [two_pow_three_mul_two_mul_succ_eq]
    linarith
  refine ⟨h6, h5, hUA, le_trans hNN2 hUw, ?_⟩
  intro hbw
  have h4pos : 0 < 4 ^ R := by positivity
  have hNbw : N * (b * w) ≤ U := by
    rw [hU]
    calc N * (b * w) = (N * b) * w := by ring
      _ ≤ (N * N) * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left N hbN)
      _ = N ^ 2 * w := by ring
  rw [hbw, two_pow_two_mul_succ_eq] at hNbw
  have hN8 : 8 * (2 * 4 ^ R) ≤ N * (2 * 4 ^ R) := Nat.mul_le_mul_right _ hN
  have hU4 : 4 * 4 ^ R < U := by linarith
  have hmod := Pell.modEq_centralBinom_of_sq_lt hA1 hP1 hA hP hM hYpos hU4 hC hK1 h3
  have hdU : N ^ 2 ∣ U := ⟨w, hU⟩
  have hdY : N ^ 2 ∣ Y := ⟨s, hY⟩
  exact (hmod.dvd_iff hdU).1 hdY

/-- **The common necessity part of Lemmas 2.25 and 2.26**: let `R, N ≥ 8`, `b ≤ R, N`,
`N² ∣ C(2R, R)` and `b` a power of `2`. Then there are `w` with `bw = 2^{2R+1}`, `U = N² w`, and
`Y`, the integer part of `(U + 1)^{2R} / U^R` (Lemma 2.24), such that with `M = RY`, `A = M(U + 1)`,
`P = 2M²U`, `C = ψ_A(2R + 1)` and `K = ψ_P(R + 1)` the conditions (B2), (B3) with `16`, (B4) with
`h > 0` and `Y = N² s` hold, and `A` is large. -/
theorem exists_pell_data_of_sq_dvd_centralBinom {N R b : ℕ} (hR : 8 ≤ R) (hN : 8 ≤ N) (hbR : b ≤ R)
    (hbN : b ≤ N) (hdvd : N ^ 2 ∣ R.centralBinom) (hb : ∃ k, b = 2 ^ k) :
    ∃ A C K M P U Y h s w : ℕ, 0 < h ∧ 0 < s ∧ 0 < w ∧ b * w = 2 ^ (2 * R + 1) ∧
      P = 2 * M ^ 2 * U ∧ M = R * Y ∧ A = M * (U + 1) ∧ U = N ^ 2 * w ∧ Y = N ^ 2 * s ∧
      (∃ hA : 1 < A, Pell.yn hA (2 * R + 1) = C) ∧
      IsSquare (((P : ℤ) ^ 2 - 1) * K ^ 2 + 1) ∧ 16 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2 ∧
      (K : ℤ) = R + 1 + h * ((P : ℤ) - 1) ∧
      2 ^ (3 * (2 * R + 1)) < A ∧ U ^ R < A ∧ N ≤ U := by
  obtain ⟨k, rfl⟩ := hb
  have hkR : k < R := Nat.lt_two_pow_self.trans_le hbR
  have hbw : 2 ^ k * 2 ^ (2 * R + 1 - k) = 2 ^ (2 * R + 1) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hwpos : 0 < 2 ^ (2 * R + 1 - k) := by positivity
  generalize 2 ^ (2 * R + 1 - k) = w at hbw hwpos
  have hNN2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  obtain ⟨U, hU⟩ : ∃ U, U = N ^ 2 * w := ⟨_, rfl⟩
  have hU64 : 64 ≤ U := by
    have h1 : 64 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
    have h2 := Nat.le_mul_of_pos_right (N ^ 2) hwpos
    omega
  have hNU : N ≤ U := hU ▸ hNN2.trans (Nat.le_mul_of_pos_right _ hwpos)
  have hUpos : 0 < U := by omega
  obtain ⟨Y, F, hI, hYU, hYc, hF⟩ := Nat.exists_add_one_pow_two_mul_eq hUpos R
  have hYpos : 0 < Y := (pow_pos hUpos R).trans_le hYU
  obtain ⟨M, hM⟩ : ∃ M, M = R * Y := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = M * (U + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * M ^ 2 * U := ⟨_, rfl⟩
  have hM0 : 0 < M := hM ▸ Nat.mul_pos (by omega) hYpos
  -- `A` is larger than `U ^ R` and `64 ^ R`
  have hRYU : R * Y * 65 ≤ A := by rw [hA, hM]; exact Nat.mul_le_mul_left _ (by omega)
  have hRY8 : 8 * Y ≤ R * Y := Nat.mul_le_mul_right Y hR
  have hUR : U ^ R < A := by omega
  have h6 : 2 ^ (3 * (2 * R + 1)) < A := by
    have : 64 ^ R ≤ U ^ R := Nat.pow_le_pow_left hU64 R
    rw [two_pow_three_mul_two_mul_succ_eq]
    omega
  have hA1 : 1 < A := (Nat.one_le_pow R U hUpos).trans_lt hUR
  have hP1 : 1 < P := by
    have := Nat.mul_pos (pow_pos hM0 2) hUpos
    rw [hP, mul_assoc]
    omega
  -- `K = ψ_P(R + 1)` satisfies (B4)
  obtain ⟨h, hK, hh⟩ := Pell.exists_yn_eq_add_mul hP1 (R + 1)
  -- `N ^ 2` divides `Y ≡ C(2R, R)` modulo `U`
  obtain ⟨s, hs⟩ : N ^ 2 ∣ Y := (hYc.dvd_iff ⟨w, hU⟩).2 hdvd
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hU8 : 8 * 4 ^ R ≤ U := by
    have h1 : N * (2 ^ k * w) ≤ U := by
      rw [hU, sq, ← mul_assoc]
      exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left N hbN)
    rw [hbw, two_pow_two_mul_succ_eq] at h1
    have h2 : 8 * (2 * 4 ^ R) ≤ N * (2 * 4 ^ R) := Nat.mul_le_mul_right _ hN
    omega
  exact ⟨A, _, _, M, P, U, Y, h, s, w, hh (by omega), hs0, hwpos, hbw, hP, hM, hA, hU, hs,
    ⟨hA1, rfl⟩, Pell.isSquare_yn hP1 (R + 1),
    Pell.sixteen_mul_sq_lt hA1 hP1 hA hP hM hYpos hU8 hI hF rfl rfl, mod_cast hK, h6, hUR, hNU⟩

/-! ### Lemma 2.25 -/

/-- The bound `2R + 2 + 2^{2R+1} ≤ A` from `2^{3(2R+1)} < A`: with `T = 2^{2R+1}` one has
`T ≥ 2R + 2` and `T³ ≥ T + 2R + 2`. -/
theorem add_two_pow_le_of_two_pow_three_mul_lt {R A : ℕ} (h6 : 2 ^ (3 * (2 * R + 1)) < A) :
    2 * R + 2 + 2 ^ (2 * R + 1) ≤ A := by
  have hT : 2 * R + 1 < 2 ^ (2 * R + 1) := Nat.lt_two_pow_self
  have e : 2 ^ (3 * (2 * R + 1)) = (2 ^ (2 * R + 1)) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm (2 * R + 1) 3]
  rw [e] at h6
  generalize 2 ^ (2 * R + 1) = T at hT h6 ⊢
  have hT2 : 2 ≤ T := by omega
  have h1 : 2 * T ≤ T * T := Nat.mul_le_mul_right T hT2
  have h2 : T * T * 2 ≤ T * T * T := Nat.mul_le_mul_left (T * T) hT2
  have h3 : T ^ 3 = T * T * T := by ring
  omega

/-- **Jones (1982), Lemma 2.25 with (B8′)** (the form used in §3 for (3.14)): for `R ≥ 8`,
`N ≥ 8`, `R ≥ b` and `N ≥ b`, `N² ∣ C(2R, R)` and `b` is a power of `2` if and only if there
are positive `h, s, w, φ` and natural `A, B′, C, K, M, P, U, V, W, Y` with (B1)–(B7), (B8′),
(B9)–(B14). Here (B3) is `q (C − KY)² < K²`, for any `4 ≤ q ≤ 16`: `q = 4` is Jones's (B3);
`q = 16` is the bound `|C/K − Y| < 1/4` of the necessity proof (p. 558), which the stacked
inequality (B3′) of §3 needs.

The sufficiency direction feeds `sq_dvd_centralBinom_of_pell_data` and `Pell.eq_pow_iff_dvd`,
which force `W = 2^{2R+1}` and then `b = 2^i`. The necessity direction takes `U = N²w`, the
approximation `Y` of Lemma 2.24 and `exists_pell_data_of_sq_dvd_centralBinom`. -/
theorem sq_dvd_centralBinom_and_eq_two_pow_iff {N R b q : ℕ} (hR : 8 ≤ R) (hN : 8 ≤ N)
    (hbR : b ≤ R) (hbN : b ≤ N) (hq4 : 4 ≤ q) (hq16 : q ≤ 16) :
    N ^ 2 ∣ R.centralBinom ∧ (∃ k, b = 2 ^ k) ↔
      ∃ (A B' C K M P U V W Y h s w φ : ℕ), 0 < h ∧ 0 < s ∧ 0 < w ∧ 0 < φ ∧
        P = 2 * M ^ 2 * U ∧                                          -- (B1)
        IsSquare (((P : ℤ) ^ 2 - 1) * K ^ 2 + 1) ∧                   -- (B2)
        (q : ℤ) * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2 ∧              -- (B3)
        (K : ℤ) = R + 1 + h * ((P : ℤ) - 1) ∧                        -- (B4)
        M = R * Y ∧                                                  -- (B5)
        A = M * (U + 1) ∧                                            -- (B6)
        B' = 2 * R + 1 ∧                                             -- (B7)
        C = B' + W + φ ∧                                             -- (B8′)
        U = N ^ 2 * w ∧                                              -- (B9)
        Y = N ^ 2 * s ∧                                              -- (B10)
        W = b * w ∧                                                  -- (B11)
        V = 2 ∧                                                      -- (B12)
        (2 * A * V - (V : ℤ) ^ 2 - 1) ∣
          ((V : ℤ) ^ 2 - 1) * W * C - V * ((W : ℤ) ^ 2 - 1) ∧         -- (B13)
        ∃ hA : 1 < A, Pell.yn hA B' = C := by                        -- (B14)
  constructor
  · rintro ⟨hdvd, hb⟩
    obtain ⟨A, C, K, M, P, U, Y, h, s, w, hh, hs, hw, hbw, hP, hM, hA, hU, hY, ⟨hA1, hC⟩, hsq, h16,
      hK, h6, -, -⟩ := exists_pell_data_of_sq_dvd_centralBinom hR hN hbR hbN hdvd hb
    have hWa : (b * w) ^ 3 < A := by
      rwa [hbw, ← pow_mul, mul_comm]
    have hbig := add_two_pow_le_of_two_pow_three_mul_lt h6
    have hCbig := Pell.yn_add_two_mul_sub_two_le hA1 one_pos (show 1 < 2 * R + 1 by omega)
    rw [Pell.yn_one, hC] at hCbig
    rw [← hbw] at hbig
    have hq16z : (q : ℤ) ≤ 16 := by exact_mod_cast hq16
    refine ⟨A, 2 * R + 1, C, K, M, P, U, 2, b * w, Y, h, s, w, C - (2 * R + 1) - b * w,
      hh, hs, hw, by omega, hP, hsq,
      (mul_le_mul_of_nonneg_right hq16z (sq_nonneg _)).trans_lt h16,
      hK, hM, hA, rfl, by omega, hU, hY, rfl, rfl, ?_, hA1, hC⟩
    exact hC ▸ (Pell.eq_pow_iff_dvd hA1 (v := 2) (n := 2 * R + 1) (w := b * w) (by norm_num)
      (by omega) h6 hWa).1 hbw
  · rintro ⟨A, B', C, K, M, P, U, V, W, Y, h, s, w, φ, hh, hs, hw, hφ, hP, hsq, hB3, hK, hM,
      hA, hB', hC8, hU, hY, hW, hV, hB13, hA1, hC⟩
    subst hV hB'
    have hX : (0 : ℤ) ≤ ((C : ℤ) - K * Y) ^ 2 := sq_nonneg _
    have hq4z : (4 : ℤ) ≤ q := by exact_mod_cast hq4
    have h3 : 4 * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq4z hX) hB3
    obtain ⟨h6, h5, -, -, hdiv⟩ :=
      sq_dvd_centralBinom_of_pell_data hR hN hbN hs hw hP hsq h3 hK hM hA hU hY hA1 hC
    have hWa : W ^ 3 < A := by
      rw [hW]
      exact h5
    have hWe : W = 2 ^ (2 * R + 1) := by
      refine (Pell.eq_pow_iff_dvd hA1 (v := 2) (n := 2 * R + 1) (w := W) (by norm_num)
        (by omega) h6 hWa).2 ?_
      rw [← hC] at hB13
      exact hB13
    have hbw : b * w = 2 ^ (2 * R + 1) := hW.symm.trans hWe
    have hbd : b ∣ 2 ^ (2 * R + 1) := ⟨w, hbw.symm⟩
    obtain ⟨i, -, hbi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hbd
    exact ⟨hdiv hbw, i, hbi⟩

end Mrdp.Jones
