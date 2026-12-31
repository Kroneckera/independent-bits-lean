/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.Pell.CentralBinom

/-!
# `Q = B ^ B₁` through the Pell equation (Jones (1982), Lemma 2.26)

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §2, adds to
the equations of Lemma 2.25 (`Mrdp.Jones.Pell.CentralBinom`) three equations that say `Q = B ^ B₁`:
with the same `A`, `C₁ = B₁ + Δ (A − 1)` (D5) is a member of the sequence `ψ_A`, and its companion
`χ_A` is `Q + C₁ (A − B) + α (2AB − B² − 1)` ((D3), (D4)). This file proves Lemma 2.26 alone, and
together with Lemma 2.25 in the form (D3)–(D5), (D19)–(D32) of the universal pair `(58, 4)`. The
conventions are those of `Mrdp.Jones.Pell.CentralBinom`.

## Main statements

* `Mrdp.Jones.eq_pow_of_pell_data` (sufficiency), `Mrdp.Jones.exists_pell_data_of_eq_pow`
  (necessity): Lemma 2.26;
* `Mrdp.Jones.sq_dvd_centralBinom_and_eq_two_pow_and_eq_pow_iff`: Lemmas 2.25 and 2.26, §5.
-/

@[expose] public section

namespace Mrdp.Jones

/-! ### Lemma 2.26 -/

/-- **Jones (1982), Lemma 2.26, sufficiency**: let `0 < B₁ ≤ n < A`, `0 < B < A`, `B^{B₁} < A` and
`Q < A`. If `C₁ = B₁ + Δ (A − 1)` (D5) is at most `ψ_A(n)` and (D4) holds with
`D₁ = Q + C₁ (A − B) + α (2AB − B² − 1)` (D3), then `Q = B^{B₁}`. -/
theorem eq_pow_of_pell_data {A B Q B₁ n C₁ Δ α : ℕ} (hA : 1 < A) (hB₁ : 0 < B₁) (hn : B₁ ≤ n)
    (hnA : n < A) (hB : 0 < B) (hBA : B < A) (hpow : B ^ B₁ < A) (hQA : Q < A)
    (hC₁ : (C₁ : ℤ) = B₁ + Δ * ((A : ℤ) - 1)) (hle : C₁ ≤ Pell.yn hA n)
    (hD₁ : ((A : ℤ) ^ 2 - 1) * C₁ ^ 2 + 1 =
      ((Q : ℤ) + C₁ * ((A : ℤ) - B) + α * (2 * A * B - (B : ℤ) ^ 2 - 1)) ^ 2) :
    Q = B ^ B₁ := by
  have hA1 : (0 : ℤ) ≤ (A : ℤ) - 1 := by linarith [(Nat.one_lt_cast (α := ℤ)).2 hA]
  have hpos : 0 < C₁ := by
    have : (0 : ℤ) < C₁ := by
      rw [hC₁]
      positivity
    exact_mod_cast this
  obtain rfl : Pell.yn hA B₁ = C₁ :=
    (Pell.yn_eq_iff hA hB₁ hn hnA).2
      ⟨⟨_, hD₁.trans (sq _)⟩, ⟨Δ, by linear_combination hC₁⟩, hle, hpos⟩
  -- the square root in (D4) is nonnegative, so it is `χ_A(B₁)`
  have hBA' : (0 : ℤ) ≤ (A : ℤ) - B := by linarith [(Nat.cast_lt (α := ℤ)).2 hBA]
  have hJ : (0 : ℤ) ≤ 2 * A * B - (B : ℤ) ^ 2 - 1 :=
    (Int.natCast_nonneg A).trans (Pell.le_two_mul_mul_sub hB hBA)
  have h0 : (0 : ℤ) ≤ (Q : ℤ) + Pell.yn hA B₁ * ((A : ℤ) - B) +
      α * (2 * A * B - (B : ℤ) ^ 2 - 1) := by positivity
  refine (Pell.eq_pow_iff_exists_xn_eq hA hB hBA hpow hQA).2 ⟨α, ?_⟩
  exact (sq_eq_sq₀ (Int.natCast_nonneg _) h0).1 ((Pell.xn_sq_eq hA B₁).trans hD₁)

/-- **Jones (1982), Lemma 2.26, necessity**: if `0 < B` and `B^{B₁} < A`, then `C₁ = ψ_A(B₁)` and
`D₁ = χ_A(B₁)` satisfy (D5) and (D3) with `Q = B^{B₁}` for natural numbers `Δ, α`, which are
positive if `2 ≤ B₁`. -/
theorem exists_pell_data_of_eq_pow {A B B₁ : ℕ} (hA : 1 < A) (hB : 0 < B) (hpow : B ^ B₁ < A) :
    ∃ Δ α : ℕ, (Pell.yn hA B₁ : ℤ) = B₁ + Δ * ((A : ℤ) - 1) ∧
      (Pell.xn hA B₁ : ℤ) = ((B ^ B₁ : ℕ) : ℤ) + Pell.yn hA B₁ * ((A : ℤ) - B) +
        α * (2 * A * B - (B : ℤ) ^ 2 - 1) ∧ (2 ≤ B₁ → 0 < Δ ∧ 0 < α) := by
  obtain ⟨Δ, hΔ, hΔ0⟩ := Pell.exists_yn_eq_add_mul hA B₁
  obtain ⟨α, hα, hα0⟩ := Pell.exists_xn_eq_pow_add hA hB hpow
  exact ⟨Δ, α, hΔ, by rw [hα]; push_cast; ring, fun h => ⟨hΔ0 h, hα0 h⟩⟩

/-! ### Lemmas 2.25 and 2.26 together, for the universal pair `(58, 4)` -/

/-- **Jones (1982), Lemmas 2.25 and 2.26 in the form of §5** ((D3)–(D5), (D19)–(D30), (D32)):
for `R ≥ 8`, `N ≥ 8`, `R ≥ b`, `N ≥ b > 0` and `3 < 3B₁ ≤ B ≤ Q ≤ N ≤ R`, the conjunction
`N² ∣ C(2R, R)`, `b` is a power of `2`, `Q = B^{B₁}` holds if and only if there are natural
`A, B′, C, C₁, D, D₁, K, M, P, U, V, W, Y` and positive `h, s, w, φ, Δ, α, γ` with (B1)–(B7),
(D25) `C = B′ + C₁ + φ`, (B9)–(B12), the `D` form (D30), (D32) of (B13), (B14), and (C1′)–(C3′)
in the `D` form (D3)–(D5). Here (B3) is `q (C − KY)² < K²` with `4 ≤ q ≤ 16`, as in
`sq_dvd_centralBinom_and_eq_two_pow_iff`; `q = 4` is (D21). -/
theorem sq_dvd_centralBinom_and_eq_two_pow_and_eq_pow_iff {N R b B Q B₁ q : ℕ} (hR : 8 ≤ R)
    (hN : 8 ≤ N) (hbR : b ≤ R) (hbN : b ≤ N) (hb : 0 < b) (hB₁ : 3 < 3 * B₁) (hBB : 3 * B₁ ≤ B)
    (hBQ : B ≤ Q) (hQN : Q ≤ N) (hNR : N ≤ R) (hq4 : 4 ≤ q) (hq16 : q ≤ 16) :
    N ^ 2 ∣ R.centralBinom ∧ (∃ k, b = 2 ^ k) ∧ Q = B ^ B₁ ↔
      ∃ (A B' C C₁ D D₁ K M P U V W Y h s w φ Δ α γ : ℕ),
        0 < h ∧ 0 < s ∧ 0 < w ∧ 0 < φ ∧ 0 < Δ ∧ 0 < α ∧ 0 < γ ∧
        P = 2 * M ^ 2 * U ∧                                          -- (D19)
        IsSquare (((P : ℤ) ^ 2 - 1) * K ^ 2 + 1) ∧                   -- (D20)
        (q : ℤ) * ((C : ℤ) - K * Y) ^ 2 < (K : ℤ) ^ 2 ∧              -- (D21)
        (K : ℤ) = R + 1 + h * ((P : ℤ) - 1) ∧                        -- (D22)
        M = R * Y ∧                                                  -- (D23)
        A = M * (U + 1) ∧                                            -- (D24)
        B' = 2 * R + 1 ∧                                             -- (B7)
        C = B' + C₁ + φ ∧                                            -- (D25)
        U = N ^ 2 * w ∧                                              -- (D26)
        Y = N ^ 2 * s ∧                                              -- (D27)
        W = b * w ∧                                                  -- (D28)
        V = 2 ∧                                                      -- (D29)
        (D : ℤ) = W + C * ((A : ℤ) - V) + γ * (2 * A * V - (V : ℤ) ^ 2 - 1) ∧   -- (D30)
        (D : ℤ) ^ 2 = ((A : ℤ) ^ 2 - 1) * C ^ 2 + 1 ∧                -- (D32)
        (∃ hA : 1 < A, Pell.yn hA B' = C) ∧                          -- (B14)
        (D₁ : ℤ) = Q + C₁ * ((A : ℤ) - B) + α * (2 * A * B - (B : ℤ) ^ 2 - 1) ∧  -- (D3)
        ((A : ℤ) ^ 2 - 1) * C₁ ^ 2 + 1 = (D₁ : ℤ) ^ 2 ∧              -- (D4)
        (C₁ : ℤ) = B₁ + Δ * ((A : ℤ) - 1) := by                      -- (D5)
  constructor
  · rintro ⟨hdvd, hb2, hQ⟩
    obtain ⟨A, C, K, M, P, U, Y, h, s, w, hh, hs, hw, hbw, hP, hM, hA, hU, hY, ⟨hA1, hC⟩, hsq, h16,
      hK, h6, hUR, hNU⟩ := exists_pell_data_of_sq_dvd_centralBinom hR hN hbR hbN hdvd hb2
    have hbig := add_two_pow_le_of_two_pow_three_mul_lt h6
    have hUle : U ≤ U ^ R := Nat.le_self_pow (by omega) U
    -- (D3)–(D5) with `C₁ = ψ_A(B₁)`, and (D30) with `D = χ_A(2R + 1)`
    obtain ⟨Δ, α, hD5, hD3, hpos⟩ :=
      exists_pell_data_of_eq_pow (B₁ := B₁) hA1 (show 0 < B by omega) (by rw [← hQ]; omega)
    obtain ⟨hΔ, hα⟩ := hpos (by omega)
    obtain ⟨γ, hγ, hγ0⟩ :=
      Pell.exists_xn_eq_pow_add hA1 (v := 2) (n := 2 * R + 1) (by norm_num) (by omega)
    have hCbig := Pell.yn_add_two_mul_sub_two_le hA1 (show 0 < B₁ by omega)
      (show B₁ < 2 * R + 1 by omega)
    rw [hC] at hCbig hγ
    have hq16' : (q : ℤ) ≤ 16 := by exact_mod_cast hq16
    exact ⟨A, 2 * R + 1, C, Pell.yn hA1 B₁, Pell.xn hA1 (2 * R + 1), Pell.xn hA1 B₁, K, M, P, U, 2,
      b * w, Y, h, s, w, C - (2 * R + 1) - Pell.yn hA1 B₁, Δ, α, γ, hh, hs, hw, by omega, hΔ, hα,
      hγ0 (by omega), hP, hsq, (mul_le_mul_of_nonneg_right hq16' (sq_nonneg _)).trans_lt h16, hK,
      hM, hA, rfl, by omega, hU, hY, rfl, rfl, by rw [hγ, hbw]; push_cast; ring,
      by rw [← hC]; exact Pell.xn_sq_eq hA1 _, ⟨hA1, hC⟩, hQ ▸ hD3, (Pell.xn_sq_eq hA1 _).symm,
      hD5⟩
  · rintro ⟨A, B', C, C₁, D, D₁, K, M, P, U, V, W, Y, h, s, w, φ, Δ, α, γ, hh, hs, hw, hφ, hΔ, hα,
      hγ, hP, hsq, hqK, hK, hM, hA, rfl, hC25, hU, hY, rfl, rfl, hD30, hD32, ⟨hA1, hC⟩, hD3, hD4,
      hC5⟩
    have hq4' : (4 : ℤ) ≤ q := by exact_mod_cast hq4
    obtain ⟨hA3, hbw3, hUR, hNU, hcore⟩ := sq_dvd_centralBinom_of_pell_data hR hN hbN hs hw hP hsq
      ((mul_le_mul_of_nonneg_right hq4' (sq_nonneg _)).trans_lt hqK) hK hM hA hU hY hA1 hC
    have hbig := add_two_pow_le_of_two_pow_three_mul_lt hA3
    have hUle : U ≤ U ^ R := Nat.le_self_pow (by omega) U
    -- `b w = 2 ^ (2R + 1)` by (D30) and (D32)
    have hbwA : b * w < A := (Nat.le_self_pow (n := 3) (by norm_num) (b * w)).trans_lt hbw3
    have hxD : D = Pell.xn hA1 (2 * R + 1) := Pell.xn_eq_of_sq_eq hA1 (by rw [hC]; exact hD32)
    have hbw : b * w = 2 ^ (2 * R + 1) :=
      (Pell.eq_pow_iff_exists_xn_eq hA1 (v := 2) (n := 2 * R + 1) (w := b * w) (by norm_num)
        (by omega) (by omega) hbwA).2 ⟨γ, by rw [← hxD, hC]; exact hD30⟩
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨w, hbw.symm⟩
    refine ⟨hcore hbw, ⟨k, hk⟩, ?_⟩
    -- `Q = B ^ B₁` by Lemma 2.26
    have hpow : B ^ B₁ < A :=
      ((Nat.pow_le_pow_left (show B ≤ U by omega) B₁).trans
        (Nat.pow_le_pow_right (by omega) (show B₁ ≤ R by omega))).trans_lt hUR
    exact eq_pow_of_pell_data hA1 (by omega) (show B₁ ≤ 2 * R + 1 by omega) (by omega) (by omega)
      (by omega) hpow (by omega) hC5 (by rw [hC]; omega) (hD3 ▸ hD4)

end Mrdp.Jones
