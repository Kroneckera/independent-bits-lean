/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Registers.Sound

/-!
# Completeness of the packing

Completeness of the packing (GUIDE.md §6.3): a positive answer to the packed quartic question
gives a natural solution of the register system.

Statement (`exists_mainSpec_of_quarticQuestion`): if digits `n` with `n 0 = 1` answer the
question on `(K, M, w)`, then the main equations with the parameters of `(K, M, w)` and the nine
power facts hold at some `r`. Route: `h = ∑ n i + 1` makes every digit below `b = 2 ^ h`; `H` is
the sum of the three lower bounds; the words are the stride words of the digits (the weights in
reverse for the fifth), the masks the all-`(b - 1)` words, `z` the base-`b` word of the digits,
and every other register is a quotient, remainder or slack of these.
-/

@[expose] public section

open Finset PosetLaws.Tools

namespace PosetLaws.Undecidability.Packing

/-- The slack of a strict inequality. -/
theorem add_slack_lt {x y : ℕ} (h : x < y) : x + (y - x - 1) + 1 = y := by
  omega

/-- Splitting off the lowest digit of a word whose lowest digit is `1`. -/
theorem sum_mul_pow_eq_one_add {K b : ℕ} {n : ℕ → ℕ} (hK : 1 ≤ K) (h0 : n 0 = 1) :
    ∑ i ∈ range K, n i * b ^ i = 1 + b * ∑ i ∈ range (K - 1), n (i + 1) * b ^ i := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [sum_range_succ', h0, mul_sum, Nat.add_sub_cancel, pow_zero, one_mul, add_comm]
  exact congrArg (1 + ·) (sum_congr rfl fun i _ => by ring)

/-- The quotient and the remainder of a division, as an equation and a slack. -/
theorem div_add_mod_slack (x y : ℕ) (hy : 0 < y) :
    x = y * (x / y) + x % y ∧ x % y + (y - x % y - 1) + 1 = y :=
  ⟨(Nat.div_add_mod x y).symm, add_slack_lt (Nat.mod_lt x hy)⟩

/-- **Completeness**: a positive answer to the quartic question gives a solution of the register
system. -/
theorem exists_mainSpec_of_quarticQuestion {d : ℕ × ℕ × List ℕ} (hK : 1 ≤ d.1)
    (hw : d.2.2.length = d.1 ^ 4) (hq : QuarticQuestion d) :
    ∃ r : ℕ → ℕ, MainSpec (packParams d) r ∧ PowFacts r := by
  obtain ⟨K, M, w⟩ := d
  obtain ⟨n, hn0, hnq⟩ := hq
  simp only at hK hw hnq
  have hK4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK
  -- the sizes and the radices
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ range K, n i := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = K * (S + 1) + 1 + (K ^ 4 * (w.sum.size + 1) + 1) +
      (4 * (S + 1) + (K ^ 4 + (w.sum.size + 1))) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (S + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ H := ⟨_, rfl⟩
  obtain ⟨hbK, hb₀K, hBbig⟩ := radix_bounds (h := S + 1) (l := w.sum.size + 1) (H := H) hK
    (by omega) (by omega) (by omega)
  rw [← hb, ← hB] at hbK hBbig
  rw [← hB] at hb₀K
  have hhH : S + 1 ≤ H := (Nat.le_mul_of_pos_left _ hK).trans (by omega)
  have hlH : w.sum.size + 1 ≤ H := (Nat.le_mul_of_pos_left _ hK4).trans (by omega)
  have hB1 : 1 ≤ B := hB ▸ Nat.one_le_two_pow
  have hDL {j : ℕ} (hj : j ≤ 4) : B ^ K ^ j ≤ B ^ K ^ 4 :=
    Nat.pow_le_pow_right hB1 (Nat.pow_le_pow_right hK hj)
  -- the digits and the five words
  have hn (i : ℕ) (hi : i < K) : n i < b := by
    have h1 : n i ≤ S := hS ▸ single_le_sum (fun j _ => Nat.zero_le (n j)) (mem_range.2 hi)
    have h2 : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
    omega
  have hwlt (a : ℕ) : w.getD a 0 < 2 ^ (w.sum.size + 1) := getD_lt_two_pow_sum w a
  obtain ⟨i0, m0, ⟨q0, w0⟩, U0L, M0L⟩ := word_complete (D' := B ^ K) hb hB hhH (pow_one B).symm
    le_rfl (by rw [one_mul]) hn
  obtain ⟨i1, m1, ⟨q1, w1⟩, U1L, M1L⟩ := word_complete (D' := B ^ K ^ 2) hb hB hhH rfl hK
    (by rw [sq]) hn
  obtain ⟨i2, m2, ⟨q2, w2⟩, U2L, M2L⟩ := word_complete (s := K ^ 2) (D' := B ^ K ^ 3) hb hB hhH rfl
    (Nat.one_le_pow _ _ hK) (by rw [pow_succ]) hn
  obtain ⟨i3, m3, ⟨q3, w3⟩, U3L, M3L⟩ := word_complete (s := K ^ 3) (D' := B ^ K ^ 4) hb hB hhH rfl
    (Nat.one_le_pow _ _ hK) (by rw [pow_succ]) hn
  obtain ⟨i4, m4, ⟨q4, w4⟩, U4L, M4L⟩ := word_complete (K := K ^ 4) (D' := B ^ K ^ 4)
    (u := fun i => w.getD (K ^ 4 - 1 - i) 0) rfl hB hlH (pow_one B).symm le_rfl (by rw [one_mul])
    fun i _ => hwlt _
  have hz₀ : ∑ i ∈ range (K ^ 4), w.getD (K ^ 4 - 1 - i) 0 * (2 ^ (w.sum.size + 1)) ^ i =
      horner (2 ^ (w.sum.size + 1)) w := by rw [horner_eq, hw]
  beta_reduce at i4 m4 w4 U4L M4L
  rw [hz₀] at w4
  set z := ∑ i ∈ range K, n i * b ^ i with hz
  set U0 := ∑ i ∈ range K, n i * B ^ i with hU0
  set U1 := ∑ i ∈ range K, n i * (B ^ K) ^ i
  set U2 := ∑ i ∈ range K, n i * (B ^ K ^ 2) ^ i
  set U3 := ∑ i ∈ range K, n i * (B ^ K ^ 3) ^ i
  set U4 := ∑ i ∈ range (K ^ 4), w.getD (K ^ 4 - 1 - i) 0 * B ^ i
  set M0 := (b - 1) * ∑ i ∈ range K, B ^ i
  set M1 := (b - 1) * ∑ i ∈ range K, (B ^ K) ^ i
  set M2 := (b - 1) * ∑ i ∈ range K, (B ^ K ^ 2) ^ i
  set M3 := (b - 1) * ∑ i ∈ range K, (B ^ K ^ 3) ^ i
  set M4 := (2 ^ (w.sum.size + 1) - 1) * ∑ i ∈ range (K ^ 4), B ^ i
  -- the inclusion and the binomial digit
  set L := B ^ K ^ 4 with hL
  obtain ⟨u, hu⟩ : ∃ u, u = U0 + L * (U1 + L * (U2 + L * (U3 + L * U4))) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = M0 + L * (M1 + L * (M2 + L * (M3 + L * M4))) := ⟨_, rfl⟩
  have hLG : L = 2 ^ (H * K ^ 4) := by rw [hL, hB, pow_mul]
  have hincl : BitIncl u m := by
    rw [hu, hm, hLG]
    exact (bitIncl_concat_iff (hLG ▸ U0L.trans_le (pow_one K ▸ hDL (by norm_num)))
      (hLG ▸ U1L.trans_le (hDL (by norm_num))) (hLG ▸ U2L.trans_le (hDL (by norm_num)))
      (hLG ▸ U3L) (hLG ▸ M0L.trans_le (pow_one K ▸ hDL (by norm_num)))
      (hLG ▸ M1L.trans_le (hDL (by norm_num))) (hLG ▸ M2L.trans_le (hDL (by norm_num)))
      (hLG ▸ M3L)).2 ⟨i0, i1, i2, i3, i4⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (T + 1) ^ m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T ^ u := ⟨_, rfl⟩
  have hT0 : 0 < T := hT ▸ by positivity
  have hb2 : 2 ≤ b := hb ▸ Nat.le_self_pow (by omega) 2
  have hm0 : 0 < m := by
    have : 1 ≤ ∑ i ∈ range K, B ^ i := by
      simpa using single_le_sum (f := fun i => B ^ i) (fun j _ => Nat.zero_le _) (mem_range.2 hK)
    rw [hm]
    exact Nat.add_pos_left (Nat.mul_pos (by omega) this) _
  have hu0 : 0 < u := by
    have : n 0 * B ^ 0 ≤ U0 :=
      single_le_sum (f := fun i => n i * B ^ i) (fun j _ => Nat.zero_le _) (mem_range.2 hK)
    rw [hu]
    exact Nat.add_pos_left (by simpa [hn0] using this : 1 ≤ U0) _
  have hodd : P / Q % T % 2 = 1 := by
    rw [hP, hQ, ← Nat.choose_eq_add_one_pow_div_pow_mod
      (hT ▸ Nat.pow_lt_pow_right (by norm_num) m.lt_succ_self) u]
    exact Nat.odd_iff.1 ((odd_choose_iff_bitIncl m u).2 hincl)
  -- the digit sum
  have hSmod : U0 % (B - 1) = S := by
    have := sum_lt_pow_of_lt (by omega) hn
    rw [hU0, hS]
    exact sum_digits_eq_mod (by omega)
  have hdivS : U0 + U0 / (B - 1) = B * (U0 / (B - 1)) + S := by
    have e := Nat.div_add_mod U0 (B - 1)
    rw [hSmod] at e
    zify [hB1] at e ⊢
    linear_combination -e
  -- the readout
  obtain ⟨N, hN⟩ : ∃ N, N = B ^ (K ^ 4 - 1) := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ pow_pos hB1 _
  obtain ⟨Pi, hPi⟩ : ∃ Pi, Pi = U0 * U1 * U2 * U3 * U4 := ⟨_, rfl⟩
  have hread : Pi / N % B = M * (S * S * (S * S)) := by
    have hr := readout_digit (w := fun a => w.getD a 0) hK hn (fun a _ => hwlt a) hBbig
    simp only [strideWord, pow_zero, pow_one] at hr
    rw [hPi, hN, hr, hnq, ← hS]
    ring
  -- the registers
  refine ⟨fun i => [2, S + 1, b, H, H - (K * (S + 1) + 1), H - (K ^ 4 * (w.sum.size + 1) + 1),
    H - (4 * (S + 1) + (K ^ 4 + (w.sum.size + 1))), B, K * H, K ^ 2 * H, K ^ 3 * H, K ^ 4 * H,
    B ^ K, B ^ K ^ 2, B ^ K ^ 3, L, z, ∑ i ∈ range (K - 1), n (i + 1) * b ^ i, B - z - 1 - b,
    U0, M0, q0, L - U0 - 1, U1, M1, q1, L - U1 - 1, U2, M2, q2, L - U2 - 1,
    U3, M3, q3, L - U3 - 1, U4, M4, q4, L - U4 - 1,
    U3 + L * U4, U2 + L * (U3 + L * U4), U1 + L * (U2 + L * (U3 + L * U4)), u,
    M3 + L * M4, M2 + L * (M3 + L * M4), M1 + L * (M2 + L * (M3 + L * M4)), m,
    m + 1, T, T + 1, P, Q, P / Q, P % Q, Q - P % Q - 1, P / Q / T, P / Q % T,
    T - P / Q % T - 1, P / Q % T / 2,
    U0 / (B - 1), S, B - S - 2, N, U0 * U1, U0 * U1 * U2, U0 * U1 * U2 * U3, Pi,
    Pi / N, Pi % N, N - Pi % N - 1, Pi / N / B, Pi / N % B, B - Pi / N % B - 1,
    S * S, S * S * (S * S),
    K, K ^ 2, K ^ 3, K ^ 4, 2 ^ (w.sum.size + 1), horner (2 ^ (w.sum.size + 1)) w, M,
    K ^ 4 * (w.sum.size + 1) + 1, K ^ 4 + (w.sum.size + 1)].getD i 0, ?_, ?_⟩
  · have hdivQ := div_add_mod_slack P Q (hQ ▸ pow_pos hT0 u)
    have hdivT := div_add_mod_slack (P / Q) T hT0
    have hdivN := div_add_mod_slack Pi N hN0
    have hdivB := div_add_mod_slack (Pi / N) B hB1
    have hzb : z + b + 1 ≤ B := by have := hz ▸ Nat.sum_range_mul_pow_lt hn; omega
    have hSB : S + 2 ≤ B := by have := sum_lt_pow_of_lt (by omega) hn; omega
    have hlt0 := add_slack_lt (U0L.trans_le (pow_one K ▸ hDL (by norm_num)))
    have hlt1 := add_slack_lt (U1L.trans_le (hDL (by norm_num)))
    have hlt2 := add_slack_lt (U2L.trans_le (hDL (by norm_num)))
    exact
    { two := rfl, E1 := rfl, E2 := rfl, E3 := rfl, E4 := rfl
      H_ge_Kh := (by omega : H = K * (S + 1) + 1 + (H - (K * (S + 1) + 1)))
      H_ge_c₁ := (by omega : H = K ^ 4 * (w.sum.size + 1) + 1 +
        (H - (K ^ 4 * (w.sum.size + 1) + 1)))
      H_ge_c₂ := (by omega : H = 4 * (S + 1) + (K ^ 4 + (w.sum.size + 1)) +
        (H - (4 * (S + 1) + (K ^ 4 + (w.sum.size + 1)))))
      z_eq := sum_mul_pow_eq_one_add hK hn0
      z_lt := (by omega : z + (B - z - 1 - b) + 1 + b = B)
      mask0 := m0, word0 := w0, lt0 := hlt0, mask1 := m1, word1 := w1, lt1 := hlt1
      mask2 := m2, word2 := w2, lt2 := hlt2, mask3 := m3, word3 := w3, lt3 := add_slack_lt U3L
      mask4 := m4, word4 := w4, lt4 := add_slack_lt U4L
      tu3 := rfl, tu2 := rfl, tu1 := rfl, u_eq := hu, tm3 := rfl, tm2 := rfl, tm1 := rfl, m_eq := hm
      mp1 := rfl, T1 := rfl, divQ := hdivQ.1, ltQ := hdivQ.2, divT := hdivT.1, ltT := hdivT.2
      odd := (by omega : P / Q % T = 2 * (P / Q % T / 2) + 1)
      divS := hdivS, ltS := (by omega : S + (B - S - 2) + 2 = B)
      N_eq := (by rw [hN, ← pow_succ, Nat.sub_add_cancel hK4] : N * B = L)
      p1 := rfl, p2 := rfl, p3 := rfl, Pi := hPi
      divN := hdivN.1, ltN := hdivN.2, divB := hdivB.1, ltB := hdivB.2
      S2 := rfl, S4 := rfl, digit := hread
      pins := fun j hj => by
        simp only [packParams, List.length_cons, List.length_nil] at hj
        interval_cases j <;> rfl }
  · have hH0 : 0 < H := by omega
    exact
    { b := ⟨two_pos, (by omega : 0 < S + 1), hb.symm⟩
      B := ⟨two_pos, hH0, hB.symm⟩
      D1 := ⟨two_pos, (Nat.mul_pos hK hH0 : 0 < K * H),
        (by rw [hB, ← pow_mul, mul_comm] : 2 ^ (K * H) = B ^ K)⟩
      D2 := ⟨two_pos, (Nat.mul_pos (pow_pos hK 2) hH0 : 0 < K ^ 2 * H),
        (by rw [hB, ← pow_mul, mul_comm] : 2 ^ (K ^ 2 * H) = B ^ K ^ 2)⟩
      D3 := ⟨two_pos, (Nat.mul_pos (pow_pos hK 3) hH0 : 0 < K ^ 3 * H),
        (by rw [hB, ← pow_mul, mul_comm] : 2 ^ (K ^ 3 * H) = B ^ K ^ 3)⟩
      D4 := ⟨two_pos, (Nat.mul_pos hK4 hH0 : 0 < K ^ 4 * H),
        (by rw [hL, hB, ← pow_mul, mul_comm] : 2 ^ (K ^ 4 * H) = L)⟩
      T := ⟨two_pos, m.succ_pos, hT.symm⟩
      P := ⟨T.succ_pos, hm0, hP.symm⟩
      Q := ⟨hT0, hu0, hQ.symm⟩ }

end PosetLaws.Undecidability.Packing
