/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Registers.Packing
public import Mrdp.NumberTheory.Dioph.Factorial

/-!
# Soundness of the packing

Soundness of the packing (GUIDE.md §6.3): a natural solution of the register system answers the
packed quartic question.

Statement (`quarticQuestion_of_mainSpec`): if the main equations with the parameters of a datum
`(K, M, w)` and the nine power facts hold at `r`, then the base-`b` digits `n i` of `z` satisfy
`n 0 = 1` and `∑ a < K⁴, w a · n_i n_j n_r n_q = M (∑ i < K, n i) ⁴`. Route: the odd digit of
`(1 + T) ^ m` at `u` gives the inclusion of `u` in `m`, which splits into the inclusions of the
five words in their masks; each word then carries the digits of `z` (of `z₀` for the fifth); the
remainder `S` is the digit sum and the digit read by the two divisions is the weighted quartic
sum. The radix bounds (`radix_bounds`) are shared with completeness.
-/

@[expose] public section

open Finset PosetLaws.Tools

namespace PosetLaws.Undecidability.Packing

/-! ### Arithmetic steps -/

/-- The parity test: if the digit at `u` of `(T + 1) ^ m` in the radix `T = 2 ^ (m + 1)`, read by
two divisions with remainder, is odd, then `u` is bitwise included in `m`. -/
theorem bitIncl_of_odd_digit {m u T P Q α ρ β d e : ℕ} (hT : 2 ^ (m + 1) = T)
    (hP : (T + 1) ^ m = P) (hQ : T ^ u = Q) (hdivQ : P = Q * α + ρ) (hρ : ρ < Q)
    (hdivT : α = T * β + d) (hd : d < T) (hodd : d = 2 * e + 1) : BitIncl u m := by
  have hT0 : 0 < T := hT ▸ by positivity
  have hα : P / Q = α := ((Nat.div_mod_unique (hQ ▸ pow_pos hT0 u)).2 ⟨by omega, hρ⟩).1
  have hdd : α % T = d := ((Nat.div_mod_unique (d := β) hT0).2 ⟨by omega, hd⟩).2
  have hc := Nat.choose_eq_add_one_pow_div_pow_mod
    (hT ▸ Nat.pow_lt_pow_right (by norm_num) m.lt_succ_self : 2 ^ m < T) u
  rw [hP, hQ, hα, hdd] at hc
  exact (odd_choose_iff_bitIncl m u).1 (hc ▸ ⟨e, hodd⟩)

/-- Each entry of a list of naturals is below `2 ^ (l + 1)`, with `l` the number of binary digits of
the sum. -/
theorem getD_lt_two_pow_sum (w : List ℕ) (a : ℕ) : w.getD a 0 < 2 ^ (w.sum.size + 1) := by
  have h1 : w.getD a 0 ≤ w.sum := by
    rw [List.getD_eq_getElem?_getD]
    cases h : w[a]? with
    | none => simp
    | some x => simpa using List.le_sum_of_mem (List.mem_of_getElem? h)
  calc w.getD a 0 ≤ w.sum := h1
    _ < 2 ^ w.sum.size := Nat.lt_size_self _
    _ < 2 ^ (w.sum.size + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The sum of `K` digits below `b ≥ 1` is below `b ^ K`. -/
theorem sum_lt_pow_of_lt {K b : ℕ} {n : ℕ → ℕ} (hb : 1 ≤ b) (hn : ∀ i < K, n i < b) :
    ∑ i ∈ range K, n i < b ^ K :=
  calc ∑ i ∈ range K, n i ≤ ∑ i ∈ range K, n i * b ^ i :=
        sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    _ < b ^ K := Nat.sum_range_mul_pow_lt hn

/-- `2 ^ x + 2 ^ y ≤ 2 ^ E` when `y ≤ x < E`. -/
theorem two_pow_add_two_pow_le {x y E : ℕ} (hxy : y ≤ x) (hxE : x + 1 ≤ E) :
    2 ^ x + 2 ^ y ≤ 2 ^ E := by
  have h1 : 2 ^ y ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hxy
  have h2 : 2 ^ (x + 1) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hxE
  rw [pow_succ] at h2
  omega

/-- **The radix bounds.** With `b = 2 ^ h`, `b₀ = 2 ^ l` and `B = 2 ^ H`, where `H` is above
`K h + 1`, `K⁴ l + 1` and `4 h + K⁴ + l`: `b ^ K + b ≤ B` (the digits of `z` do not wrap),
`b₀ ^ K⁴ + b₀ ≤ B` (nor those of `z₀`), and `K⁴ b⁴ b₀ ≤ B` (the readout has no carries). -/
theorem radix_bounds {K h l H : ℕ} (hK : 1 ≤ K) (h₁ : K * h + 1 ≤ H) (h₂ : K ^ 4 * l + 1 ≤ H)
    (h₃ : 4 * h + (K ^ 4 + l) ≤ H) :
    (2 ^ h) ^ K + 2 ^ h ≤ 2 ^ H ∧ (2 ^ l) ^ K ^ 4 + 2 ^ l ≤ 2 ^ H ∧
      K ^ 4 * (2 ^ h) ^ 4 * 2 ^ l ≤ 2 ^ H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_mul]
    exact two_pow_add_two_pow_le (Nat.le_mul_of_pos_right _ hK) (by rw [mul_comm]; exact h₁)
  · rw [← pow_mul]
    exact two_pow_add_two_pow_le (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hK))
      (by rw [mul_comm]; exact h₂)
  · calc K ^ 4 * (2 ^ h) ^ 4 * 2 ^ l ≤ 2 ^ K ^ 4 * (2 ^ h) ^ 4 * 2 ^ l :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (K ^ 4 + 4 * h + l) := by ring
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Soundness -/

/-- **Soundness**: a solution of the register system answers the quartic question. -/
theorem quarticQuestion_of_mainSpec {d : ℕ × ℕ × List ℕ} (hK : 1 ≤ d.1)
    (hw : d.2.2.length = d.1 ^ 4) {r : ℕ → ℕ} (hs : MainSpec (packParams d) r)
    (hp : PowFacts r) : QuarticQuestion d := by
  obtain ⟨K, M, w⟩ := d
  simp only at hK hw ⊢
  have hK4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK
  -- the parameters
  have pin (j : ℕ) (hj : j < 9) := hs.pins j (by simpa [packParams] using hj)
  have θ0 : r (iθ 0) = K := pin 0 (by norm_num)
  have θ1 : r (iθ 1) = K ^ 2 := pin 1 (by norm_num)
  have θ2 : r (iθ 2) = K ^ 3 := pin 2 (by norm_num)
  have θ3 : r (iθ 3) = K ^ 4 := pin 3 (by norm_num)
  have θ4 : r (iθ 4) = 2 ^ (w.sum.size + 1) := pin 4 (by norm_num)
  have θ5 : r (iθ 5) = horner (2 ^ (w.sum.size + 1)) w := pin 5 (by norm_num)
  have θ6 : r (iθ 6) = M := pin 6 (by norm_num)
  have θ7 : r (iθ 7) = K ^ 4 * (w.sum.size + 1) + 1 := pin 7 (by norm_num)
  have θ8 : r (iθ 8) = K ^ 4 + (w.sum.size + 1) := pin 8 (by norm_num)
  -- the radices
  have two := hs.two
  have hb : r ib = 2 ^ r ih := by rw [← hp.b.2.2, two]
  have hB : r iB = 2 ^ r iH := by rw [← hp.B.2.2, two]
  have hD1 : r (iD 1) = r iB ^ K := by rw [← hp.D1.2.2, two, hs.E1, θ0, hB, ← pow_mul, mul_comm]
  have hD2 : r (iD 2) = r iB ^ K ^ 2 := by
    rw [← hp.D2.2.2, two, hs.E2, θ1, hB, ← pow_mul, mul_comm]
  have hD3 : r (iD 3) = r iB ^ K ^ 3 := by
    rw [← hp.D3.2.2, two, hs.E3, θ2, hB, ← pow_mul, mul_comm]
  have hL : r iL = r iB ^ K ^ 4 := by rw [← hp.D4.2.2, two, hs.E4, θ3, hB, ← pow_mul, mul_comm]
  have hB1 : 1 ≤ r iB := hB ▸ Nat.one_le_two_pow
  have hDL {j : ℕ} (hj : j ≤ 4) : r iB ^ K ^ j ≤ r iL :=
    hL ▸ Nat.pow_le_pow_right hB1 (Nat.pow_le_pow_right hK hj)
  -- the bounds on `H`
  have hh1 : 1 ≤ r ih := hp.b.2.1
  have hH₁ : K * r ih + 1 ≤ r iH := by have := hs.H_ge_Kh; rw [θ0] at this; omega
  have hH₂ : K ^ 4 * (w.sum.size + 1) + 1 ≤ r iH := by have := hs.H_ge_c₁; rw [θ7] at this; omega
  have hH₃ : 4 * r ih + (K ^ 4 + (w.sum.size + 1)) ≤ r iH := by
    have := hs.H_ge_c₂; rw [θ8] at this; omega
  have hhH : r ih ≤ r iH := (Nat.le_mul_of_pos_left _ hK).trans (by omega)
  have hlH : w.sum.size + 1 ≤ r iH := (Nat.le_mul_of_pos_left _ hK4).trans (by omega)
  obtain ⟨hbK, hb₀K, hBbig⟩ := radix_bounds hK hH₁ hH₂ hH₃
  rw [← hb, ← hB] at hbK hBbig
  rw [← θ4, ← hB] at hb₀K
  rw [← θ4] at hBbig
  -- the five words and their masks
  have hz : r iz + r ib < r iB := by have := hs.z_lt; omega
  have hwlt (a : ℕ) : w.getD a 0 < r (iθ 4) := θ4 ▸ getD_lt_two_pow_sum w a
  have hz₀ : r (iθ 5) = ∑ i ∈ range (K ^ 4), w.getD (K ^ 4 - 1 - i) 0 * r (iθ 4) ^ i := by
    rw [θ5, horner_eq, hw, θ4]
  have hz₀B : r (iθ 5) + r (iθ 4) < r iB := by
    have := hz₀ ▸ Nat.sum_range_mul_pow_lt fun i _ => hwlt (K ^ 4 - 1 - i)
    omega
  obtain ⟨hM0, hU0⟩ := word_sound hb hB hhH (pow_one _).symm le_rfl (by rw [hD1, one_mul]) hbK
    hz hs.mask0 hs.word0
  obtain ⟨hM1, hU1⟩ := word_sound hb hB hhH hD1 hK (by rw [hD2, sq]) hbK hz hs.mask1 hs.word1
  obtain ⟨hM2, hU2⟩ := word_sound hb hB hhH hD2 (Nat.one_le_pow _ _ hK) (by rw [hD3, pow_succ])
    hbK hz hs.mask2 hs.word2
  obtain ⟨hM3, hU3⟩ := word_sound hb hB hhH hD3 (Nat.one_le_pow _ _ hK) (by rw [hL, pow_succ])
    hbK hz hs.mask3 hs.word3
  obtain ⟨hM4, hU4⟩ := word_sound θ4 hB hlH (pow_one _).symm le_rfl (by rw [hL, one_mul]) hb₀K
    hz₀B hs.mask4 hs.word4
  -- the inclusion of `u` in `m` splits into the five inclusions
  have hincl : BitIncl (r iu) (r im) :=
    bitIncl_of_odd_digit (by rw [← hp.T.2.2, two, hs.mp1]) (by rw [← hp.P.2.2, hs.T1]) hp.Q.2.2
      hs.divQ (by have := hs.ltQ; omega) hs.divT (by have := hs.ltT; omega) hs.odd
  have hLG : r iL = 2 ^ (r iH * K ^ 4) := by rw [hL, hB, pow_mul]
  have hlt {x : ℕ} (hx : x < r iL) : x < 2 ^ (r iH * K ^ 4) := hLG ▸ hx
  rw [hs.u_eq, hs.tu1, hs.tu2, hs.tu3, hs.m_eq, hs.tm1, hs.tm2, hs.tm3, hLG] at hincl
  obtain ⟨i0, i1, i2, i3, i4⟩ := (bitIncl_concat_iff (hlt (by have := hs.lt0; omega))
    (hlt (by have := hs.lt1; omega)) (hlt (by have := hs.lt2; omega))
    (hlt (by have := hs.lt3; omega)) (hlt (hM0.trans_le (hD1 ▸ pow_one K ▸ hDL (by norm_num))))
    (hlt (hM1.trans_le (hD2 ▸ hDL (by norm_num)))) (hlt (hM2.trans_le (hD3 ▸ hDL (by norm_num))))
    (hlt hM3)).1 hincl
  -- the digits `n i` of `z`, with `n 0 = 1`
  have hb1 : 1 ≤ r ib := hb ▸ Nat.one_le_two_pow
  have hn (i : ℕ) (_ : i < K) : r iz / r ib ^ i % r ib < r ib := Nat.mod_lt _ (by omega)
  have hn0 : r iz / r ib ^ 0 % r ib = 1 := by
    have hb2 : 2 ≤ r ib := hb ▸ Nat.le_self_pow (by omega) 2
    rw [pow_zero, Nat.div_one, hs.z_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb2]
  -- the digit sum
  have hS : r iS = ∑ i ∈ range K, r iz / r ib ^ i % r ib := by
    have := sum_lt_pow_of_lt hb1 hn
    rw [← sum_digits_eq_mod (B := r iB) (by omega), ← hU0 i0]
    have e : r iS + (r iB - 1) * r iqS = r (iU 0) := by
      have := hs.divS
      zify [hB1] at this ⊢
      linear_combination -this
    exact ((Nat.div_mod_unique (by omega)).2 ⟨e, by have := hs.ltS; omega⟩).2.symm
  -- the readout
  have hN : r iN = r iB ^ (K ^ 4 - 1) := Nat.eq_of_mul_eq_mul_right hB1 <| by
    rw [hs.N_eq, hL, ← pow_succ, Nat.sub_add_cancel hK4]
  have hγ : r iPi / r iN = r iγ :=
    ((Nat.div_mod_unique (c := r iρ₁) (hN ▸ pow_pos hB1 _)).2
      ⟨by have := hs.divN; omega, by have := hs.ltN; omega⟩).1
  have hwd : r iγ % r iB = r iwd :=
    ((Nat.div_mod_unique (d := r iδ) hB1).2
      ⟨by have := hs.divB; omega, by have := hs.ltB; omega⟩).2
  have hU4' : r (iU 4) = ∑ i ∈ range (K ^ 4), w.getD (K ^ 4 - 1 - i) 0 * r iB ^ i := by
    rw [hU4 i4]
    exact sum_congr rfl fun i hi => by
      rw [hz₀, Nat.sum_range_mul_pow_div_pow_mod (fun j _ => hwlt _) (mem_range.1 hi)]
  have hread := readout_digit (w := fun a => w.getD a 0) hK hn (fun a _ => hwlt a) hBbig
  simp only [strideWord, pow_zero, pow_one] at hread
  rw [← hU0 i0, ← hD1, ← hU1 i1, ← hD2, ← hU2 i2, ← hD3, ← hU3 i3, ← hU4', ← hs.p1, ← hs.p2,
    ← hs.p3, ← hs.Pi, ← hN, hγ, hwd, hs.digit, θ6, hs.S4, hs.S2, hS] at hread
  exact ⟨fun i => r iz / r ib ^ i % r ib, hn0, by rw [← hread]; ring⟩

end PosetLaws.Undecidability.Packing
