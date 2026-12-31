/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.NumberTheory.BinaryDigits
public import PosetLaws.Undecidability.Registers.Quartic
public import Mathlib.Tactic.LinearCombination

/-!
# Words of digits in a power-of-two radix

Words of digits in a power-of-two radix (GUIDE.md §6.3).

Let `b = 2 ^ h` and `B = 2 ^ H` with `h ≤ H`, and let `D = B ^ s`, `s ≥ 1`. A word with `K`
digits below `b` in the radix `D` is cut out by bitwise inclusion in its mask, the word of `K`
digits `b - 1`, which is fixed by one linear equation (`mask_eq`); reduced modulo `D - b`, the
word becomes the same digits in the radix `b`, with no wrap when `b ^ K + b ≤ B`. Hence words
in several radices that reduce to one `z` share their digits, the base-`b` digits of `z`
(`word_sound`, `word_complete`). Five words below `2 ^ G` concatenated in the radix `2 ^ G` are
included in five concatenated masks exactly when each word is included in its mask
(`bitIncl_concat_iff`). The product of the four stride words, with the digits `n i` in the
radices `B`, `B ^ K`, `B ^ K²`, `B ^ K³` (`strideWord`), has the quartic monomials as its
base-`B` digits (`prod_strideWord`), and its product with a fifth word carries the weighted
quartic sum in its middle digit (`readout_digit`).
-/

@[expose] public section

open Finset PosetLaws.Tools

namespace PosetLaws.Undecidability

/-! ### One word in its mask -/

/-- The mask equation determines the mask: `(D - 1) Mk = (b - 1)(D ^ K - 1)` with `D ≥ 2` gives
`Mk = (b - 1) ∑ i < K, D ^ i`, which is below `D ^ K` when `b ≤ D`. -/
theorem mask_eq {K Mk b D : ℕ} (hD : 2 ≤ D) (hbD : b ≤ D)
    (hmask : (D - 1) * Mk = (b - 1) * (D ^ K - 1)) :
    Mk = (b - 1) * ∑ i ∈ range K, D ^ i ∧ Mk < D ^ K := by
  have hgeo := sub_one_mul_sum_pow D K
  have hMk : Mk = (b - 1) * ∑ i ∈ range K, D ^ i :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < D - 1) (by rw [hmask, ← hgeo]; ring)
  have hle : Mk ≤ (D - 1) * ∑ i ∈ range K, D ^ i := hMk ▸ Nat.mul_le_mul_right _ (by omega)
  exact ⟨hMk, by have : 0 < D ^ K := pow_pos (by omega) K
                 omega⟩

/-- **A word in its mask** (soundness). Let `b = 2 ^ h`, `B = 2 ^ H`, `h ≤ H`, `b ^ K + b ≤ B`,
`z + b < B`, and let `D = B ^ s` with `s ≥ 1` and `D' = B ^ (s K)`. The mask equation
`D Mk + b + D' = Mk + b D' + 1` makes `Mk` the word of `K` digits `b - 1` in the radix `D`, so
`Mk < D'`; a word `U` with `U + b q = z + D q`, bitwise included in `Mk`, has the base-`b` digits
of `z` as its radix-`D` digits. -/
theorem word_sound {h H s K z U Mk q b B D D' : ℕ} (hb : b = 2 ^ h) (hB : B = 2 ^ H)
    (hhH : h ≤ H) (hD : D = B ^ s) (hs : 1 ≤ s) (hD' : D' = B ^ (s * K))
    (hK : b ^ K + b ≤ B) (hz : z + b < B) (hmask : D * Mk + b + D' = Mk + b * D' + 1)
    (hword : U + b * q = z + D * q) :
    Mk < D' ∧ (BitIncl U Mk → U = ∑ i ∈ range K, z / b ^ i % b * D ^ i) := by
  have hb1 : 1 ≤ b := hb ▸ Nat.one_le_two_pow
  have hbK : 1 ≤ b ^ K := Nat.one_le_pow _ _ hb1
  have hBD : B ≤ D := hD ▸ Nat.le_self_pow (by omega) B
  have hD'K : D' = D ^ K := by rw [hD', hD, pow_mul]
  have hDE : D = 2 ^ (H * s) := by rw [hD, hB, pow_mul]
  have hD'1 : 1 ≤ D' := hD'K ▸ Nat.one_le_pow _ _ (by omega)
  have hm : (D - 1) * Mk = (b - 1) * (D ^ K - 1) := by
    rw [← hD'K]
    zify [hb1, hD'1, (by omega : 1 ≤ D)] at hmask ⊢
    linear_combination hmask
  obtain ⟨hMk, hMlt⟩ := mask_eq (by omega) (by omega) hm
  refine ⟨hD'K ▸ hMlt, fun hincl => ?_⟩
  rw [hMk, hb, hDE, bitIncl_mask_iff (hhH.trans (Nat.le_mul_of_pos_right _ hs)), ← hb,
    ← hDE] at hincl
  obtain ⟨u, hu, rfl⟩ := hincl
  -- the word reduces modulo `D - b` to the base-`b` word of its digits, and to `z`
  have hU : ∑ i ∈ range K, u i * D ^ i = z + (D - b) * q := by
    zify [(by omega : b ≤ D)] at hword ⊢
    linear_combination hword
  have hmod : ∑ i ∈ range K, u i * b ^ i ≡ z [MOD D - b] :=
    (Nat.sum_mul_pow_modEq u (Nat.modEq_sub (by omega : b ≤ D))).symm.trans
      (hU ▸ Nat.add_mul_mod_self_left z (D - b) q)
  have hyz : ∑ i ∈ range K, u i * b ^ i = z := by
    have := Nat.sum_range_mul_pow_lt hu
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact sum_congr rfl fun i hi => by
    rw [← hyz, Nat.sum_range_mul_pow_div_pow_mod hu (mem_range.1 hi)]

/-- **A word in its mask** (completeness). Let `b = 2 ^ h`, `B = 2 ^ H`, `h ≤ H`, and let
`D = B ^ s` with `s ≥ 1` and `D' = B ^ (s K)`. The word with `K` digits `u i < b` in the radix
`D` is bitwise included in its mask `(b - 1) ∑ i < K, D ^ i`; the mask satisfies the mask
equation; the word satisfies the word equation with the base-`b` word of its digits, for some
quotient `q`; and both are below `D'`. -/
theorem word_complete {h H s K b B D D' : ℕ} (hb : b = 2 ^ h) (hB : B = 2 ^ H) (hhH : h ≤ H)
    (hD : D = B ^ s) (hs : 1 ≤ s) (hD' : D' = B ^ (s * K)) {u : ℕ → ℕ}
    (hu : ∀ i < K, u i < b) :
    BitIncl (∑ i ∈ range K, u i * D ^ i) ((b - 1) * ∑ i ∈ range K, D ^ i) ∧
      D * ((b - 1) * ∑ i ∈ range K, D ^ i) + b + D' =
        (b - 1) * ∑ i ∈ range K, D ^ i + b * D' + 1 ∧
      (∃ q, ∑ i ∈ range K, u i * D ^ i + b * q = ∑ i ∈ range K, u i * b ^ i + D * q) ∧
      ∑ i ∈ range K, u i * D ^ i < D' ∧ (b - 1) * ∑ i ∈ range K, D ^ i < D' := by
  have hDE : D = 2 ^ (H * s) := by rw [hD, hB, pow_mul]
  have hhE : h ≤ H * s := hhH.trans (Nat.le_mul_of_pos_right _ hs)
  have hbD : b ≤ D := hb ▸ hDE ▸ Nat.pow_le_pow_right two_pos hhE
  have hb1 : 1 ≤ b := hb ▸ Nat.one_le_two_pow
  have hD'K : D' = D ^ K := by rw [hD', hD, pow_mul]
  have hD'1 : 1 ≤ D' := hD'K ▸ Nat.one_le_pow _ _ (by omega)
  have hgeo := sub_one_mul_sum_pow D K
  have hle : ∑ i ∈ range K, u i * b ^ i ≤ ∑ i ∈ range K, u i * D ^ i :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbD i)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1
    (Nat.sum_mul_pow_modEq (e := id) u (Nat.modEq_sub hbD)).symm
  have hincl := (bitIncl_mask_iff (U := ∑ i ∈ range K, u i * D ^ i) hhE).2
    ⟨u, hb ▸ hu, by rw [hDE]⟩
  rw [← hb, ← hDE] at hincl
  refine ⟨hincl, ?_, ⟨q, ?_⟩, ?_, ?_⟩
  · have hDK : 1 ≤ D ^ K := hD'K ▸ hD'1
    rw [hD'K]
    zify [hb1, hDK, (by omega : 1 ≤ D)] at hgeo ⊢
    linear_combination (↑b - 1) * hgeo
  · zify [hle, hbD] at hq ⊢
    linear_combination hq
  · exact hD'K ▸ Nat.sum_range_mul_pow_lt fun i hi => (hu i hi).trans_le hbD
  · calc (b - 1) * ∑ i ∈ range K, D ^ i ≤ (D - 1) * ∑ i ∈ range K, D ^ i :=
          Nat.mul_le_mul_right _ (by omega)
      _ < D' := by rw [hgeo, ← hD'K]; omega

/-- Five words below `2 ^ G` (the last one need not be), concatenated in the radix `2 ^ G`, are
bitwise included in five masks below `2 ^ G` concatenated in the same radix exactly when each
word is included in its mask. -/
theorem bitIncl_concat_iff {G U₀ U₁ U₂ U₃ U₄ M₀ M₁ M₂ M₃ M₄ : ℕ} (hU₀ : U₀ < 2 ^ G)
    (hU₁ : U₁ < 2 ^ G) (hU₂ : U₂ < 2 ^ G) (hU₃ : U₃ < 2 ^ G) (hM₀ : M₀ < 2 ^ G)
    (hM₁ : M₁ < 2 ^ G) (hM₂ : M₂ < 2 ^ G) (hM₃ : M₃ < 2 ^ G) :
    BitIncl (U₀ + 2 ^ G * (U₁ + 2 ^ G * (U₂ + 2 ^ G * (U₃ + 2 ^ G * U₄))))
        (M₀ + 2 ^ G * (M₁ + 2 ^ G * (M₂ + 2 ^ G * (M₃ + 2 ^ G * M₄)))) ↔
      BitIncl U₀ M₀ ∧ BitIncl U₁ M₁ ∧ BitIncl U₂ M₂ ∧ BitIncl U₃ M₃ ∧ BitIncl U₄ M₄ := by
  rw [bitIncl_add_two_pow_mul hU₀ hM₀, bitIncl_add_two_pow_mul hU₁ hM₁,
    bitIncl_add_two_pow_mul hU₂ hM₂, bitIncl_add_two_pow_mul hU₃ hM₃]

/-! ### The readout -/

/-- The stride word `j`: the digits `n i`, `i < K`, in the radix `B ^ K ^ j`. -/
def strideWord (K B : ℕ) (n : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ range K, n i * (B ^ K ^ j) ^ i

/-- The product of the four stride words has the quartic monomials as its base-`B` digits. -/
theorem prod_strideWord (K B : ℕ) (n : ℕ → ℕ) :
    strideWord K B n 0 * strideWord K B n 1 * strideWord K B n 2 * strideWord K B n 3 =
      ∑ a ∈ range (K ^ 4), quartMono K n a * B ^ a := by
  rw [sum_range_pow_four]
  unfold strideWord
  rw [sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun r hr => sum_congr rfl fun q hq => ?_
  rw [quartMono_quartIndex n (mem_range.1 hi) (mem_range.1 hj) (mem_range.1 hr) (mem_range.1 hq),
    quartIndex]
  ring

/-- **The readout.** If the digits `n i` are below `b`, the weights below `b₀`, and
`K ⁴ b ⁴ b₀ ≤ B`, the base-`B` digit at `K ⁴ - 1` of the product of the four stride words and the
word with the weights in reverse order is the weighted quartic sum. -/
theorem readout_digit {K B b b₀ : ℕ} (hK : 1 ≤ K) {n w : ℕ → ℕ} (hn : ∀ i < K, n i < b)
    (hw : ∀ a < K ^ 4, w a < b₀) (hB : K ^ 4 * b ^ 4 * b₀ ≤ B) :
    strideWord K B n 0 * strideWord K B n 1 * strideWord K B n 2 * strideWord K B n 3 *
        (∑ i ∈ range (K ^ 4), w (K ^ 4 - 1 - i) * B ^ i) / B ^ (K ^ 4 - 1) % B =
      ∑ a ∈ range (K ^ 4), w a * quartMono K n a := by
  have hK4 : 0 < K ^ 4 := by positivity
  have hnK (i : ℕ) : n (i % K) ≤ b - 1 := by have := hn (i % K) (Nat.mod_lt _ hK); omega
  have hq (a : ℕ) (_ : a < K ^ 4) : quartMono K n a ≤ (b - 1) ^ 4 :=
    calc quartMono K n a ≤ (b - 1) * (b - 1) * (b - 1) * (b - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hnK _) (hnK _)) (hnK _)) (hnK _)
      _ = (b - 1) ^ 4 := by ring
  have hv (i : ℕ) (hi : i < K ^ 4) : w (K ^ 4 - 1 - i) ≤ b₀ - 1 := by
    have := hw (K ^ 4 - 1 - i) (by omega); omega
  have hBlt : K ^ 4 * ((b - 1) ^ 4 * (b₀ - 1)) < B := by
    have hb₀ : 1 ≤ b₀ := (Nat.zero_le _).trans_lt (hw 0 hK4)
    have h1 : (b - 1) ^ 4 * (b₀ - 1) < b ^ 4 * b₀ :=
      calc (b - 1) ^ 4 * (b₀ - 1) ≤ b ^ 4 * (b₀ - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 4)
        _ < b ^ 4 * b₀ := Nat.mul_lt_mul_of_pos_left (by omega)
            (pow_pos ((Nat.zero_le _).trans_lt (hn 0 hK)) 4)
    calc K ^ 4 * ((b - 1) ^ 4 * (b₀ - 1)) < K ^ 4 * (b ^ 4 * b₀) :=
          Nat.mul_lt_mul_of_pos_left h1 hK4
      _ ≤ B := by rw [← mul_assoc]; exact hB
  rw [prod_strideWord, mul_sum_div_pow_mod hK4 hq hv hBlt]
  exact sum_congr rfl fun a ha => by
    rw [show K ^ 4 - 1 - (K ^ 4 - 1 - a) = a by have := mem_range.1 ha; omega, mul_comm]

/-- The sum of the digits of a word in the radix `B` is its remainder modulo `B - 1`, when it is
below `B - 1`. -/
theorem sum_digits_eq_mod {K B : ℕ} {n : ℕ → ℕ} (hS : ∑ i ∈ range K, n i < B - 1) :
    (∑ i ∈ range K, n i * B ^ i) % (B - 1) = ∑ i ∈ range K, n i := by
  have h := Nat.sum_mul_pow_modEq (s := range K) (e := fun i => i) n
    (Nat.modEq_sub (by omega : 1 ≤ B))
  simp only [one_pow, mul_one] at h
  exact Eq.trans h (Nat.mod_eq_of_lt hS)

end PosetLaws.Undecidability
