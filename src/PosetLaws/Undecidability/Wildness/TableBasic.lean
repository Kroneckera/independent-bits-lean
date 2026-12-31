/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Table

/-!
# The fixed table at the even addresses

The reading record `(-1, b, p)` is fully active at `y = 0` (`readRecord_ramp_zero`). The address
`⟨i, n, r⟩` determines `(r, i, n)`, since Cantor's pairing is injective, so the records of the
fixed table at `2⟨i, n, r⟩` are exactly the reading records of the values of `Φ(i, n)`
(`mem_fixedTable_even_iff`): at most one. The sample `q_{2j}(0)` is the cap `δ_j`
(`sampleCap_two_mul_zero`). The numerator `p = ⌊b √(k+1) + 1/2⌋` gives
`|(p/b)² - (k+1)| ≤ (k+2)/b` (`abs_sq_readNum_div_sub_le`), and `b ≥ 8 (k + 2)` at every address
`e ≥ 1` (`eight_mul_le_readScale`).

Outline: GUIDE.md §11.8 and §11.12.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set FourPortPrice GateMachine

/-- The reading record is fully active at `y = 0`. -/
theorem readRecord_ramp_zero (e k : ℕ) : (readRecord e k).ramp 0 = 1 := by
  unfold Record.ramp tent
  norm_num

/-- The offset is at most the address. -/
theorem le_readAddress (r i n : ℕ) : r ≤ readAddress r i n := by
  unfold readAddress
  exact Nat.right_le_cantorPair _ _

/-- The address `⟨i, n, r⟩` determines `r`, `i` and `n`. -/
theorem readAddress_inj {r i n r' i' n' : ℕ} (h : readAddress r i n = readAddress r' i' n') :
    r = r' ∧ i = i' ∧ n = n' := by
  unfold readAddress at h
  obtain ⟨h1, hr⟩ := Nat.cantorPair_injective h
  obtain ⟨hi, hn⟩ := Nat.cantorPair_injective h1
  exact ⟨hr, hi, hn⟩

/-- The records of the fixed table at the even address `2⟨i, n, r⟩` are the reading records of
the values of `Φ(i, n)`. -/
theorem mem_fixedTable_even_iff {r i n : ℕ} {ρ : Record} :
    (2 * readAddress r i n, ρ) ∈ fixedTable ↔
      ∃ k ∈ phi i n, ρ = readRecord (2 * readAddress r i n) k := by
  simp only [fixedTable]
  constructor
  · rintro (⟨i', hi, -⟩ | ⟨i', n', r', k, hk, he, hρ⟩)
    · exfalso
      have hi' : 2 * readAddress r i n = 2 * i' + 1 := hi
      omega
    · have he' : 2 * readAddress r i n = 2 * readAddress r' i' n' := he
      have hA : readAddress r i n = readAddress r' i' n' := by omega
      obtain ⟨rfl, rfl, rfl⟩ := readAddress_inj hA
      exact ⟨k, hk, hρ⟩
  · rintro ⟨k, hk, rfl⟩
    exact Or.inr ⟨i, n, r, k, hk, rfl, rfl⟩

/-- When `Φ(i, n) = k`, the reading record of `k` lies at the even address `2⟨i, n, r⟩`. -/
theorem readRecord_mem_fixedTable {r i n k : ℕ} (hk : k ∈ phi i n) :
    (2 * readAddress r i n, readRecord (2 * readAddress r i n) k) ∈ fixedTable :=
  mem_fixedTable_even_iff.2 ⟨k, hk, rfl⟩

/-- When `Φ(i, n) = k`, the reading record of `k` is the only record at `2⟨i, n, r⟩`. -/
theorem eq_readRecord_of_mem_fixedTable {r i n k : ℕ} (hk : k ∈ phi i n) {ρ : Record}
    (hρ : (2 * readAddress r i n, ρ) ∈ fixedTable) : ρ = readRecord (2 * readAddress r i n) k := by
  obtain ⟨k', hk', rfl⟩ := mem_fixedTable_even_iff.1 hρ
  rw [Part.mem_unique hk' hk]

/-- The sample of the even address `2j` at `y = 0` is the cap `δ_j`. -/
theorem sampleCap_two_mul_zero (τ : ℝ) (j : ℕ) : sampleCap τ (2 * j) 0 = readCap τ j := by
  have h4 : (4 : ℝ) * 2 ^ (-(3 * ((2 * j : ℕ) : ℤ) + 5)) = 2 ^ (-(6 * (j : ℤ) + 3)) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    push_cast
    ring
  unfold sampleCap readCap
  rw [← h4]
  ring

/-- If `s² ≤ 4 N² (k+1) < (s+1)²` and `2P = s + 1` or `s = 2P`, then `|P² - N²(k+1)| ≤ (k+2) N`
for `N ≥ 8`: the integer nearest to `N √(k+1)` is within `(k+2) N` of the root. -/
theorem abs_sq_sub_le_of_sqrt_bounds {N k P s : ℝ} (hN : 8 ≤ N) (hk : 0 ≤ k) (hP : 0 ≤ P)
    (hs1 : s ^ 2 ≤ 4 * N ^ 2 * (k + 1)) (hs2 : 4 * N ^ 2 * (k + 1) < (s + 1) ^ 2)
    (hpar : s + 1 = 2 * P ∨ s = 2 * P) : |P ^ 2 - N ^ 2 * (k + 1)| ≤ (k + 2) * N := by
  have hup : P ^ 2 - N ^ 2 * (k + 1) ≤ P ∧ N ^ 2 * (k + 1) - P ^ 2 ≤ P + 1 / 4 ∧
      P ^ 2 - P ≤ N ^ 2 * (k + 1) + 1 / 4 := by
    rcases hpar with h | h
    · have hs : s = 2 * P - 1 := by linarith
      rw [hs] at hs1 hs2
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [h] at hs1 hs2
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨h1, h2, h3⟩ := hup
  have hT : 0 ≤ N * (k + 1) := by nlinarith
  have hXT : N ^ 2 * (k + 1) ≤ (N * (k + 1)) ^ 2 := by
    have h4 : (N * (k + 1)) ^ 2 - N ^ 2 * (k + 1) = N ^ 2 * (k + 1) * k := by ring
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg N) (by linarith : (0 : ℝ) ≤ k + 1)) hk]
  have hPT : P ≤ N * (k + 1) + 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- `p = ⌊b √(k+1) + 1/2⌋` gives `|(p/b)² - (k+1)| ≤ (k+2)/b`. -/
theorem abs_sq_readNum_div_sub_le (e k : ℕ) :
    |((readNum e k : ℝ) / readScale e k) ^ 2 - ((k : ℝ) + 1)| ≤ ((k : ℝ) + 2) / readScale e k := by
  have hN8 : (8 : ℝ) ≤ (readScale e k : ℝ) := by exact_mod_cast eight_le_readScale e k
  have hNpos : (0 : ℝ) < (readScale e k : ℝ) := by linarith
  have hs1 : (Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) : ℝ) ^ 2 ≤
      4 * (readScale e k : ℝ) ^ 2 * ((k : ℝ) + 1) := by
    have h : Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) ^ 2 ≤ 4 * readScale e k ^ 2 * (k + 1) :=
      Nat.sqrt_le' _
    exact_mod_cast h
  have hs2 : 4 * (readScale e k : ℝ) ^ 2 * ((k : ℝ) + 1) <
      ((Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) : ℝ) + 1) ^ 2 := by
    have h : 4 * readScale e k ^ 2 * (k + 1) <
        (Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) + 1) ^ 2 := Nat.lt_succ_sqrt' _
    exact_mod_cast h
  have hpar : (Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) : ℝ) + 1 = 2 * (readNum e k : ℝ) ∨
      (Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) : ℝ) = 2 * (readNum e k : ℝ) := by
    have h : Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) + 1 = 2 * readNum e k ∨
        Nat.sqrt (4 * readScale e k ^ 2 * (k + 1)) = 2 * readNum e k := by
      unfold readNum
      omega
    exact_mod_cast h
  have key := abs_sq_sub_le_of_sqrt_bounds hN8 (Nat.cast_nonneg k) (Nat.cast_nonneg _) hs1 hs2 hpar
  have eq : ((readNum e k : ℝ) / readScale e k) ^ 2 - ((k : ℝ) + 1) =
      ((readNum e k : ℝ) ^ 2 - (readScale e k : ℝ) ^ 2 * ((k : ℝ) + 1)) /
        (readScale e k : ℝ) ^ 2 := by
    field_simp
  rw [eq, abs_div, abs_of_pos (pow_pos hNpos 2), div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
  nlinarith [mul_le_mul_of_nonneg_right key hNpos.le]

/-- At an address `e ≥ 1`, the scale is at least `8 (k + 2)`. -/
theorem eight_mul_le_readScale {e : ℕ} (he : 1 ≤ e) (k : ℕ) : 8 * (k + 2) ≤ readScale e k := by
  have hM := four_le_priceExp
  have h : 4 * (e + k + 1) ≤ priceExp * (e + k + 1) := Nat.mul_le_mul_right _ hM
  have hE : k + 5 ≤ 2 * priceExp * (e + k + 1) - (3 * e + 5) := by
    rw [mul_assoc]
    omega
  have h1 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
  unfold readScale
  calc 8 * (k + 2) ≤ 8 * 2 ^ (k + 2) := by linarith
    _ = 2 ^ (k + 5) := by ring
    _ ≤ 2 ^ (2 * priceExp * (e + k + 1) - (3 * e + 5)) := Nat.pow_le_pow_right (by norm_num) hE

end PosetLaws.Undecidability.Wildness
