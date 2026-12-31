/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Equations
public import Percolation.Undecidability.Syntax.Rounding

/-!
# Solutions of an equation from approximate reciprocals of integers

Let `P` be an integer polynomial of degree at most `g` in the unknowns `0, …, b - 1`. The
substitution `zᵢ = 1 / sᵢ`, multiplied by `(∏ sᵢ) ^ g`, gives a polynomial in the numbers `sᵢ`
(`recipValue b g P s`, `recipValue_eq`).

`solvable_of_abs_recipValue_le`: let `x > 0` be tiny, `N x ≤ 2` for the explicit natural number
`N = zeroConst g C (‖P‖₁ + 1)`. If the numbers `sᵢ ∈ (0, 1]` have a product of at least `x / 2`, if
`1 / sᵢ` is within `C x ^ (g + 2)` of an integer, and if the value `recipValue b g P s` is at most
`C (‖P‖₁ + 1) x ^ (g + 2)`, then the equation `P = 0` is solvable in positive integers. This is the
arithmetic of the explicit reductions, with constants that are computed from `P`.
-/

@[expose] public section

open Finset
open PosetLaws

namespace Percolation

/-! ### The polynomial in the reciprocals -/

/-- The value of `(∏ sᵢ) ^ g P(1 / s₀, …, 1 / s_{b - 1})`, expanded: a monomial `c ∏ zᵢ ^ eᵢ` of `P`
gives `c ∏ sᵢ ^ (g - eᵢ)`. -/
noncomputable def recipValue (b g : ℕ) (P : PolyList ℕ) (s : ℕ → ℝ) : ℝ :=
  (P.map fun m => (m.1 : ℝ) * ∏ i ∈ range b, s i ^ (g - m.2.count i)).sum

variable {b g : ℕ} {P : PolyList ℕ} {s : ℕ → ℝ}

/-- **The value at the reciprocals** of nonzero numbers. -/
theorem recipValue_eq (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g)
    (hs : ∀ i < b, s i ≠ 0) :
    recipValue b g P s = (∏ i ∈ range b, s i) ^ g * P.eval fun i => (s i)⁻¹ := by
  rw [recipValue, PolyList.eval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have h₁ : (m.2.map fun i => (s i)⁻¹).prod = ∏ i ∈ range b, (s i)⁻¹ ^ m.2.count i := by
    rw [prod_list_map_count]
    refine prod_subset (fun k hk => mem_range.2 (hP m hm k (List.mem_toFinset.1 hk)))
      fun k _ hk => ?_
    rw [List.count_eq_zero_of_not_mem (by simpa using hk), pow_zero]
  rw [h₁, mul_left_comm, ← prod_pow, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  have hsi := hs i (mem_range.1 hi)
  have hc : m.2.count i ≤ g := List.count_le_length.trans (PolyList.degree_le_iff.1 hg m hm)
  rw [← Nat.sub_add_cancel hc, pow_add, Nat.sub_add_cancel hc, mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hsi, one_pow, mul_one]

/-! ### Solutions -/

/-- The constant of `solvable_of_abs_recipValue_le`. -/
def zeroConst (g C N : ℕ) : ℕ :=
  8 * (g + 1) * 3 ^ g * C * N

/-- **A solution from approximate reciprocals.** Let `N x ≤ 2` for the number
`N = zeroConst g C (‖P‖₁ + 1)`, where `C ≥ 1` and `g ≥ 1`. If `0 < sᵢ ≤ 1`, `∏ sᵢ ≥ x / 2`, every
`1 / sᵢ` is within `C x ^ (g + 2)` of a natural number, and the value of the polynomial in the
reciprocals is at most `C (‖P‖₁ + 1) x ^ (g + 2)`, then the equation is solvable. -/
theorem solvable_of_abs_recipValue_le (hP : P.UsesOnly {i | i < b}) (hg₁ : 1 ≤ g)
    (hg : P.degree ≤ g) {C : ℕ} (hC : 1 ≤ C) {x : ℝ} (hx : 0 < x)
    (hN : zeroConst g C (P.coeffSum + 1) * x ≤ 2) (hs₀ : ∀ i < b, 0 < s i)
    (hs₁ : ∀ i < b, s i ≤ 1) (hprod : x / 2 ≤ ∏ i ∈ range b, s i)
    (hk : ∀ i < b, ∃ k : ℕ, |(s i)⁻¹ - k| ≤ C * x ^ (g + 2))
    (hv : |recipValue b g P s| ≤ C * (P.coeffSum + 1) * x ^ (g + 2)) : P.HasPosRoot := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = P.coeffSum + 1 := ⟨_, rfl⟩
  have hN₁ : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg₁
  rw [← hNdef] at hN
  have hNc : (P.coeffSum : ℝ) + 1 = N := by exact_mod_cast hNdef.symm
  rw [hNc] at hv
  have h3 : (1 : ℝ) ≤ 3 ^ g := one_le_pow₀ (by norm_num)
  -- `4 (g + 1) 3 ^ g C N x ≤ 1`
  have hsmall : 4 * ((g : ℝ) + 1) * 3 ^ g * (C * N) * x ≤ 1 := by
    rw [zeroConst] at hN
    push_cast at hN
    linarith
  have hCN : (1 : ℝ) ≤ C * N := one_le_mul_of_one_le_of_one_le hCr hNr
  have hx4 : 4 * x ≤ 1 := by
    have h₁ : (1 : ℝ) ≤ ((g : ℝ) + 1) * 3 ^ g * (C * N) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h3) hCN
    linarith [mul_le_mul_of_nonneg_right h₁ hx.le]
  have hx1 : x ≤ 1 := by linarith
  -- the bound of the reciprocals
  have hA (i : ℕ) (hi : i < b) : (s i)⁻¹ ≤ 2 / x := by
    have h₁ : ∏ j ∈ range b, s j ≤ s i := by
      rw [← mul_prod_erase _ _ (mem_range.2 hi)]
      refine mul_le_of_le_one_right (hs₀ i hi).le (prod_le_one₀ (fun j hj => ?_) fun j hj => ?_)
      · exact (hs₀ j (mem_range.1 (mem_of_mem_erase hj))).le
      · exact hs₁ j (mem_range.1 (mem_of_mem_erase hj))
    rw [← inv_div]
    exact inv_anti₀ (half_pos hx) (hprod.trans h₁)
  choose! k hk using hk
  -- the value of the polynomial at the reciprocals
  have hval : |P.eval fun i => (s i)⁻¹| < 1 / 2 := by
    have h₁ := recipValue_eq hP hg fun i hi => (hs₀ i hi).ne'
    have h₂ : 0 < (x / 2) ^ g := by positivity
    have h₃ : (x / 2) ^ g * |P.eval fun i => (s i)⁻¹| ≤ C * N * x ^ (g + 2) := by
      refine le_trans ?_ hv
      rw [h₁, abs_mul, abs_of_nonneg (pow_nonneg ((half_pos hx).le.trans hprod) g)]
      gcongr
    have h₄ : C * N * x ^ (g + 2) < (x / 2) ^ g * (1 / 2) := by
      have h₅ : (2 : ℝ) ^ g ≤ 3 ^ g := pow_le_pow_left₀ (by norm_num) (by norm_num) g
      have h₆ : 2 ^ g * (C * N * x) ≤ 1 / 8 := by
        have h₇ : (3 : ℝ) ^ g * (C * N * x) * 2 ≤ 3 ^ g * (C * N * x) * (g + 1) := by
          gcongr
          linarith
        have h₈ : (2 : ℝ) ^ g * (C * N * x) ≤ 3 ^ g * (C * N * x) := by gcongr
        linarith
      calc (C : ℝ) * N * x ^ (g + 2) = (x / 2) ^ g * (2 ^ g * (C * N * x) * x) := by
            rw [div_pow, pow_add]
            field_simp
        _ ≤ (x / 2) ^ g * (1 / 8 * 1) := by gcongr
        _ < (x / 2) ^ g * (1 / 2) := by gcongr; norm_num
    exact lt_of_mul_lt_mul_left (h₃.trans_lt h₄) h₂.le
  -- rounding
  have hround : 2 * g * N * (2 / x + 1) ^ (g - 1) * (C * x ^ (g + 2)) ≤ 1 := by
    have h₁ : 2 / x + 1 ≤ 3 / x := by
      rw [div_add_one hx.ne']
      gcongr
      linarith
    calc 2 * g * N * (2 / x + 1) ^ (g - 1) * (C * x ^ (g + 2))
        ≤ 2 * g * N * (3 / x) ^ (g - 1) * (C * x ^ (g + 2)) := by gcongr
      _ = 2 * g * 3 ^ (g - 1) * (C * N) * x * x ^ 2 := by
          obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg₁
          rw [Nat.add_sub_cancel, div_pow, show g + 1 + 2 = g + 3 by rfl, pow_add x g 3]
          field_simp
      _ ≤ 2 * (g + 1) * 3 ^ g * (C * N) * x * 1 := by
          gcongr
          · linarith
          · norm_num
          · omega
          · exact pow_le_one₀ hx.le hx1
      _ ≤ 1 := by
          have : 0 ≤ ((g : ℝ) + 1) * 3 ^ g * (C * N) * x := by positivity
          linarith
  have h₁ := hP.eval_natCast_eq_zero (k := fun i => k i) hg₁ hg hN₁ (by omega)
    (A := 2 / x) (by rw [one_le_div₀ hx]; linarith) (fun i hi => (inv_pos.2 (hs₀ i hi)).le)
    hA hk hround hval
  -- the unknowns that do not occur are replaced by `1`
  refine (PolyList.hasPosRoot_iff ℝ).2 ⟨fun i => if i < b then k i else 1, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · exact h₁.2 i hi ((one_le_inv₀ (hs₀ i hi)).2 (hs₁ i hi))
    · exact one_pos
  · rw [← h₁.1]
    exact hP.eval_congr fun i hi => by simp only [ite_eq_left (show i < b from hi)]

end Percolation
