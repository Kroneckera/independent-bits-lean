/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Analysis.NearInteger
public import PosetLaws.Undecidability.CombLaw.Coefficients
public import PosetLaws.Undecidability.CombLaw.Law
public import PosetLaws.Undecidability.IntegerTest

/-!
# A register that holds a natural multiple of its scale

Outline: GUIDE.md §6.7. Statements on real numbers and on the comparison law `w₁₂(s, t)`, used by
both display constructions (`QuadValidity`, `GateMachine`).

A register `v ≥ 0` has the scale `x`, `0 < x ≤ 1/16`. A gate gives the parameter `s` of a comparison
law with `s (v + 8 x) ≈ x`, so that `1/s ≈ v/x + 8`; the exposure is `t ≈ x^512`. If the law
`w₁₂(s, t)` is near a law in the closure of the finite image laws of `B 12`, then `1/s` is near an
integer by the robust integer test, and `v` is near a natural multiple of `x`.

* `reciprocal_bounds`, `abs_inv_sub_div_sub_eight_le`: the reciprocal gate gives `x/4 ≤ s < 1/6` and
  `|1/s - v/x - 8| ≤ 44 δ / x²`.
* `sum_abs_w12_sub_le`: if the atoms of a law are nearly the polynomials of the comparison law up to
  a common factor `q`, then the law is near `w₁₂(s, t)`: its total mass determines the factor.
* `exists_int_abs_inv_sub_le`: the integer test at the scale `x`, with error `2⁶⁶ x²⁵`.
* `exists_nat_abs_div_sub_le`: `v/x` is as near to a natural number as the two errors say.
-/

@[expose] public section

open Finset PosetLaws.Tools

namespace PosetLaws.Undecidability.Rounding

/-! ### The reciprocal gate -/

/-- **Reciprocal bounds.** If `9 g ≈ v + 8x`, `9 p ≈ x` and `p ≈ s g` up to `δ ≤ x/100`, with
`0 ≤ v ≤ 2`, `0 ≤ s` and `0 < x ≤ 1/16`, then `x/4 ≤ s < 1/6`. -/
theorem reciprocal_bounds {x v g s p δ : ℝ} (hx : 0 < x) (hx16 : x ≤ 1 / 16)
    (hδ : δ ≤ x / 100) (hv0 : 0 ≤ v) (hv2 : v ≤ 2) (hs0 : 0 ≤ s)
    (hg : |9 * g - v - 8 * x| ≤ δ) (hp : |9 * p - x| ≤ δ) (hps : |p - s * g| ≤ δ) :
    x / 4 ≤ s ∧ s < 1 / 6 := by
  rw [abs_le] at hg hp hps
  have hsu : s * g ≤ s * (3 / 10) := mul_le_mul_of_nonneg_left (by linarith) hs0
  refine ⟨by linarith, not_le.1 fun h6 => ?_⟩
  have h : 1 / 6 * ((8 * x - δ) / 9) ≤ s * g :=
    mul_le_mul h6 (by linarith) (by linarith) hs0
  linarith

/-- **The reciprocal reads the register.** If `9 g ≈ v + 8x`, `9 p ≈ x` and `p ≈ s g` up to `δ`,
with `x/4 ≤ s < 1/6`, then `|1/s - v/x - 8| ≤ 44 δ / x²`. -/
theorem abs_inv_sub_div_sub_eight_le {x v g s p δ : ℝ} (hx : 0 < x) (hs4 : x / 4 ≤ s)
    (hs6 : s < 1 / 6) (hg : |9 * g - v - 8 * x| ≤ δ) (hp : |9 * p - x| ≤ δ)
    (hps : |p - s * g| ≤ δ) : |1 / s - v / x - 8| ≤ 44 * δ / x ^ 2 := by
  have hs : 0 < s := by linarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hg
  have hsg : |s * (9 * g - v - 8 * x)| ≤ 1 / 6 * δ := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_mul hs6.le hg (abs_nonneg _) (by norm_num)
  have hD : |x - s * (v + 8 * x)| ≤ 11 * δ := by
    rw [abs_le] at hsg hp hps ⊢
    constructor <;> linarith
  rw [show 1 / s - v / x - 8 = (x - s * (v + 8 * x)) / (s * x) by field_simp; ring, abs_div,
    abs_of_pos (mul_pos hs hx), div_le_div_iff₀ (mul_pos hs hx) (pow_pos hx 2)]
  calc |x - s * (v + 8 * x)| * x ^ 2 ≤ 11 * δ * x ^ 2 := by gcongr
    _ = 44 * δ * (x / 4 * x) := by ring
    _ ≤ 44 * δ * (s * x) := by gcongr

/-! ### The atoms of the comparison law -/

/-- **One atom.** If the monomials `M a j` are within `δ'` of `q sᵃ tʲ` and `720 w` is within `δ` of
`∑ c(y, a, j) M a j`, then `720 w` is within `δ + (∑ |c(y, ·, ·)|) δ'` of
`720 q N³ w₁₂(s, t)(y)`, `N = countNorm s t`. -/
theorem abs_atom_sub_le {s t q w δ δ' : ℝ} {M : ℕ → ℕ → ℝ} (y : Cube 12) (hs : s ≠ 1)
    (hN : countNorm s t ≠ 0) (hM : ∀ a ≤ 5, ∀ j ≤ 9, |M a j - q * s ^ a * t ^ j| ≤ δ')
    (hw : |720 * w - ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * M a j| ≤ δ) :
    |720 * w - 720 * (q * countNorm s t ^ 3 * w12 s t y)| ≤
      δ + (∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)|) * δ' := by
  have e : 720 * (q * countNorm s t ^ 3 * w12 s t y) =
      ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * (q * s ^ a * t ^ j) := by
    rw [show 720 * (q * countNorm s t ^ 3 * w12 s t y) =
      q * (720 * countNorm s t ^ 3 * w12 s t y) by ring, w12_eq_combCoeff hs hN y, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  refine (abs_sub_le _ _ _).trans (add_le_add hw ?_)
  rw [e, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM a (Nat.lt_succ_iff.1 (mem_range.1 ha)) j
    (Nat.lt_succ_iff.1 (mem_range.1 hj))) (abs_nonneg _)

/-- A constant summed over the `4096` atoms of `B 12`. -/
private theorem sum_cube_const (δ : ℝ) : ∑ _y : Cube 12, δ = 4096 * δ := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **All atoms.** The sum of `abs_atom_sub_le` over the `4096` atoms. -/
theorem sum_abs_sub_mul_w12_le {s t q δ δ' : ℝ} {M : ℕ → ℕ → ℝ} {w : Cube 12 → ℝ}
    (hs : s ≠ 1) (hN : countNorm s t ≠ 0)
    (hM : ∀ a ≤ 5, ∀ j ≤ 9, |M a j - q * s ^ a * t ^ j| ≤ δ')
    (hw : ∀ y, |720 * w y - ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * M a j| ≤ δ) :
    ∑ y, |w y - q * countNorm s t ^ 3 * w12 s t y| ≤ (4096 * δ + combCoeffMass * δ') / 720 := by
  rw [le_div_iff₀ (by norm_num), sum_mul]
  calc ∑ y, |w y - q * countNorm s t ^ 3 * w12 s t y| * 720
      ≤ ∑ y, (δ + (∑ a ∈ range 6, ∑ j ∈ range 10, |(combCoeff y a j : ℝ)|) * δ') :=
        sum_le_sum fun y _ => by
          have h := abs_atom_sub_le y hs hN hM (hw y)
          rwa [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 720), mul_comm] at h
    _ = 4096 * δ + combCoeffMass * δ' := by
        rw [sum_add_distrib, sum_cube_const, ← sum_mul, combCoeffMass]

/-- **The register law is near the comparison law.** Let the atoms `w` be nearly the polynomials of
the comparison law up to a factor `q`, with total mass nearly `1`, and let `ν` be near `w` atom by
atom. Then `w₁₂(s, t)` is within `4200 δ + combCoeffMass · δ'` of `ν` in `ℓ¹`. -/
theorem sum_abs_w12_sub_le {s t q δ δ' : ℝ} {M : ℕ → ℕ → ℝ} {w ν : Cube 12 → ℝ}
    (hs0 : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t)
    (hM : ∀ a ≤ 5, ∀ j ≤ 9, |M a j - q * s ^ a * t ^ j| ≤ δ')
    (hw : ∀ y, |720 * w y - ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * M a j| ≤ δ)
    (hsum : |∑ y, w y - 1| ≤ δ) (hν : ∀ y, |w y - ν y| ≤ δ) :
    ∑ y, |w12 s t y - ν y| ≤ 4200 * δ + combCoeffMass * δ' := by
  obtain ⟨Q, hQ⟩ : ∃ Q, q * countNorm s t ^ 3 = Q := ⟨_, rfl⟩
  have hE := sum_abs_sub_mul_w12_le (by linarith) (countNorm_pos (by linarith) ht.le).ne' hM hw
  have hsumw : ∑ y, w12 s t y = 1 := sum_w12 hs0 hs6 ht
  rw [hQ] at hE
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hsum
  have hδ' : 0 ≤ δ' := (abs_nonneg _).trans (hM 0 (by norm_num) 0 (by norm_num))
  have hX : 0 ≤ combCoeffMass * δ' := mul_nonneg combCoeffMass_nonneg hδ'
  -- the total mass gives the factor
  have h1 : |1 - Q| ≤ (4096 * δ + combCoeffMass * δ') / 720 + δ := by
    calc |1 - Q| = |∑ y, (w y - Q * w12 s t y) - (∑ y, w y - 1)| := by
          rw [sum_sub_distrib, ← mul_sum, hsumw]
          congr 1
          ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans hE) hsum)
  have hpt : ∀ y, |w12 s t y - ν y| ≤ |1 - Q| * w12 s t y + |w y - Q * w12 s t y| + δ := by
    intro y
    calc |w12 s t y - ν y| = |(1 - Q) * w12 s t y - (w y - Q * w12 s t y) + (w y - ν y)| := by
          congr 1
          ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans_eq
          (by rw [abs_mul, abs_of_nonneg (w12_nonneg hs0 hs6 ht y)])) (hν y))
  calc ∑ y, |w12 s t y - ν y|
      ≤ ∑ y, (|1 - Q| * w12 s t y + |w y - Q * w12 s t y| + δ) := sum_le_sum fun y _ => hpt y
    _ = |1 - Q| + ∑ y, |w y - Q * w12 s t y| + 4096 * δ := by
        rw [sum_add_distrib, sum_add_distrib, sum_cube_const, ← mul_sum, hsumw, mul_one]
    _ ≤ 4200 * δ + combCoeffMass * δ' := by linarith

/-! ### The integer test -/

/-- **The integer test at the scale `x`.** For `0 < x ≤ 1/16`, `x/4 ≤ s < 1/6` and
`0 < t ≤ 2 x^512`: if `w₁₂(s, t)` is within `t^100` of a law in the closure of the finite image
laws, then `1/s` is within `2⁶⁶ x²⁵` of an integer. -/
theorem exists_int_abs_inv_sub_le {x s t : ℝ} (hx : 0 < x) (hx16 : x ≤ 1 / 16) (hs4 : x / 4 ≤ s)
    (hs6 : s < 1 / 6) (ht : 0 < t) (htx : t ≤ 2 * x ^ 512) {ν : Cube 12 → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Cube 12))) (hdist : ∑ y, |w12 s t y - ν y| ≤ t ^ 100) :
    ∃ N : ℤ, |1 / s - N| ≤ 2 ^ 66 * x ^ 25 := by
  have hs : 0 < s := by linarith
  have ht' : t ≤ 1 / 1000 := calc
    t ≤ 2 * x ^ 3 := htx.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le (by linarith) (by norm_num)) zero_le_two)
    _ ≤ 2 * (1 / 16) ^ 3 := by gcongr
    _ ≤ 1 / 1000 := by norm_num
  have hT : t ^ ((1 : ℝ) / 16) ≤ 2 * x ^ 32 := calc
    t ^ ((1 : ℝ) / 16) ≤ ((2 * x ^ 32) ^ 16) ^ ((1 : ℝ) / 16) := by
        refine Real.rpow_le_rpow ht.le (htx.trans ?_) (by norm_num)
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 2 * x ^ 32 := by
        rw [one_div]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := integer_test_explicit hs hs6 ht ht' hν hdist
  refine ⟨N, hN.trans ?_⟩
  calc 2 ^ 51 * t ^ ((1 : ℝ) / 16) / s ^ 7 ≤ 2 ^ 51 * (2 * x ^ 32) / (x / 4) ^ 7 := by gcongr
    _ = 2 ^ 66 * x ^ 25 := by
        field_simp
        norm_num

/-- **Back to the register.** If `1/s` is within `a` of `v/x + 8` and within `b` of an integer, and
`v/x ≥ 0`, then `v/x` is within `a + b` of a natural number. -/
theorem exists_nat_abs_div_sub_le {v x s a b : ℝ} {N : ℤ} (hv : 0 ≤ v / x)
    (h₁ : |1 / s - v / x - 8| ≤ a) (h₂ : |1 / s - N| ≤ b) : ∃ n : ℕ, |v / x - n| ≤ a + b := by
  refine ⟨(N - 8).toNat, (abs_sub_toNat_le hv _).trans ?_⟩
  calc |v / x - ((N - 8 : ℤ) : ℝ)| = |(1 / s - N) - (1 / s - v / x - 8)| := by
        push_cast
        congr 1
        ring
    _ ≤ a + b := (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (add_comm _ _))

end PosetLaws.Undecidability.Rounding
