/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Analysis.PowEstimates
public import PosetLaws.Undecidability.RegisterRounding

/-!
# Rounding of a register of the gate machine

The rounding step of the display gate machine, as a statement about real numbers (GUIDE.md §11.4):
approximate register data with error `K η` and `η ≤ x^51201` force the register `v` within
`2⁶⁷ x²⁶` of a natural multiple of the scale `x` (`exists_register_rounding`).

The data of one register `v` with scale `x`: the exposure chain `ε₀ = x`, `ε_{r+1} ≈ ε_r²`
(`r < 9`), so `ε₉ ≈ x^512`; the slots `g ≈ (v + 8x)/9`, `p ≈ x/9`, `p ≈ s g`, so
`1/s ≈ v/x + 8`; the monomials `M r j ≈ q s^r ε₉^j` (`q = M 0 0`) along the product chains; the
nominal atoms `w y` of the register display with `720 w y ≈ ∑ c(y, a, j) M a j` (the atom
polynomials of the comparison law, `w12_eq_combCoeff`), total mass `≈ 1`, and a law `ν` of the
closure `U(B₁₂)` near `w`.

Proof in words, with `δ = max K 0 · η`: the squaring chain gives `|ε₉ - x^512| ≤ 4⁹ δ`
(`Rounding.abs_sub_pow_512_le`), and the product chains give `|M r j - q s^r ε₉^j| ≤ 2¹⁷ δ`
(`Rounding.abs_monomial_sub_le`). Then the general rounding of a register
(`Undecidability/RegisterRounding`) applies. All smallness conditions have the form `A x ≤ 1`
(`Rounding.mul_mul_le_pow`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset Undecidability.Rounding

namespace Rounding

/-! ### Smallness -/

/-- A smallness condition `B K x ≤ 1` turns an error `K η` with `η ≤ x^51201` into a power
`x^n`, `n ≤ 51200`. -/
theorem mul_mul_le_pow {x η K B : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hη : η ≤ x ^ 51201) (hn : n ≤ 51200) (hBK : 0 ≤ B * K) (hBKx : B * K * x ≤ 1) :
    B * (K * η) ≤ x ^ n := by
  have hpow : x ^ 51201 = x * x ^ 51200 := pow_succ' x 51200
  have hxn : 0 ≤ x ^ 51200 := pow_nonneg hx0 _
  have hle : x ^ 51200 ≤ x ^ n := pow_le_pow_of_le_one hx0 hx1 hn
  calc B * (K * η) = (B * K) * η := by ring
    _ ≤ (B * K) * x ^ 51201 := mul_le_mul_of_nonneg_left hη hBK
    _ = (B * K * x) * x ^ 51200 := by rw [hpow]; ring
    _ ≤ 1 * x ^ 51200 := mul_le_mul_of_nonneg_right hBKx hxn
    _ = x ^ 51200 := one_mul _
    _ ≤ x ^ n := hle

/-! ### Exposure -/

/-- **Exposure.** An approximate squaring chain from `ε 0 = x ∈ [0, 1]`, with values in `[0, 2]`
and step errors at most `δ`, ends within `4⁹ δ` of `x^512`. -/
theorem abs_sub_pow_512_le {x δ : ℝ} {ε : ℕ → ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hε : ∀ r ≤ 9, 0 ≤ ε r ∧ ε r ≤ 2) (h0 : ε 0 = x)
    (hsq : ∀ r < 9, |ε (r + 1) - ε r ^ 2| ≤ δ) :
    |ε 9 - x ^ 512| ≤ 4 ^ 9 * δ := by
  have h := PosetLaws.Tools.abs_sub_pow_two_pow_le_add one_le_two hε hx0 hx1 hsq
  have hS : ∑ i ∈ range 9, (2 * 2 : ℝ) ^ i ≤ 4 ^ 9 := by norm_num [sum_range_succ]
  rw [h0, sub_self, abs_zero, mul_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right hS ((abs_nonneg _).trans (hsq 0 (by norm_num))))

/-! ### Monomials -/

/-- **Monomial chains.** If `M (r+1) 0 ≈ M r 0 · s` (`r < 5`) and `M r (j+1) ≈ M r j · e`
(`r ≤ 5`, `j < 9`) up to `δ`, with `|s|, |e| ≤ 2`, then `|M r j - M 0 0 sʳ eʲ| ≤ 2¹⁷ δ`. -/
theorem abs_monomial_sub_le {s e δ : ℝ} {M : ℕ → ℕ → ℝ} (hs : |s| ≤ 2) (he : |e| ≤ 2)
    (hδ : 0 ≤ δ) (hcol : ∀ r < 5, |M (r + 1) 0 - M r 0 * s| ≤ δ)
    (hrow : ∀ r ≤ 5, ∀ j < 9, |M r (j + 1) - M r j * e| ≤ δ) :
    ∀ r ≤ 5, ∀ j ≤ 9, |M r j - M 0 0 * s ^ r * e ^ j| ≤ 2 ^ 17 * δ := by
  have hcolr : ∀ r ≤ 5, |M r 0 - M 0 0 * s ^ r| ≤ 160 * δ := by
    intro r hr
    have h := abs_sub_mul_prod_le_of_chain (c := fun k => M k 0) (b := fun _ => s) (B := 2)
      (η := δ) (n := r) (by norm_num) (fun k _ => hs) (fun k hk => hcol k (by omega))
    simp only [Finset.prod_const, Finset.card_range] at h
    have hr5 : (r : ℝ) ≤ 5 := by exact_mod_cast hr
    have hp5 : (2 : ℝ) ^ r ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hr
    have hA : (r : ℝ) * 2 ^ r ≤ 5 * 2 ^ 5 := mul_le_mul hr5 hp5 (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right hA hδ
    linarith
  have hrowj : ∀ r ≤ 5, ∀ j ≤ 9, |M r j - M r 0 * e ^ j| ≤ 4608 * δ := by
    intro r hr j hj
    have h := abs_sub_mul_prod_le_of_chain (c := fun k => M r k) (b := fun _ => e) (B := 2)
      (η := δ) (n := j) (by norm_num) (fun k _ => he) (fun k hk => hrow r hr k (by omega))
    simp only [Finset.prod_const, Finset.card_range] at h
    have hj9 : (j : ℝ) ≤ 9 := by exact_mod_cast hj
    have hp9 : (2 : ℝ) ^ j ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) hj
    have hA : (j : ℝ) * 2 ^ j ≤ 9 * 2 ^ 9 := mul_le_mul hj9 hp9 (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right hA hδ
    linarith
  intro r hr j hj
  have h1 := hrowj r hr j hj
  have h2 := hcolr r hr
  have he_j : |e ^ j| ≤ 2 ^ 9 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg e) he j).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hsplit : M r j - M 0 0 * s ^ r * e ^ j =
      (M r j - M r 0 * e ^ j) + e ^ j * (M r 0 - M 0 0 * s ^ r) := by ring
  rw [hsplit]
  have h3 : |e ^ j * (M r 0 - M 0 0 * s ^ r)| ≤ 2 ^ 9 * (160 * δ) := by
    rw [abs_mul]
    exact mul_le_mul he_j h2 (abs_nonneg _) (by positivity)
  calc |(M r j - M r 0 * e ^ j) + e ^ j * (M r 0 - M 0 0 * s ^ r)|
      ≤ |M r j - M r 0 * e ^ j| + |e ^ j * (M r 0 - M 0 0 * s ^ r)| := abs_add_le _ _
    _ ≤ 4608 * δ + 2 ^ 9 * (160 * δ) := add_le_add h1 h3
    _ ≤ 2 ^ 17 * δ := by linarith

/-! ### The register -/

/-- **Rounding with explicit smallness.** The register data with error `δ`, under the
smallness conditions in the form used by the steps, put `v` within `2⁶⁷ x²⁶` of a natural
multiple of `x`. -/
theorem exists_nat_abs_sub_mul_le_of_small {x v g s p δ : ℝ} {ε : ℕ → ℝ}
    {M : ℕ → ℕ → ℝ} {w ν : Cube 12 → ℝ} (hν : ν ∈ closure (finiteImageLaws (Cube 12)))
    (hx : 0 < x) (hx16 : x ≤ 1 / 16) (hδ : 0 ≤ δ)
    (hsmall₁ : 2 * 4 ^ 9 * δ ≤ x ^ 512) (hsmall₂ : 100 * δ ≤ x)
    (hsmall₃ : (4200 + combCoeffMass * 2 ^ 17) * δ ≤ (x ^ 512 / 2) ^ 100)
    (hsmall₄ : 88 * δ ≤ x ^ 27)
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2) (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hε : ∀ r ≤ 9, 0 ≤ ε r ∧ ε r ≤ 2) (h0 : ε 0 = x)
    (hsq : ∀ r < 9, |ε (r + 1) - ε r ^ 2| ≤ δ)
    (hg : |9 * g - v - 8 * x| ≤ δ) (hp : |9 * p - x| ≤ δ) (hps : |p - s * g| ≤ δ)
    (hcol : ∀ r < 5, |M (r + 1) 0 - M r 0 * s| ≤ δ)
    (hrow : ∀ r ≤ 5, ∀ j < 9, |M r (j + 1) - M r j * ε 9| ≤ δ)
    (hw : ∀ y, |720 * w y - ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * M a j| ≤ δ)
    (hsum : |∑ y, w y - 1| ≤ δ) (hwν : ∀ y, |w y - ν y| ≤ δ) :
    ∃ n : ℕ, |v - x * n| ≤ 2 ^ 67 * x ^ 26 := by
  -- exposure: `x^512 / 2 ≤ ε₉ ≤ 2 x^512`
  have hexp := abs_le.1 (abs_sub_pow_512_le hx.le (by linarith) hε h0 hsq)
  have hε9lo : x ^ 512 / 2 ≤ ε 9 := by linarith [hexp.1]
  have hε9hi : ε 9 ≤ 2 * x ^ 512 := by linarith [hexp.2, pow_pos hx 512]
  have hε9 : 0 < ε 9 := lt_of_lt_of_le (by positivity) hε9lo
  -- reciprocal
  obtain ⟨hs4, hs6⟩ := reciprocal_bounds hx hx16 (by linarith) hv0 hv2 hs0 hg hp hps
  have hinv := abs_inv_sub_div_sub_eight_le hx hs4 hs6 hg hp hps
  -- monomials and atoms
  have hmono := abs_monomial_sub_le (abs_le.mpr ⟨by linarith, hs2⟩)
    (abs_le.mpr ⟨by linarith, (hε 9 le_rfl).2⟩) hδ hcol hrow
  have htv : ∑ y, |w12 s (ε 9) y - ν y| ≤ ε 9 ^ 100 := calc
    _ ≤ 4200 * δ + combCoeffMass * (2 ^ 17 * δ) :=
      sum_abs_w12_sub_le (by linarith) hs6 hε9 hmono hw hsum hwν
    _ = (4200 + combCoeffMass * 2 ^ 17) * δ := by ring
    _ ≤ (x ^ 512 / 2) ^ 100 := hsmall₃
    _ ≤ ε 9 ^ 100 := pow_le_pow_left₀ (by positivity) hε9lo 100
  -- the integer test, and back to the register
  obtain ⟨N, hN⟩ := exists_int_abs_inv_sub_le hx hx16 hs4 hs6 hε9 hε9hi hν htv
  obtain ⟨n, hn⟩ := exists_nat_abs_div_sub_le (div_nonneg hv0 hx.le) hinv hN
  have ha : 44 * δ / x ^ 2 ≤ x ^ 25 / 2 := by
    rw [div_le_iff₀ (by positivity), show x ^ 25 / 2 * x ^ 2 = x ^ 27 / 2 by ring]
    linarith
  refine ⟨n, ?_⟩
  calc |v - x * n| = x * |v / x - n| := by
        rw [← abs_of_pos hx, ← abs_mul, abs_of_pos hx, mul_sub, mul_div_cancel₀ _ hx.ne']
    _ ≤ x * (x ^ 25 / 2 + 2 ^ 66 * x ^ 25) :=
        mul_le_mul_of_nonneg_left (hn.trans (add_le_add_left ha _)) hx.le
    _ = (1 / 2 + 2 ^ 66) * x ^ 26 := by ring
    _ ≤ 2 ^ 67 * x ^ 26 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Rounding

/-- The conclusion of the rounding lemma for the error constant `K`, the constant `C` and the
threshold `x₀`: register data within `K η` of the exact relations, with `0 < x ≤ x₀` and
`0 ≤ η ≤ x^51201`, put `v` within `C x^26` of a natural multiple of `x`. -/
def IsRoundingBound (K C x₀ : ℝ) : Prop :=
  ∀ (x v g s p η : ℝ) (ε : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (w ν : Cube 12 → ℝ),
    ν ∈ closure (finiteImageLaws (Cube 12)) →
    0 < x → x ≤ x₀ → 0 ≤ η → η ≤ x ^ 51201 →
    0 ≤ v → v ≤ 2 → 0 ≤ g → g ≤ 2 → 0 ≤ s → s ≤ 2 →
    (∀ r ≤ 9, 0 ≤ ε r ∧ ε r ≤ 2) → (∀ r ≤ 5, ∀ j ≤ 9, 0 ≤ M r j ∧ M r j ≤ 2) →
    ε 0 = x → (∀ r < 9, |ε (r + 1) - ε r ^ 2| ≤ K * η) →
    |9 * g - v - 8 * x| ≤ K * η → |9 * p - x| ≤ K * η → |p - s * g| ≤ K * η →
    (∀ r < 5, |M (r + 1) 0 - M r 0 * s| ≤ K * η) →
    (∀ r ≤ 5, ∀ j < 9, |M r (j + 1) - M r j * ε 9| ≤ K * η) →
    (∀ y, |720 * w y - ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * M a j| ≤
      K * η) →
    |∑ y, w y - 1| ≤ K * η →
    (∀ y, |w y - ν y| ≤ K * η) →
    ∃ n : ℕ, |v - x * n| ≤ C * x ^ 26

open Rounding in
/-- **Rounding of a register.** For every error constant `K` there are `C ≥ 1` and
`0 < x₀ ≤ 1/16` with `IsRoundingBound K C x₀`. -/
theorem exists_register_rounding (K : ℝ) :
    ∃ C x₀ : ℝ, 1 ≤ C ∧ 0 < x₀ ∧ x₀ ≤ 1 / 16 ∧ IsRoundingBound K C x₀ := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, (2 : ℝ) ^ 100 = P := ⟨_, rfl⟩
  have hP0 : 0 < P := hP ▸ by positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, max K 0 = K' := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := hK' ▸ le_max_right K 0
  have hcm := combCoeffMass_nonneg
  have hT : 0 ≤ P * (4200 + combCoeffMass * 2 ^ 17) * K' := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      (2 * 4 ^ 9 + 100 + 88) * K' + P * (4200 + combCoeffMass * 2 ^ 17) * K' = A :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  refine ⟨2 ^ 67, min (1 / 16) (1 / (A + 1)), by norm_num, by positivity, min_le_left _ _, ?_⟩
  intro x v g s p η ε M w ν hν hx hxx₀ hη0 hηx hv0 hv2 _ _ hs0 hs2 hε _ h0 hsq hg hp hps hcol
    hrow hw hsum hwν
  have hx16 : x ≤ 1 / 16 := hxx₀.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := by linarith
  have hAx : A * x ≤ 1 := by
    have h := hxx₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    nlinarith
  -- every smallness condition: `B K' x ≤ 1` turns `B δ` into a power of `x`
  have small : ∀ (B : ℝ) (n : ℕ), n ≤ 51200 → 0 ≤ B → B * K' ≤ A → B * (K' * η) ≤ x ^ n :=
    fun B n hn hB hBA => mul_mul_le_pow hx.le hx1 hηx hn (mul_nonneg hB hK'0)
      ((mul_le_mul_of_nonneg_right hBA hx.le).trans hAx)
  have hK : K * η ≤ K' * η := mul_le_mul_of_nonneg_right (hK' ▸ le_max_left K 0) hη0
  have hsmall₁ : 2 * 4 ^ 9 * (K' * η) ≤ x ^ 512 :=
    small _ _ (by norm_num) (by norm_num) (by linarith)
  have hsmall₂ : 100 * (K' * η) ≤ x := by
    simpa using small 100 1 (by norm_num) (by norm_num) (by linarith)
  have hsmall₃ : (4200 + combCoeffMass * 2 ^ 17) * (K' * η) ≤ (x ^ 512 / 2) ^ 100 := by
    have h := small (P * (4200 + combCoeffMass * 2 ^ 17)) 51200 le_rfl (by positivity)
      (by linarith)
    rw [div_pow, ← pow_mul, show 512 * 100 = 51200 from rfl, hP, le_div_iff₀ hP0]
    linarith
  have hsmall₄ : 88 * (K' * η) ≤ x ^ 27 := small _ _ (by norm_num) (by norm_num) (by linarith)
  exact exists_nat_abs_sub_mul_le_of_small hν hx hx16 (mul_nonneg hK'0 hη0) hsmall₁ hsmall₂ hsmall₃
    hsmall₄ hv0 hv2 hs0 hs2 hε h0 (fun r hr => (hsq r hr).trans hK) (hg.trans hK) (hp.trans hK)
    (hps.trans hK) (fun r hr => (hcol r hr).trans hK) (fun r hr j hj => (hrow r hr j hj).trans hK)
    (fun y => (hw y).trans hK) (hsum.trans hK) (fun y => (hwν y).trans hK)

end PosetLaws.Undecidability.GateMachine
