/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Analysis.NearInteger
public import PosetLaws.Undecidability.IntegerTest.Rounding

/-!
# The robust integer test on twelve bits

Outline: GUIDE.md §6.7.

Statement in words (`integer_test_explicit`): for every `0 < s < 1/6` and `0 < t ≤ 1/1000`, if the
comparison law `w₁₂(s, t)` is within `t¹⁰⁰` (sum of absolute differences of the masses) of a law in
the closure of the finite image laws of `B 12`, then `1/s` is within `2⁵¹ t^(1/16) s⁻⁷` of an
integer. `integer_test` is the same statement with constants that are only said to exist.

Route: take a full-support finite reading within `2 t¹⁰⁰`. With the guards `Gᵢ` (presence bits)
and a large penalty `L = t⁻³⁰`, the isotonic projections `p⁻¹ P_K(B - L(Gᵢ - pᵢ))` of the sign
bits average one type out while keeping their tests (covariance contraction). On the event that
all three types are present they behave like conditional expectations: test estimates (8),
conditional factorization (9), the redraw prices, and the variance bound (10) for the projected
tie chance at a tied opponent pair. A rounding of the projected ranks into at most `4/s` bins of
width `s/3` (`exists_bins`, restated without setups as `integer_test_bins`: numbers
`aₖ, bₖ ∈ [0, 1]` with `∑ aₖ = 1` and `aₖ |bₖ - s| + bₖ |aₖ - s| ≤ 2⁴⁸ t^(1/16) / s³`) then
forces every bin mass `aₖ` to be near `0` or `s`, hence `1/s` near an integer.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws.Tools PosetLaws.Laws

namespace PosetLaws.Undecidability

/-- **The bin masses** of the robust integer test: for `t ≤ 1/1000` and every monotone reading of a
full-support product within `2 t¹⁰⁰` of `w₁₂(s, t)`, at most `4/s` bins and numbers
`aₖ, bₖ ∈ [0, 1]` with `∑ aₖ = 1` and `aₖ |bₖ - s| + bₖ |aₖ - s| ≤ 2⁴⁸ t^(1/16) / s³`. -/
theorem integer_test_bins {s t : ℝ} (hs : 0 < s) (hs' : s < 1 / 6) (ht : 0 < t)
    (ht' : t ≤ 1 / 1000) {n : ℕ} {p : Fin n → ℝ} {f : (Fin n → Bool) → Cube 12}
    (hp : FullSupport p) (hf : Monotone f)
    (hnear : ∑ y, |w12 s t y - readingLaw p f y| ≤ 2 * t ^ 100) :
    ∃ (M : ℕ) (a b : Fin M → ℝ), (M : ℝ) ≤ 4 / s ∧ ∑ k, a k = 1 ∧
      ∀ k, 0 ≤ a k ∧ a k ≤ 1 ∧ 0 ≤ b k ∧ b k ≤ 1 ∧
        a k * |b k - s| + b k * |a k - s| ≤ 2 ^ 48 * t ^ ((1 : ℝ) / 16) / s ^ 3 :=
  IntegerTest.eventually_smallT_iff.mp IntegerTest.exists_bins
    ⟨s, t, n, p, f, hs, hs', ht, hp, hf, hnear⟩ ht'

/-- **The robust integer test** with explicit constants: if `t ≤ 1/1000` and a law in the closure
of the finite image laws of `B 12` is within `t¹⁰⁰` of the comparison law `w₁₂(s, t)`, then `1/s`
is within `2⁵¹ t^(1/16) / s⁷` of an integer. -/
theorem integer_test_explicit {s t : ℝ} (hs : 0 < s) (hs6 : s < 1 / 6) (ht : 0 < t)
    (ht' : t ≤ 1 / 1000) {ν : Cube 12 → ℝ} (hν : ν ∈ closure (finiteImageLaws (Cube 12)))
    (hdist : ∑ y, |w12 s t y - ν y| ≤ t ^ 100) :
    ∃ N : ℤ, |1 / s - N| ≤ 2 ^ 51 * t ^ ((1 : ℝ) / 16) / s ^ 7 := by
  have hs1 : s ≤ 1 := by linarith
  -- a full-support finite reading within `2 t¹⁰⁰` of `w₁₂(s, t)`
  obtain ⟨n, p, f, hp, hf, hnear⟩ :=
    exists_reading_near hν (η := t ^ 100 / 4096) (by positivity)
  have hsum : ∑ y, |w12 s t y - readingLaw p f y| ≤ 2 * t ^ 100 := by
    have h₁ : ∑ y : Cube 12, |ν y - readingLaw p f y| ≤ t ^ 100 := by
      calc ∑ y : Cube 12, |ν y - readingLaw p f y| ≤ ∑ _y : Cube 12, t ^ 100 / 4096 :=
            sum_le_sum fun y _ => (hnear y).le
        _ = t ^ 100 := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num
          ring
    calc ∑ y, |w12 s t y - readingLaw p f y|
        ≤ ∑ y, (|w12 s t y - ν y| + |ν y - readingLaw p f y|) :=
          sum_le_sum fun y _ => abs_sub_le _ _ _
      _ ≤ 2 * t ^ 100 := by rw [sum_add_distrib]; linarith
  -- the bins: every mass is near `0` or `s`
  obtain ⟨M, a, b, hM, ha, hab⟩ := integer_test_bins hs hs6 ht ht' hp hf hsum
  have hη : ∀ k, |a k| ≤ 2 * (2 ^ 48 * t ^ ((1 : ℝ) / 16) / s ^ 3 / s) / s ∨
      |a k - s| ≤ 2 * (2 ^ 48 * t ^ ((1 : ℝ) / 16) / s ^ 3 / s) / s := by
    intro k
    obtain ⟨ha0, ha1, hb0, -, hk⟩ := hab k
    have h₃ : a k * |a k - s| ≤ 2 ^ 48 * t ^ ((1 : ℝ) / 16) / s ^ 3 / s := by
      rw [le_div_iff₀ hs]
      linarith [mul_mul_abs_sub_le hs.le hs1 ha0 ha1 hb0]
    rcases le_or_abs_sub_le_of_mul_abs_sub_le hs ha0 h₃ with h | h
    · exact Or.inl (by rwa [abs_of_nonneg ha0])
    · exact Or.inr h
  obtain ⟨N, hN⟩ := exists_int_abs_inv_sub_le hs a ha hη
  refine ⟨N, hN.trans ?_⟩
  calc (M : ℝ) * (2 * (2 ^ 48 * t ^ ((1 : ℝ) / 16) / s ^ 3 / s) / s) / s
      ≤ 4 / s * (2 * (2 ^ 48 * t ^ ((1 : ℝ) / 16) / s ^ 3 / s) / s) / s := by
        gcongr
    _ = 2 ^ 51 * t ^ ((1 : ℝ) / 16) / s ^ 7 := by
        field_simp
        norm_num

/-- **The robust integer test** (2), with constants that are only said to exist. -/
theorem integer_test :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ s t : ℝ, 0 < s → s < 1 / 6 → 0 < t → t ≤ t₀ →
      ∀ ν ∈ closure (finiteImageLaws (Cube 12)), ∑ y, |w12 s t y - ν y| ≤ t ^ 100 →
        ∃ N : ℤ, |1 / s - N| ≤ C * t ^ ((1 : ℝ) / 16) / s ^ 7 :=
  ⟨1 / 1000, by norm_num, 2 ^ 51, fun _ _ hs hs6 ht ht' _ hν hdist =>
    integer_test_explicit hs hs6 ht ht' hν hdist⟩

end PosetLaws.Undecidability
