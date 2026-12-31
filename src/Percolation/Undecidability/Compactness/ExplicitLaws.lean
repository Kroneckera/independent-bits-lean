/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Explicit.Bound
public import Percolation.Tools.Analysis.LogLogTail
public import Percolation.Undecidability.Compactness.ExplicitNet

/-!
# The series of the explicit influence bound

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1, part 1.

The explicit influence bound (`Network.sum_min_mul_influence_le_explicitInfluence`) bounds the
weighted influences by `M m = explicitInfluence m / 2`. The series `∑ (M m / m) ²` converges, and
its tail beyond `2 ^ (32 B)` is at most `2250000 / ln B` for `B ≥ 3`, since
`ln ln 2 ^ (32 B) ≥ ln B`. The nets of `Percolation.Undecidability.Compactness.ExplicitNet` then
show that the closures of the law spaces are uniformly computably compact
(`lawSpacesComputablyCompact`), with no use of the power saving for influences.
-/

@[expose] public section

namespace Percolation

/-- `3 ≤ 2 ^ (32 B)` for `B ≥ 1`. -/
private theorem three_le_two_pow {B : ℕ} (hB : 1 ≤ B) : 3 ≤ 2 ^ (32 * B) :=
  (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))

/-- The series of the explicit influence bound, in the form `∑ (M m / m) ²` with
`M m = explicitInfluence m / 2`, converges. -/
theorem summable_explicitInfluence_div_two_div_sq :
    Summable fun m : ℕ => (explicitInfluence m / 2 / m) ^ 2 :=
  ((summable_sq_div_sq le_rfl explicitInfluence_nonneg fun _ hm =>
    (explicitInfluence_of_le hm.le).le).div_const 4).congr fun m => by ring

/-- The tail of the series of the explicit influence bound, in the form
`∑_{m > 2 ^ (32 B)} (M m / m) ² ≤ 2250000 / ln B` with `M m = explicitInfluence m / 2`, `B ≥ 3`. -/
theorem tsum_ite_explicitInfluence_div_two_div_sq_le {B : ℕ} (hB : 3 ≤ B) :
    ∑' m : ℕ, (if 2 ^ (32 * B) < m then (explicitInfluence m / 2 / m) ^ 2 else 0) ≤
      ((2250000 : ℕ) : ℝ) / Real.log B := by
  have hB3 : (3 : ℝ) ≤ B := Nat.ofNat_le_cast.2 hB
  have hN := three_le_two_pow (by omega : 1 ≤ B)
  have h := tsum_ite_sq_div_sq_le hN explicitInfluence_nonneg fun _ hm =>
    (explicitInfluence_of_le (hN.trans hm.le)).le
  have hlog : Real.log B ≤ Real.log (Real.log ((2 ^ (32 * B) : ℕ) : ℝ)) := by
    refine Real.log_le_log (by linarith) ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [Real.log_two_gt_d9]
  have hlog0 : 0 < Real.log B := one_pos.trans (Real.one_lt_log_of_three_le hB3)
  calc _ = 1 / 4 * ∑' m : ℕ,
        (if 2 ^ (32 * B) < m then explicitInfluence m ^ 2 / (m : ℝ) ^ 2 else 0) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m => by split_ifs <;> ring
    _ ≤ 1 / 4 * (3000 ^ 2 / Real.log B) := by
        gcongr
        exact h.trans (by gcongr)
    _ = ((2250000 : ℕ) : ℝ) / Real.log B := by
        rw [Nat.cast_ofNat]
        ring

/-- **The closures of the law spaces are uniformly computably compact.** -/
theorem lawSpacesComputablyCompact : LawSpacesComputablyCompact :=
  lawSpacesComputablyCompact_of_le_div_log
    (fun _ _ _ G _ hp x y =>
      G.sum_min_mul_influence_le_explicitInfluence hp (.inl x) (.inl y) le_rfl)
    summable_explicitInfluence_div_two_div_sq
    fun _ hB => tsum_ite_explicitInfluence_div_two_div_sq_le hB

end Percolation
