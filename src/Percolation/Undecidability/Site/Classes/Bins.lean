/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.UnitInterval
public import PosetLaws.Tools.Algebra.ProductEstimates
public import PosetLaws.Tools.Analysis.SoftBins

/-!
# Soft bins for the rank of a group against one port

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

A group is labelled by two numbers `u₀`, `u₁` in `[0, 1]`: the chances that a fixed port reports `<`
and `=` against it. For uniform names among `1 / s` names `u₁ = s`, and the rank `2 u₀ + u₁` takes
values with gaps `2 s`. The soft bin `softBin s δ θ k u₀ u₁` is the soft bin `k` of width `s / 24`
and shift `θ` in the variable `(2 u₀ + u₁) / 3`, times a ramp in `u₁` that vanishes for `u₁ ≤ s / 2`
and is one for `u₁ ≥ 3 s / 4`.

The count of the classes uses five properties: two groups in one bin are not ordered
(`IsGrid.softBin_mul_softBin_le`), a group in a bin has a chance of a tie
(`IsGrid.softBin_le_mul`), a bin is sharp up to the fuzziness of the walls
(`IsGrid.softBin_mul_one_sub_le`), the bins add up to a ramp in `u₁` (`IsGrid.sum_softBin`), and
they are Lipschitz (`IsGrid.abs_softBin_sub_le`). `exists_isGrid` chooses the shifts.
-/

@[expose] public section

open Finset PosetLaws.Tools PosetLaws.Tools.SoftBins

namespace Percolation.SiteRegister

/-- The soft bin `k` for a group with the chances `u₀` and `u₁` of the reports `<` and `=`. -/
noncomputable def softBin (s δ θ : ℝ) (k : ℕ) (u₀ u₁ : ℝ) : ℝ :=
  bump (s / 24) δ θ k ((2 * u₀ + u₁) / 3) * ramp (s / 4) (s / 2) u₁

/-- The fuzziness of the walls at the rank of a group. -/
noncomputable def rankFuzz (s δ θ : ℝ) (M : ℕ) (u₀ u₁ : ℝ) : ℝ :=
  fuzz (s / 24) δ θ M ((2 * u₀ + u₁) / 3)

/-- The conditions on a grid of `M` bins of width `s / 24` with the shift `θ` and ramps of the width
`δ`: the bins cover `[0, 1]`. -/
structure IsGrid (s δ θ : ℝ) (M : ℕ) : Prop where
  s_pos : 0 < s
  s_le : s ≤ 1
  δ_pos : 0 < δ
  θ_nonneg : 0 ≤ θ
  add_le : θ + δ ≤ s / 24
  one_le : 1 ≤ ((M : ℝ) - 1) * (s / 24)

/-- The ramp in `u₁` misses `1` by at most `4 / s * |u₁ - s|`. -/
theorem one_sub_ramp_le {s : ℝ} (hs : 0 < s) (u₁ : ℝ) :
    1 - ramp (s / 4) (s / 2) u₁ ≤ 4 / s * |u₁ - s| := by
  have h := (le_abs_self _).trans (abs_ramp_sub_le (δ := s / 4) (by positivity) (s / 2) s u₁)
  rw [ramp_eq_one (by positivity) (by linarith), abs_sub_comm] at h
  exact h.trans_eq (by field_simp)

namespace IsGrid

variable {s δ θ : ℝ} {M : ℕ} (h : IsGrid s δ θ M)
include h

/-- The ramps are not wider than the bins. -/
theorem δ_le : δ ≤ s / 24 := by linarith [h.θ_nonneg, h.add_le]

/-- There is at least one bin. -/
theorem pos : 0 < M := by
  refine Nat.pos_of_ne_zero fun hM => ?_
  have h₁ := h.one_le
  rw [hM, Nat.cast_zero] at h₁
  linarith [h.s_pos]

theorem bump_nonneg (k : ℕ) (z : ℝ) : 0 ≤ bump (s / 24) δ θ k z :=
  SoftBins.bump_nonneg h.δ_pos (h.δ_pos.le.trans h.δ_le) θ k z

/-- A soft bin has values in `[0, 1]`. -/
theorem softBin_mem_Icc (k : ℕ) (u₀ u₁ : ℝ) : softBin s δ θ k u₀ u₁ ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem ⟨h.bump_nonneg k _, bump_le_one _ _ _ _ _⟩
    ⟨ramp_nonneg _ _ _, ramp_le_one _ _ _⟩

/-- Soft bins are Lipschitz in the two chances. -/
theorem abs_softBin_sub_le (k : ℕ) (u₀ u₁ v₀ v₁ : ℝ) :
    |softBin s δ θ k u₀ u₁ - softBin s δ θ k v₀ v₁| ≤ 2 / δ * (|u₀ - v₀| + |u₁ - v₁|) := by
  have hδ := h.δ_pos
  have hs := h.s_pos
  have h₁ := abs_bump_sub_le hδ (s / 24) θ k ((2 * u₀ + u₁) / 3) ((2 * v₀ + v₁) / 3)
  have h₂ := abs_ramp_sub_le (δ := s / 4) (by positivity) (s / 2) u₁ v₁
  have h₃ : |(2 * u₀ + u₁) / 3 - (2 * v₀ + v₁) / 3| ≤ 2 / 3 * |u₀ - v₀| + 1 / 3 * |u₁ - v₁| := by
    rw [show (2 * u₀ + u₁) / 3 - (2 * v₀ + v₁) / 3 = 2 / 3 * (u₀ - v₀) + 1 / 3 * (u₁ - v₁) by ring]
    exact (abs_add_le _ _).trans_eq (by simp only [abs_mul]; norm_num)
  have h₄ : |u₁ - v₁| / (s / 4) ≤ 1 / δ * |u₁ - v₁| := by
    rw [div_eq_inv_mul, one_div]
    have := h.δ_le
    gcongr
    linarith
  refine (abs_mul_sub_mul_le_of_abs_le_one (abs_le.2 ⟨by linarith [ramp_nonneg (s / 4) (s / 2) u₁],
    ramp_le_one _ _ _⟩) (abs_bump_le _ _ _ _ _)).trans ((add_le_add h₁ (h₂.trans h₄)).trans ?_)
  calc _ = 2 / δ * (|(2 * u₀ + u₁) / 3 - (2 * v₀ + v₁) / 3| + 1 / 2 * |u₁ - v₁|) := by ring
    _ ≤ 2 / δ * (|u₀ - v₀| + |u₁ - v₁|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u₀ - v₀), abs_nonneg (u₁ - v₁)])
        (by positivity)

/-- The rank and the chance of a tie of a group in the bin `k`. -/
theorem of_softBin_pos {k : ℕ} {u₀ u₁ : ℝ} (hp : 0 < softBin s δ θ k u₀ u₁) :
    wall (s / 24) θ k < (2 * u₀ + u₁) / 3 ∧ (2 * u₀ + u₁) / 3 < wall (s / 24) θ (k + 1) + δ ∧
      s / 2 < u₁ := by
  have hr := pos_of_mul_pos_right hp (h.bump_nonneg k _)
  obtain ⟨h₁, h₂⟩ := bump_pos_lt h.δ_pos θ k _ (pos_of_mul_pos_left hp (ramp_nonneg _ _ _))
  exact ⟨h₁, h₂, not_le.1 fun hc => hr.ne' (ramp_eq_zero (by linarith [h.s_pos]) hc)⟩

/-- **Two groups in one bin are not ordered**: at ordered groups `u₀ + u₁ ≤ v₀`. -/
theorem softBin_mul_softBin_le (k : ℕ) (u₀ u₁ v₀ v₁ : ℝ) :
    softBin s δ θ k u₀ u₁ * softBin s δ θ k v₀ v₁ ≤ 3 / s * max (u₀ + u₁ - v₀) 0 := by
  have hs := h.s_pos
  have hu := h.softBin_mem_Icc k u₀ u₁
  have hv := h.softBin_mem_Icc k v₀ v₁
  have hR : 0 ≤ 3 / s * max (u₀ + u₁ - v₀) 0 := by positivity
  rcases hu.1.eq_or_lt with h0 | hu0
  · rwa [← h0, zero_mul]
  rcases hv.1.eq_or_lt with h0 | hv0
  · rwa [← h0, mul_zero]
  obtain ⟨h₁, -, h₂⟩ := h.of_softBin_pos hu0
  obtain ⟨-, h₃, h₄⟩ := h.of_softBin_pos hv0
  rw [wall_succ] at h₃
  refine (unitInterval.mul_mem hu hv).2.trans ?_
  rw [div_mul_eq_mul_div, one_le_div hs]
  linarith [h.δ_le, le_max_left (u₀ + u₁ - v₀) 0]

/-- A group in a bin has a chance of a tie. -/
theorem softBin_le_mul (k : ℕ) (u₀ : ℝ) {u₁ : ℝ} (hu : 0 ≤ u₁) :
    softBin s δ θ k u₀ u₁ ≤ 2 / s * u₁ := by
  have hs := h.s_pos
  rcases (h.softBin_mem_Icc k u₀ u₁).1.eq_or_lt with h0 | hu0
  · rw [← h0]
    positivity
  · refine (h.softBin_mem_Icc k u₀ u₁).2.trans ?_
    rw [div_mul_eq_mul_div, one_le_div hs]
    linarith [(h.of_softBin_pos hu0).2.2]

/-- A soft bin is sharp up to the fuzziness of the walls, for a chance of a tie close to `s`. -/
theorem softBin_mul_one_sub_le {k : ℕ} (hk : k < M) (u₀ u₁ : ℝ) :
    softBin s δ θ k u₀ u₁ * (1 - softBin s δ θ k u₀ u₁) ≤
      rankFuzz s δ θ M u₀ u₁ + 4 / s * |u₁ - s| := by
  have h₁ := bump_mul_one_sub_le_fuzz h.δ_pos h.δ_le θ hk ((2 * u₀ + u₁) / 3)
  have h₂ := one_sub_ramp_le h.s_pos u₁
  have hb0 := h.bump_nonneg k ((2 * u₀ + u₁) / 3)
  have hb1 := bump_le_one (s / 24) δ θ k ((2 * u₀ + u₁) / 3)
  have hr0 := ramp_nonneg (s / 4) (s / 2) u₁
  have hr1 := ramp_le_one (s / 4) (s / 2) u₁
  unfold softBin rankFuzz
  generalize bump (s / 24) δ θ k ((2 * u₀ + u₁) / 3) = b at *
  generalize ramp (s / 4) (s / 2) u₁ = r at *
  have k₁ : b * r * (1 - b * r) ≤ b * (1 - b * r) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb0 hr1)
      (sub_nonneg.2 (unitInterval.mul_mem ⟨hb0, hb1⟩ ⟨hr0, hr1⟩).2)
  have k₂ : b * b * (1 - r) ≤ 1 - r :=
    mul_le_of_le_one_left (sub_nonneg.2 hr1) (unitInterval.mul_mem ⟨hb0, hb1⟩ ⟨hb0, hb1⟩).2
  linarith

/-- **The bins add up** to the ramp in the chance of a tie. -/
theorem sum_softBin {u₀ u₁ : ℝ} (h₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ range M, softBin s δ θ k u₀ u₁ = ramp (s / 4) (s / 2) u₁ := by
  simp only [softBin, ← sum_mul]
  rw [sum_bump h.δ_pos h.θ_nonneg h.add_le h.one_le (by linarith [h₀.1, h₁.1])
    (by linarith [h₀.2, h₁.2]), one_mul]

end IsGrid

/-- **The grid.** For `0 < q ≤ s / 24` there are ramps of a width `δ ∈ [q / 2, q]`, a number `N` of
shifts `j δ`, `j < N`, with `1 / N ≤ 24 q / s`, and at most `32 / s` bins, such that every shift is
a grid and the fuzziness of the walls sums to at most one over the shifts. -/
theorem exists_isGrid {s q : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hq : 0 < q) (hqs : q ≤ s / 24) :
    ∃ (δ : ℝ) (N M : ℕ), q / 2 ≤ δ ∧ 0 < N ∧ (N : ℝ)⁻¹ ≤ 24 * (q / s) ∧ (M : ℝ) ≤ 32 / s ∧
      (∀ j < N, IsGrid s δ (j * δ) M) ∧
      ∀ u₀ u₁, ∑ j ∈ range N, rankFuzz s δ (j * δ) M u₀ u₁ ≤ 1 := by
  obtain ⟨N, hN, hlo, hhi⟩ := exists_grid hq hqs
  obtain ⟨hM, hM1⟩ := bins_count (s := s / 8) (by positivity) (by linarith)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNδ : s / 24 = N * (s / 24 / N) := (mul_div_cancel₀ _ hN0.ne').symm
  have hδ : 0 < s / 24 / N := by positivity
  refine ⟨s / 24 / N, N, _, hlo, hN, ?_, hM.trans_eq (by field_simp; norm_num), fun j hj => ?_,
    fun u₀ u₁ => sum_fuzz_le hδ hNδ _ _⟩
  · rw [inv_le_iff_one_le_mul₀ hN0]
    calc (1 : ℝ) = 24 / s * (N * (s / 24 / N)) := by field_simp
      _ ≤ 24 / s * (N * q) := by gcongr
      _ = _ := by ring
  · have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hj
    refine ⟨hs, hs1, hδ, by positivity, ?_, hM1.trans_eq (by ring)⟩
    linarith [mul_le_mul_of_nonneg_right hj' hδ.le]

end Percolation.SiteRegister
