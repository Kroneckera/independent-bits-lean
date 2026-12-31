/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Soft bins on the line

Outline: GUIDE.md §6.7.

Statements in words: the clipped ramp `ramp δ c` (zero below `c`, one above `c + δ`, linear
between) is increasing, `1/δ`-Lipschitz, and `z/δ - ramp δ c z` is increasing. The soft bins
`bump w δ θ m` (a ramp up at the wall `θ + (m - 1) w` minus a ramp up at the next wall) take
values in `[0, 1]`, are `2/δ`-Lipschitz, and sum to one on `[0, 1]` when the walls cover it.
A soft bin `ψ` is a sharp bin up to its fuzziness: `ψ (1 - ψ)` is at most the fuzziness
`fuzz`, the sum of `ρ (1 - ρ)` over the ramps `ρ`, and on a grid of `N` shifts spaced by
`δ = w / N` the fuzziness sums to at most one (telescoping). Two numbers in a common bin of
width `s/3` are within `2s/3`, which prices the event "different but in one bin". The grid:
`N` shifts with spacing `w / N ∈ [τ/2, τ]`, and `⌊3/s⌋ + 2 ≤ 4/s` bins of width `s/3` cover
`[0, 1]`.
-/

@[expose] public section

namespace PosetLaws.Tools.SoftBins

open Finset

/-- The clipped ramp of width `δ` rising at `c`: `0` below `c`, `1` above `c + δ`. -/
noncomputable def ramp (δ c z : ℝ) : ℝ := max 0 (min 1 ((z - c) / δ))

/-- The `m`-th wall `θ + (m - 1) w` of the bins of width `w` with shift `θ`. -/
noncomputable def wall (w θ : ℝ) (m : ℕ) : ℝ := θ + ((m : ℝ) - 1) * w

/-- The `m`-th soft bin: the ramp at wall `m` minus the ramp at wall `m + 1`. -/
noncomputable def bump (w δ θ : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ramp δ (wall w θ m) z - ramp δ (wall w θ (m + 1)) z

/-- The fuzziness of the first `M + 1` walls: the sum of `ρ (1 - ρ)` over their ramps. -/
noncomputable def fuzz (w δ θ : ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ range (M + 1), ramp δ (wall w θ m) z * (1 - ramp δ (wall w θ m) z)

/-! ### Ramps -/

theorem ramp_nonneg (δ c z : ℝ) : 0 ≤ ramp δ c z := le_max_left _ _

theorem ramp_le_one (δ c z : ℝ) : ramp δ c z ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- A ramp increases in the variable and decreases in its starting point. -/
theorem ramp_le_ramp {δ : ℝ} (hδ : 0 < δ) {c c' z z' : ℝ} (hc : c' ≤ c) (hz : z ≤ z') :
    ramp δ c z ≤ ramp δ c' z' :=
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hδ.le))

theorem monotone_ramp {δ : ℝ} (hδ : 0 < δ) (c : ℝ) : Monotone (ramp δ c) :=
  fun _ _ h => ramp_le_ramp hδ le_rfl h

theorem abs_ramp_sub_le {δ : ℝ} (hδ : 0 < δ) (c z z' : ℝ) :
    |ramp δ c z - ramp δ c z'| ≤ |z - z'| / δ := by
  have h := (abs_max_sub_max_le_abs (min 1 ((z - c) / δ)) (min 1 ((z' - c) / δ)) 0).trans
    (abs_min_sub_min_le_max 1 ((z - c) / δ) 1 ((z' - c) / δ))
  rwa [sub_self, abs_zero, max_eq_right (abs_nonneg ((z - c) / δ - (z' - c) / δ)), ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ, max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h

/-- `z/δ - ramp δ c z` is increasing: the ramp has slope at most `1/δ`. -/
theorem monotone_inv_mul_sub_ramp {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Monotone fun z => δ⁻¹ * z - ramp δ c z := by
  intro z z' h
  have h1 := (le_abs_self _).trans (abs_ramp_sub_le hδ c z' z)
  rw [abs_of_nonneg (sub_nonneg.2 h), div_eq_inv_mul, mul_sub] at h1
  dsimp only
  linarith

theorem ramp_eq_one {δ c z : ℝ} (hδ : 0 < δ) (h : c + δ ≤ z) : ramp δ c z = 1 := by
  rw [ramp, min_eq_left ((le_div_iff₀ hδ).2 (by linarith)), max_eq_right zero_le_one]

theorem ramp_eq_zero {δ c z : ℝ} (hδ : 0 < δ) (h : z ≤ c) : ramp δ c z = 0 :=
  max_eq_left ((min_le_right _ _).trans ((div_le_iff₀ hδ).2 (by linarith)))

theorem ramp_mul_one_sub_nonneg (δ c z : ℝ) : 0 ≤ ramp δ c z * (1 - ramp δ c z) :=
  mul_nonneg (ramp_nonneg δ c z) (sub_nonneg.2 (ramp_le_one δ c z))

/-- `ρ (1 - ρ)` of a ramp is at most the ramp minus the ramp shifted by its width. -/
theorem ramp_mul_one_sub_le {δ : ℝ} (hδ : 0 < δ) (c z : ℝ) :
    ramp δ c z * (1 - ramp δ c z) ≤ ramp δ c z - ramp δ (c + δ) z := by
  rcases le_total z (c + δ) with h | h
  · rw [ramp_eq_zero hδ h]
    nlinarith [ramp_nonneg δ c z]
  · rw [ramp_eq_one hδ h]
    linarith [ramp_le_one δ (c + δ) z]

/-! ### Soft bins -/

theorem wall_succ (w θ : ℝ) (m : ℕ) : wall w θ (m + 1) = wall w θ m + w := by
  simp only [wall, Nat.cast_succ]
  ring

theorem bump_nonneg {w δ : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) (θ : ℝ) (m : ℕ) (z : ℝ) :
    0 ≤ bump w δ θ m z :=
  sub_nonneg.2 (ramp_le_ramp hδ (by rw [wall_succ]; linarith) le_rfl)

theorem bump_le_one (w δ θ : ℝ) (m : ℕ) (z : ℝ) : bump w δ θ m z ≤ 1 :=
  (sub_le_self _ (ramp_nonneg _ _ _)).trans (ramp_le_one _ _ _)

theorem abs_bump_le (w δ θ : ℝ) (m : ℕ) (z : ℝ) : |bump w δ θ m z| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (ramp_nonneg _ _ _)
    (ramp_le_one _ _ _)

/-- The soft bins sum to one on `[0, 1]` when the walls `0` and `M` lie outside. -/
theorem sum_bump {w δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 ≤ θ) (hθw : θ + δ ≤ w) {M : ℕ}
    (hM : 1 ≤ ((M : ℝ) - 1) * w) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∑ m ∈ range M, bump w δ θ m z = 1 := by
  calc ∑ m ∈ range M, bump w δ θ m z = ramp δ (wall w θ 0) z - ramp δ (wall w θ M) z :=
        sum_range_sub' (fun m => ramp δ (wall w θ m) z) M
    _ = 1 := by
        rw [ramp_eq_one hδ (by simp only [wall, Nat.cast_zero]; linarith),
          ramp_eq_zero hδ (by simp only [wall]; linarith), sub_zero]

theorem abs_bump_sub_le {δ : ℝ} (hδ : 0 < δ) (w θ : ℝ) (m : ℕ) (z z' : ℝ) :
    |bump w δ θ m z - bump w δ θ m z'| ≤ 2 * |z - z'| / δ := by
  rw [bump, bump, sub_sub_sub_comm, two_mul, add_div]
  exact (abs_sub _ _).trans (add_le_add (abs_ramp_sub_le hδ _ z z') (abs_ramp_sub_le hδ _ z z'))

theorem fuzz_nonneg (w δ θ : ℝ) (M : ℕ) (z : ℝ) : 0 ≤ fuzz w δ θ M z :=
  sum_nonneg fun _ _ => ramp_mul_one_sub_nonneg _ _ _

/-- A soft bin is sharp up to the fuzziness: `ψ (1 - ψ) ≤ fuzz`, since one of its two ramps is
`1` or `0`. -/
theorem bump_mul_one_sub_le_fuzz {w δ : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w) (θ : ℝ) {M m : ℕ}
    (hm : m < M) (z : ℝ) : bump w δ θ m z * (1 - bump w δ θ m z) ≤ fuzz w δ θ M z := by
  have hsum : ramp δ (wall w θ m) z * (1 - ramp δ (wall w θ m) z) +
      ramp δ (wall w θ (m + 1)) z * (1 - ramp δ (wall w θ (m + 1)) z) ≤ fuzz w δ θ M z :=
    add_le_sum (fun k _ => ramp_mul_one_sub_nonneg δ (wall w θ k) z)
      (mem_range.2 (by omega)) (mem_range.2 (by omega)) (by omega)
  unfold bump
  by_cases hc : wall w θ m + δ ≤ z
  · rw [ramp_eq_one hδ hc] at hsum ⊢
    linarith
  · rw [ramp_eq_zero (c := wall w θ (m + 1)) hδ (by rw [wall_succ]; linarith)] at hsum ⊢
    linarith

/-- On a grid of `N` shifts spaced by `δ = w / N`, the fuzziness sums to at most one. -/
theorem sum_fuzz_le {w δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : w = N * δ) (M : ℕ) (z : ℝ) :
    ∑ q ∈ range N, fuzz w δ (q * δ) M z ≤ 1 := by
  have htel : ∀ m : ℕ, ∑ q ∈ range N, (ramp δ (wall w (q * δ) m) z -
      ramp δ (wall w ((q + 1 : ℕ) * δ) m) z) =
        ramp δ (wall w 0 m) z - ramp δ (wall w 0 (m + 1)) z := fun m => by
    have hNm : wall w (N * δ) m = wall w 0 (m + 1) := by
      simp only [wall, ← hN]
      push_cast
      ring
    rw [sum_range_sub' (fun q : ℕ => ramp δ (wall w (q * δ) m) z), Nat.cast_zero, zero_mul, hNm]
  calc ∑ q ∈ range N, fuzz w δ (q * δ) M z
      ≤ ∑ q ∈ range N, ∑ m ∈ range (M + 1),
          (ramp δ (wall w (q * δ) m) z - ramp δ (wall w ((q + 1 : ℕ) * δ) m) z) := by
        refine sum_le_sum fun q _ => sum_le_sum fun m _ => ?_
        rw [show wall w ((q + 1 : ℕ) * δ) m = wall w (q * δ) m + δ by
          simp only [wall]; push_cast; ring]
        exact ramp_mul_one_sub_le hδ _ _
    _ = ∑ m ∈ range (M + 1), (ramp δ (wall w 0 m) z - ramp δ (wall w 0 (m + 1)) z) := by
        rw [sum_comm]
        exact sum_congr rfl fun m _ => htel m
    _ = ramp δ (wall w 0 0) z - ramp δ (wall w 0 (M + 1)) z := sum_range_sub' _ _
    _ ≤ 1 := by linarith [ramp_le_one δ (wall w 0 0) z, ramp_nonneg δ (wall w 0 (M + 1)) z]

/-- A soft bin is positive only strictly inside its support. -/
theorem bump_pos_lt {w δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (m : ℕ) (z : ℝ)
    (h : 0 < bump w δ θ m z) : wall w θ m < z ∧ z < wall w θ (m + 1) + δ := by
  unfold bump at h
  exact ⟨not_le.1 fun hc => by linarith [ramp_eq_zero hδ hc, ramp_nonneg δ (wall w θ (m + 1)) z],
    not_le.1 fun hc => by linarith [ramp_eq_one hδ hc, ramp_le_one δ (wall w θ m) z]⟩

/-- Two numbers in a common soft bin of width `s/3` are within `2s/3`: if `e ≥ 5s/6` then
`u + e - v ≥ s/6`, otherwise `(e - s)² ≥ s²/36`. -/
theorem bump_mul_bump_le {s w δ θ : ℝ} (hs : 0 < s) (hw : 3 * w = s) (hδ : 0 < δ)
    (hδw : δ ≤ w) (m : ℕ) (u v e : ℝ) :
    bump w δ θ m u * bump w δ θ m v ≤ 36 * (e - s) ^ 2 / s ^ 2 + 6 / s * max 0 (u + e - v) := by
  have hw0 : 0 ≤ w := hδ.le.trans hδw
  have hu0 := bump_nonneg hδ hw0 θ m u
  have hv0 := bump_nonneg hδ hw0 θ m v
  have h1 := (mul_le_of_le_one_left hv0 (bump_le_one w δ θ m u)).trans (bump_le_one w δ θ m v)
  have hA : 0 ≤ 36 * (e - s) ^ 2 / s ^ 2 := by positivity
  have hB : 0 ≤ 6 / s * max 0 (u + e - v) := by positivity
  rcases hu0.eq_or_lt with h | hu
  · rw [← h, zero_mul]
    positivity
  rcases hv0.eq_or_lt with h | hv
  · rw [← h, mul_zero]
    positivity
  by_cases he : e < 5 * s / 6
  · have : 1 ≤ 36 * (e - s) ^ 2 / s ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ s / 6)
        (by linarith : s / 6 < s - e)]
    linarith
  · have hu' := (bump_pos_lt hδ θ m u hu).1
    have hv' := (bump_pos_lt hδ θ m v hv).2
    rw [wall_succ] at hv'
    have : 1 ≤ 6 / s * max 0 (u + e - v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      linarith [le_max_right 0 (u + e - v)]
    linarith

/-- A soft bin at `v` against the complement at `u`: the Lipschitz distance plus the fuzziness. -/
theorem bump_mul_one_sub_bump_le {w δ : ℝ} (hδ : 0 < δ) (hδw : δ ≤ w) (θ : ℝ) {M m : ℕ}
    (hm : m < M) (u v : ℝ) :
    bump w δ θ m v * (1 - bump w δ θ m u) ≤ 2 * |u - v| / δ + fuzz w δ θ M v := by
  have h0 := bump_nonneg hδ (hδ.le.trans hδw) θ m v
  have hl := (le_abs_self _).trans (abs_bump_sub_le hδ w θ m v u)
  rw [abs_sub_comm v u] at hl
  have hL : 0 ≤ 2 * |u - v| / δ := by positivity
  linarith [bump_mul_one_sub_le_fuzz hδ hδw θ hm v, mul_le_mul_of_nonneg_left hl h0,
    mul_le_of_le_one_left hL (bump_le_one w δ θ m v)]

/-! ### The grid -/

/-- `N` shifts with spacing `w / N ∈ [τ/2, τ]`, for `0 < τ ≤ w`. -/
theorem exists_grid {w τ : ℝ} (hτ : 0 < τ) (hw : τ ≤ w) :
    ∃ N : ℕ, 1 ≤ N ∧ τ / 2 ≤ w / N ∧ w / N ≤ τ := by
  have h1 : 1 ≤ w / τ := (one_le_div hτ).2 hw
  have hw' : w = τ * (w / τ) := by field_simp
  have hup : w / τ ≤ ⌈w / τ⌉₊ := Nat.le_ceil _
  have hlo : (⌈w / τ⌉₊ : ℝ) < w / τ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN : (0 : ℝ) < ⌈w / τ⌉₊ := by linarith
  refine ⟨⌈w / τ⌉₊, by exact_mod_cast hN, (le_div_iff₀ hN).2 ?_, (div_le_iff₀ hN).2 ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hlo.le hτ.le, mul_le_mul_of_nonneg_left h1 hτ.le]
  · nlinarith [mul_le_mul_of_nonneg_left hup hτ.le]

/-- The `⌊3/s⌋ + 2` bins of width `s/3` cover `[0, 1]` from the wall `-s/3` on, and there are at
most `4/s` of them (for `s ≤ 1/2`). -/
theorem bins_count {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    (((⌊3 / s⌋₊ + 2 : ℕ) : ℝ)) ≤ 4 / s ∧ 1 ≤ ((((⌊3 / s⌋₊ + 2 : ℕ) : ℝ)) - 1) * (s / 3) := by
  have hf1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 / s)
  have hf2 := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (3 / s))
  have h2s : 2 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
  push_cast
  constructor
  · rw [show (4 : ℝ) / s = 3 / s + 1 / s by ring]
    linarith
  · linarith

end PosetLaws.Tools.SoftBins
