/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.StepProfile.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Midpoint target moments and quantization energy

The energy is a polynomial in four raw moments and two ordered increments. The target
polynomials use a common even-power expansion.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- Coefficients of the midpoint moment polynomial through order four in the mesh. -/
noncomputable def midpointCoeff (d i : ℕ) : ℝ :=
  if i = 0 then 1 / ((d : ℝ) + 1) else if i = 1 then -(d : ℝ) / 24
  else if i = 2 then 7 * d * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 5760 else 0

/-- Target midpoint moment of degree `d`, for `d ≤ 5`, with mesh parameter `s`. -/
noncomputable def midpointMoment (d : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ range (d / 2 + 1), midpointCoeff d i * s ^ (2 * i)

/-- Explicit midpoint moment of degree `0`. -/
@[simp] theorem midpointMoment_zero (s : ℝ) :
    midpointMoment 0 s = 1 := by
  norm_num [midpointMoment, midpointCoeff, Finset.sum_range_succ]

/-- Explicit midpoint moment of degree `1`. -/
@[simp] theorem midpointMoment_one (s : ℝ) :
    midpointMoment 1 s = 1 / 2 := by
  norm_num [midpointMoment, midpointCoeff, Finset.sum_range_succ]

/-- Explicit midpoint moment of degree `2`. -/
@[simp] theorem midpointMoment_two (s : ℝ) :
    midpointMoment 2 s = 1 / 3 - s ^ 2 / 12 := by
  norm_num [midpointMoment, midpointCoeff, Finset.sum_range_succ]
  ring

/-- Explicit midpoint moment of degree `3`. -/
@[simp] theorem midpointMoment_three (s : ℝ) :
    midpointMoment 3 s = 1 / 4 - s ^ 2 / 8 := by
  norm_num [midpointMoment, midpointCoeff, Finset.sum_range_succ]
  ring

/-- Explicit midpoint moment of degree `4`. -/
@[simp] theorem midpointMoment_four (s : ℝ) :
    midpointMoment 4 s = 1 / 5 - s ^ 2 / 6 + 7 * s ^ 4 / 240 := by
  norm_num [midpointMoment, midpointCoeff, Finset.sum_range_succ]
  ring

/-- Explicit midpoint moment of degree `5`. -/
@[simp] theorem midpointMoment_five (s : ℝ) :
    midpointMoment 5 s = 1 / 6 - 5 * s ^ 2 / 24 + 7 * s ^ 4 / 96 := by
  norm_num [midpointMoment, midpointCoeff, Finset.sum_range_succ]
  ring

/-- Target ordered increments `D_1, D_3` of the uniform midpoint law with parameter `s`. -/
noncomputable def targetD : ℕ → ℝ → ℝ
  | 1, s => (1 - s ^ 2) / 6
  | 3, s => (3 - 5 * s ^ 2 + 2 * s ^ 4) / 60
  | _, _ => 0

/-- Centered CDF residual `v(t) = F(t) - t`. -/
def energyV (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t - t

/-- Primitive `u(t) = (s / 2)² / 6 + ∫₀ᵗ (F(y) - y) dy`. -/
noncomputable def energyU (F : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (s / 2) ^ 2 / 6 + ∫ y in (0 : ℝ)..t, energyV F y

/-- The 1D midpoint energy `E_*(F, s) = ∫₀¹ (u² - (2 h² / 15) v² + h⁴ / 45) dt` with `h = s / 2`. -/
noncomputable def midpointEnergy (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  let h := s / 2
  ∫ t in (0 : ℝ)..1, (energyU F s t ^ 2 - 2 * h ^ 2 / 15 * energyV F t ^ 2 + h ^ 4 / 45)

/-- Four raw moments in increasing degree, and the first and third ordered increments. -/
structure MomentData where
  /-- The entry at `i` is the moment of degree `i + 1`. -/
  m : Fin 4 → ℝ
  /-- First ordered increment. -/
  d₁ : ℝ
  /-- Third ordered increment. -/
  d₃ : ℝ

/-- The six target statistics at mesh size `s`. -/
noncomputable def MomentData.target (s : ℝ) : MomentData :=
  ⟨![midpointMoment 1 s, midpointMoment 2 s, midpointMoment 3 s, midpointMoment 4 s],
    targetD 1 s, targetD 3 s⟩

/-- The moment expression for the midpoint energy. -/
noncomputable def energyOfMoments (s : ℝ) (M : MomentData) : ℝ :=
  let h := s / 2
  let b := h ^ 2 / 6
  let r₁ := 1 - M.m 0
  let r₂ := 1 - 2 * M.m 0 + M.m 1
  let r₃ := 1 - 3 * M.m 0 + 3 * M.m 1 - M.m 2
  b ^ 2 + b * (r₂ - 1 / 3) + r₁ * r₂ / 2 - r₃ / 6 + M.m 0 / 3 - M.m 3 / 12 - 1 / 5 +
    M.d₃ / 6 - 2 * h ^ 2 / 15 * (1 / 3 - M.m 0 + M.m 1 - M.d₁) + h ^ 4 / 45

/-- The target statistics have zero energy for every value of the mesh parameter. -/
theorem energyOfMoments_target (s : ℝ) : energyOfMoments s (.target s) = 0 := by
  simp [energyOfMoments, MomentData.target, targetD]
  ring

/-- A discrete CDF with nonnegative weights is monotone. -/
theorem discreteCDF_monotone_of_nonneg (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) : Monotone (discreteCDF S w) := by
  intro x y hxy
  unfold discreteCDF
  refine Finset.sum_le_sum fun a ha => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hxy) h2
  · exact hw a ha
  · exact le_rfl

/-- A discrete CDF with nonnegative weights is nonnegative. -/
theorem discreteCDF_nonneg_of_nonneg (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a)
    (t : ℝ) : 0 ≤ discreteCDF S w t := by
  unfold discreteCDF
  refine Finset.sum_nonneg fun a ha => ?_
  split_ifs
  · exact hw a ha
  · exact le_rfl

/-- A discrete CDF of a probability weight is at most one. -/
theorem discreteCDF_le_one_of_sum (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a)
    (hsum : ∑ a ∈ S, w a = 1) (t : ℝ) : discreteCDF S w t ≤ 1 := by
  rw [← hsum]
  unfold discreteCDF
  refine Finset.sum_le_sum fun a ha => ?_
  split_ifs
  · exact le_rfl
  · exact hw a ha


/-- Reindexing of a sum over the midpoint grid `{(i + 1 / 2) / k | i < k}` by `range k`. -/
theorem midGrid_sum_image {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ) :
    ∑ a ∈ (range k).image (fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ)), f a =
      ∑ i ∈ range k, f (((i : ℝ) + 1 / 2) / (k : ℝ)) := by
  rw [Finset.sum_image]
  intro i _ j _ hij
  have hkR : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  have h1 : (i : ℝ) + 1 / 2 = (j : ℝ) + 1 / 2 := (div_left_inj₀ hkR).1 hij
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- Double sums over the midpoint grid, reindexed by `range k`. -/
theorem midGrid_sum_pair_image {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ → ℝ) :
    ∑ a ∈ (range k).image (fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ)),
        ∑ b ∈ (range k).image (fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ)), f a b =
      ∑ i ∈ range k, ∑ j ∈ range k,
        f (((i : ℝ) + 1 / 2) / (k : ℝ)) (((j : ℝ) + 1 / 2) / (k : ℝ)) := by
  rw [midGrid_sum_image hk]
  exact Finset.sum_congr rfl fun i _ => midGrid_sum_image hk _

/-- First power sum of shifted indices. -/
theorem midGrid_sum_pow_one (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1 / 2) = (k : ℝ) ^ 2 / 2 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Second power sum of shifted indices. -/
theorem midGrid_sum_pow_two (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1 / 2) ^ 2 = (k : ℝ) ^ 3 / 3 - (k : ℝ) / 12 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Third power sum of shifted indices. -/
theorem midGrid_sum_pow_three (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1 / 2) ^ 3 = (k : ℝ) ^ 4 / 4 - (k : ℝ) ^ 2 / 8 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Fourth power sum of shifted indices. -/
theorem midGrid_sum_pow_four (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1 / 2) ^ 4 =
      (k : ℝ) ^ 5 / 5 - (k : ℝ) ^ 3 / 6 + 7 * (k : ℝ) / 240 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Pull the common scale out of a midpoint moment. -/
theorem midGrid_sum_mul_pow (k p : ℕ) (c : ℝ) :
    ∑ i ∈ range k, c * (((i : ℝ) + 1 / 2) / (k : ℝ)) ^ p =
      c / (k : ℝ) ^ p * ∑ i ∈ range k, ((i : ℝ) + 1 / 2) ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  ring

/-- Absolute difference of two midpoints. -/
theorem midGrid_abs_sub {k : ℕ} (hk : 0 < k) (i j : ℕ) :
    |((i : ℝ) + 1 / 2) / (k : ℝ) - ((j : ℝ) + 1 / 2) / (k : ℝ)| =
      |(i : ℝ) - j| / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [← sub_div, abs_div, abs_of_pos hkR]
  congr 2
  ring

/-- Rescale pair differences to integer indices. -/
theorem midGrid_sum_pair_abs {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range k,
        (1 / (k : ℝ)) * (1 / (k : ℝ)) *
          |((i : ℝ) + 1 / 2) / (k : ℝ) - ((j : ℝ) + 1 / 2) / (k : ℝ)| ^ q =
      (1 / (k : ℝ)) * (1 / (k : ℝ)) / (k : ℝ) ^ q *
        ∑ i ∈ range k, ∑ j ∈ range k, |(i : ℝ) - j| ^ q := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [midGrid_abs_sub hk, div_pow]
  ring

/-- Sum of the first positive integers. -/
theorem midGrid_sum_range_add_one (k : ℕ) :
    ∑ m ∈ range k, ((m : ℝ) + 1) = (k : ℝ) * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sum of cubes of the first positive integers. -/
theorem midGrid_sum_range_add_one_cube (k : ℕ) :
    ∑ m ∈ range k, ((m : ℝ) + 1) ^ 3 = ((k : ℝ) * (k + 1) / 2) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Reflection: `∑_{i < k} (k - i) ^ q = ∑_{m < k} (m + 1) ^ q`. -/
theorem midGrid_sum_range_sub_pow (k q : ℕ) :
    ∑ i ∈ range k, ((k : ℝ) - i) ^ q = ∑ m ∈ range k, ((m : ℝ) + 1) ^ q := by
  rw [← Finset.sum_range_reflect (fun m : ℕ => ((m : ℝ) + 1) ^ q) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k := Finset.mem_range.1 hi
  have h1 : k - 1 - i + 1 = k - i := by omega
  have h2 : ((k - 1 - i : ℕ) : ℝ) + 1 = ((k - i : ℕ) : ℝ) := by exact_mod_cast h1
  change ((k : ℝ) - i) ^ q = (((k - 1 - i : ℕ) : ℝ) + 1) ^ q
  rw [h2, Nat.cast_sub hi'.le]

/-- Sum of distances from the last index. -/
theorem midGrid_sum_range_sub_tri (k : ℕ) :
    ∑ i ∈ range k, ((k : ℝ) - i) = (k : ℝ) * (k + 1) / 2 := by
  have h := midGrid_sum_range_sub_pow k 1
  simp only [pow_one] at h
  rw [h, midGrid_sum_range_add_one]

/-- Recursion of the double sum `∑_{i, j < k} |i - j| ^ q`. -/
theorem midGrid_sum_pair_abs_succ (q k : ℕ) (hq : q ≠ 0) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), |(i : ℝ) - j| ^ q =
      ∑ i ∈ range k, ∑ j ∈ range k, |(i : ℝ) - j| ^ q +
        2 * ∑ i ∈ range k, ((k : ℝ) - i) ^ q := by
  have hL : ∑ i ∈ range k, |(i : ℝ) - k| ^ q = ∑ i ∈ range k, ((k : ℝ) - i) ^ q := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) - i by linarith)]
  have hR : ∑ j ∈ range k, |(k : ℝ) - j| ^ q = ∑ i ∈ range k, ((k : ℝ) - i) ^ q := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) - i by linarith)]
  simp only [Finset.sum_range_succ, sub_self, abs_zero, zero_pow hq, add_zero,
    Finset.sum_add_distrib]
  rw [hL, hR]
  ring

/-- Sum of absolute differences over the square of indices. -/
theorem midGrid_sum_pair_abs_one (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range k, |(i : ℝ) - j| = ((k : ℝ) ^ 3 - k) / 3 := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h := midGrid_sum_pair_abs_succ 1 n one_ne_zero
    simp only [pow_one] at h
    rw [h, ih, midGrid_sum_range_sub_tri]
    push_cast
    ring

/-- Sum of cubed absolute differences over the square of indices. -/
theorem midGrid_sum_pair_abs_three (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range k, |(i : ℝ) - j| ^ 3 =
      (3 * (k : ℝ) ^ 5 - 5 * (k : ℝ) ^ 3 + 2 * (k : ℝ)) / 30 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [midGrid_sum_pair_abs_succ 3 n (by norm_num), ih, midGrid_sum_range_sub_pow n 3,
      midGrid_sum_range_add_one_cube]
    push_cast
    ring

/-- Moments and mean absolute differences of the uniform midpoint law on `k` atoms, written in
the form that `midpointEnergy_eq_energyOfMoments` produces. -/
theorem midGrid_law_identities {k : ℕ} (hk : 0 < k) {S : Finset ℝ}
    (hSk : S = (range k).image (fun i : ℕ => ((i : ℝ) + 1 / 2) / (k : ℝ))) {w : ℝ → ℝ}
    (hwk : ∀ a ∈ S, w a = 1 / (k : ℝ)) :
    (∑ a ∈ S, w a * a = midpointMoment 1 (1 / (k : ℝ))) ∧
    (∑ a ∈ S, w a * a ^ 2 = midpointMoment 2 (1 / (k : ℝ))) ∧
    (∑ a ∈ S, w a * a ^ 3 = midpointMoment 3 (1 / (k : ℝ))) ∧
    (∑ a ∈ S, w a * a ^ 4 = midpointMoment 4 (1 / (k : ℝ))) ∧
    (1 / 2 * (∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b|) = targetD 1 (1 / (k : ℝ))) ∧
    (1 / 2 * (∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ^ 3) = targetD 3 (1 / (k : ℝ))) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
  have hpow : ∀ p : ℕ, ∑ a ∈ S, w a * a ^ p = ∑ a ∈ S, (1 / (k : ℝ)) * a ^ p :=
    fun p => Finset.sum_congr rfl fun a ha => by rw [hwk a ha]
  have hpair : ∀ q : ℕ, ∑ a ∈ S, ∑ b ∈ S, w a * w b * |a - b| ^ q =
      ∑ a ∈ S, ∑ b ∈ S, (1 / (k : ℝ)) * (1 / (k : ℝ)) * |a - b| ^ q :=
    fun q => Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
      rw [hwk a ha, hwk b hb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hpow 1
    simp only [pow_one] at h
    have e := midGrid_sum_mul_pow k 1 (1 / (k : ℝ))
    simp only [pow_one] at e
    rw [h, hSk, midGrid_sum_image hk, e, midGrid_sum_pow_one]
    rw [midpointMoment_one]
    field_simp
  · have h := hpow 2
    rw [h, hSk, midGrid_sum_image hk, midGrid_sum_mul_pow k 2 (1 / (k : ℝ)),
      midGrid_sum_pow_two]
    rw [midpointMoment_two]
    field_simp
  · have h := hpow 3
    rw [h, hSk, midGrid_sum_image hk, midGrid_sum_mul_pow k 3 (1 / (k : ℝ)),
      midGrid_sum_pow_three]
    rw [midpointMoment_three]
    field_simp
  · have h := hpow 4
    rw [h, hSk, midGrid_sum_image hk, midGrid_sum_mul_pow k 4 (1 / (k : ℝ)),
      midGrid_sum_pow_four]
    rw [midpointMoment_four]
    field_simp
  · have h := hpair 1
    simp only [pow_one] at h
    have e := midGrid_sum_pair_abs hk 1
    simp only [pow_one] at e
    rw [h, hSk, midGrid_sum_pair_image hk, e, midGrid_sum_pair_abs_one]
    simp only [targetD]
    field_simp
    ring
  · have h := hpair 3
    rw [h, hSk, midGrid_sum_pair_image hk, midGrid_sum_pair_abs hk 3, midGrid_sum_pair_abs_three]
    simp only [targetD]
    field_simp
    ring

/-- Fifth power sum of shifted indices. -/
theorem midGrid_sum_pow_five (k : ℕ) :
    ∑ i ∈ range k, ((i : ℝ) + 1 / 2) ^ 5 =
      (k : ℝ) ^ 6 / 6 - 5 * (k : ℝ) ^ 4 / 24 + 7 * (k : ℝ) ^ 2 / 96 := by
  induction k with
  | zero => rw [Finset.sum_range_zero]; simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- All midpoint moments used by the profile and colour-word formulas. -/
theorem sum_midpoint_pow {k : ℕ} (hk : 0 < k) {d : ℕ} (hd : d ≤ 5) :
    ∑ i ∈ range k, (1 / (k : ℝ)) * (((i : ℝ) + 1 / 2) / k) ^ d =
      midpointMoment d (1 / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [midGrid_sum_mul_pow]
  interval_cases d <;>
    simp only [pow_zero, pow_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      midGrid_sum_pow_one, midGrid_sum_pow_two, midGrid_sum_pow_three, midGrid_sum_pow_four,
      midGrid_sum_pow_five, midpointMoment_zero, midpointMoment_one, midpointMoment_two,
      midpointMoment_three, midpointMoment_four, midpointMoment_five] <;> field_simp

/-- Mean over the finite midpoint grid, with the degree uniform up to five. -/
theorem mean_midpoint_pow {k : ℕ} (hk : 0 < k) {d : ℕ} (hd : d ≤ 5) :
    (∑ l : Fin k, (((l.val : ℝ) + 1 / 2) / k) ^ d) / k = midpointMoment d (1 / k) := by
  rw [← sum_midpoint_pow hk hd, ← Finset.mul_sum, one_div (k : ℝ), inv_mul_eq_div,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) + 1 / 2) / k) ^ d)]

/-- Target for the ordered first increment weighted by the later midpoint to power `d`. -/
noncomputable def midpointWeightedInc (d : ℕ) (s : ℝ) : ℝ :=
  1 / 2 * (midpointMoment (d + 2) s - s ^ 2 * midpointMoment d s / 4)

/-- The weighted first increment reduces to two ordinary midpoint moments. -/
theorem sum_ord_midpoint_weighted {k : ℕ} (hk : 0 < k) {d : ℕ} (hd : d ≤ 3) :
    (∑ l₁ : Fin k, ∑ l₂ : Fin k,
      if l₁ < l₂ then
        ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))) *
          (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d
      else 0) / (k : ℝ) ^ 2 = midpointWeightedInc d (1 / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hinner (l₂ : Fin k) :
      (∑ l₁ : Fin k, if l₁ < l₂ then
          (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))
        else 0) = (l₂.val : ℝ) * ((l₂.val : ℝ) + 1) / (2 * (k : ℝ)) := by
    have hsub : ∀ l₁ : Fin k,
        (if l₁ < l₂ then
            (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))
          else 0) = (if l₁.val < l₂.val then (l₂.val : ℝ) - (l₁.val : ℝ) else 0) / (k : ℝ) := by
      intro l₁; simp only [Fin.lt_def]; split_ifs <;> ring
    simp_rw [hsub, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun l₁ : ℕ =>
      if l₁ < l₂.val then (l₂.val : ℝ) - (l₁ : ℝ) else 0)]
    have htr : ∑ l₁ ∈ Finset.range k, (if l₁ < l₂.val then (l₂.val : ℝ) - (l₁ : ℝ) else 0) =
        ∑ l₁ ∈ Finset.range l₂.val, ((l₂.val : ℝ) - (l₁ : ℝ)) := by
      rw [← Finset.sum_filter,
        show (Finset.range k).filter (· < l₂.val) = Finset.range l₂.val by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    rw [htr, midGrid_sum_range_sub_tri, div_div]
  rw [Finset.sum_comm]
  have hrewrite :
      (∑ l₂ : Fin k, ∑ l₁ : Fin k,
        if l₁ < l₂ then
          ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))) *
            (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d
        else 0) / (k : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ((∑ l₂ : Fin k, (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ (d + 2)) / (k : ℝ) -
        (1 / (k : ℝ)) ^ 2 *
          ((∑ l₂ : Fin k, (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d) / (k : ℝ)) / 4) := by
    have hstep (l₂ : Fin k) :
        (∑ l₁ : Fin k, if l₁ < l₂ then
            ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))) *
              (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d
          else 0) / (k : ℝ) ^ 2 =
        (1 / 2 : ℝ) * ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ (d + 2) / (k : ℝ) -
          (1 / (k : ℝ)) ^ 2 * ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d / (k : ℝ)) / 4) := by
      have hite : (∑ l₁ : Fin k, if l₁ < l₂ then
            ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))) *
              (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d
          else 0) =
          (∑ l₁ : Fin k, if l₁ < l₂ then
            (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))
          else 0) * (((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) ^ d := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => by split_ifs <;> ring
      rw [hite, hinner l₂, pow_add, pow_two]
      field_simp [hk0]; ring
    rw [Finset.sum_div, Finset.sum_congr rfl fun l₂ _ => hstep l₂, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.sum_div]
  rw [hrewrite, mean_midpoint_pow hk (d := d + 2) (by omega),
    mean_midpoint_pow hk (d := d) (by omega),
    midpointWeightedInc]

/-- The ordered third increment of the midpoint grid. -/
theorem sum_ord_midpoint_cube {k : ℕ} (hk : 0 < k) :
    (∑ l₁ : Fin k, ∑ l₂ : Fin k,
      if l₁ < l₂ then
        ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))) ^ 3
      else 0) / (k : ℝ) ^ 2 = targetD 3 (1 / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  let f (i j : Fin k) : ℝ := if i < j then ((j.val : ℝ) - i.val) ^ 3 else 0
  have hf (i j : Fin k) : f i j + f j i = |(i.val : ℝ) - j.val| ^ 3 := by
    rcases lt_trichotomy i j with h | rfl | h
    · have he : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
      simp only [f, h, not_lt.mpr h.le, ↓reduceIte, add_zero, abs_sub_comm (i.val : ℝ),
        abs_of_pos (sub_pos.mpr he)]
    · simp [f]
    · have he : (j.val : ℝ) < i.val := Nat.cast_lt.mpr h
      simp only [f, h, not_lt.mpr h.le, ↓reduceIte, zero_add, abs_of_pos (sub_pos.mpr he)]
  have hsum : (∑ i : Fin k, ∑ j : Fin k, f i j) =
      (k : ℝ) * (3 * (k : ℝ) ^ 4 - 5 * (k : ℝ) ^ 2 + 2) / 60 := by
    have hs : (∑ i : Fin k, ∑ j : Fin k, (f i j + f j i)) =
        (3 * (k : ℝ) ^ 5 - 5 * (k : ℝ) ^ 3 + 2 * (k : ℝ)) / 30 := by
      simp_rw [hf]
      rw [← midGrid_sum_pair_abs_three]
      simp_rw [← Fin.sum_univ_eq_sum_range]
    simp only [Finset.sum_add_distrib] at hs
    rw [Finset.sum_comm (f := fun i j => f j i)] at hs
    linarith only [hs]
  unfold f at hsum
  have hsc : ∀ l₁ l₂ : Fin k,
      (if l₁ < l₂ then
        ((((l₂.val : ℝ) + 1 / 2) / (k : ℝ)) - (((l₁.val : ℝ) + 1 / 2) / (k : ℝ))) ^ 3 else 0) =
      (if l₁ < l₂ then ((l₂.val : ℝ) - (l₁.val : ℝ)) ^ 3 else 0) / (k : ℝ) ^ 3 := fun l₁ l₂ => by
    split_ifs <;> ring
  simp_rw [hsc, ← Finset.sum_div, hsum, targetD]
  field_simp [hk0]

end Percolation
