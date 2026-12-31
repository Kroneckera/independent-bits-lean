/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Telescoping weights for normalized excess

We expand the positive part of the relative excess into nonnegative increments and
bound their square-root moment.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset

namespace Real

/-- The size-normalised excess `ψ_s(y) = (y - s)_+ / y` of an atom count `y`. -/
noncomputable def relativeExcess (s : ℝ) (y : ℕ) : ℝ := max ((y : ℝ) - s) 0 / (y : ℝ)

/-- The telescoping weights `a_m = ψ_s(m) - ψ_s(m - 1)`. -/
noncomputable def excessWeight (s : ℝ) (m : ℕ) : ℝ := relativeExcess s m - relativeExcess s (m - 1)

/-- The relative excess at zero count vanishes. -/
theorem relativeExcess_zero (s : ℝ) : relativeExcess s 0 = 0 := by
  simp [relativeExcess]

/-- The relative excess is nonnegative. -/
theorem relativeExcess_nonneg {s : ℝ} (_hs : 0 ≤ s) (y : ℕ) : 0 ≤ relativeExcess s y := by
  unfold relativeExcess
  exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg y)

/-- At a nonnegative threshold the excess is at most the total count. -/
theorem relativeExcess_le_one {s : ℝ} (hs : 0 ≤ s) (y : ℕ) : relativeExcess s y ≤ 1 := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [relativeExcess]
  · have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    unfold relativeExcess
    rw [div_le_one hy']
    exact max_le (by linarith) (Nat.cast_nonneg y)

/-- Relative excess is nondecreasing in the count. -/
theorem relativeExcess_mono {s : ℝ} (hs : 0 ≤ s) {y y' : ℕ} (h : y ≤ y') :
    relativeExcess s y ≤ relativeExcess s y' := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [relativeExcess_zero]
    exact relativeExcess_nonneg hs y'
  · have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
    have hyy' : (y : ℝ) ≤ y' := by exact_mod_cast h
    have hy'0 : (0 : ℝ) < y' := lt_of_lt_of_le hy0 hyy'
    unfold relativeExcess
    rw [div_le_div_iff₀ hy0 hy'0]
    rcases le_total (y : ℝ) s with hys | hys
    · rw [max_eq_right (by linarith : (y : ℝ) - s ≤ 0), zero_mul]
      exact mul_nonneg (le_max_right _ _) hy0.le
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (y : ℝ) - s)]
      have h1 : ((y : ℝ) - s) * (y' : ℝ) ≤ ((y' : ℝ) - s) * (y : ℝ) := by
        nlinarith [mul_nonneg hs (sub_nonneg.2 hyy')]
      have h2 : ((y' : ℝ) - s) * (y : ℝ) ≤ max ((y' : ℝ) - s) 0 * (y : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hy0.le
      exact h1.trans h2

/-- The increments of relative excess are nonnegative. -/
theorem excessWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : 0 ≤ excessWeight s m := by
  unfold excessWeight
  rw [sub_nonneg]
  exact relativeExcess_mono hs (Nat.sub_le m 1)

private theorem excess_psi_of_le {s : ℝ} {y : ℕ} (hy : (y : ℝ) ≤ s) :
    relativeExcess s y = 0 := by
  unfold relativeExcess
  rw [max_eq_right (by linarith : (y : ℝ) - s ≤ 0), zero_div]

private theorem excess_a_of_le {s : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ s) : excessWeight s m = 0 := by
  have hm' : ((m - 1 : ℕ) : ℝ) ≤ s := (Nat.cast_le.mpr (Nat.sub_le m 1)).trans hm
  unfold excessWeight
  rw [excess_psi_of_le hm, excess_psi_of_le hm', sub_self]

/-- No increment occurs up to count one when the threshold is at least one. -/
theorem excessWeight_eq_zero {s : ℝ} (hs : 1 ≤ s) {m : ℕ} (hm : m ≤ 1) :
    excessWeight s m = 0 := by
  apply excess_a_of_le
  have h1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  linarith

private theorem sum_range_excessWeight (s : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), excessWeight s i = relativeExcess s n := by
  induction n with
  | zero => simp [excessWeight, relativeExcess_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold excessWeight
    rw [Nat.add_sub_cancel]
    ring

/-- Truncated increments telescope to the relative excess. -/
theorem relativeExcess_eq_tsum (s : ℝ) (y : ℕ) :
    relativeExcess s y = ∑' m : ℕ, excessWeight s m * (if m ≤ y then (1 : ℝ) else 0) := by
  have hzero : ∀ m ∉ Finset.range (y + 1),
      excessWeight s m * (if m ≤ y then (1 : ℝ) else 0) = 0 := by
    intro m hm
    have hmy : ¬ m ≤ y := fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp only [hmy, ↓reduceIte, mul_zero]
  rw [tsum_eq_sum hzero, ← sum_range_excessWeight s y]
  apply Finset.sum_congr rfl
  intro m hm
  have hmy : m ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [hmy, ↓reduceIte, mul_one]

private theorem excess_sum_le_one {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∑ i ∈ Finset.range n, excessWeight s i ≤ 1 := by
  cases n with
  | zero => simp
  | succ k =>
    rw [sum_range_excessWeight]
    exact relativeExcess_le_one hs k

/-- The increments are summable. -/
theorem summable_excessWeight {s : ℝ} (hs : 0 ≤ s) : Summable (excessWeight s) :=
  summable_of_sum_range_le (fun m => excessWeight_nonneg hs m) (fun n => excess_sum_le_one hs n)

private theorem excess_tsum_a_le {s : ℝ} (hs : 0 ≤ s) : ∑' m : ℕ, excessWeight s m ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun m => excessWeight_nonneg hs m)
    (fun n => excess_sum_le_one hs n)

private theorem excess_step_real {x w s : ℝ} (hx : 0 < x) (hxw : x ≤ w)
    (hw2 : w ^ 2 = x ^ 2 + 1) (hs : 0 ≤ s) :
    s / (x ^ 2 * w ^ 2) * x ≤ 2 * s / x - 2 * s / w := by
  have hw : 0 < w := lt_of_lt_of_le hx hxw
  have hx' : x ≠ 0 := hx.ne'
  have hw' : w ≠ 0 := hw.ne'
  have key : 2 * s / x - 2 * s / w - s / (x ^ 2 * w ^ 2) * x
      = s * (w - x) ^ 2 / (x * w ^ 2) + s * (w ^ 2 - x ^ 2 - 1) / (x * w ^ 2) := by
    field_simp
    ring
  have h0 : w ^ 2 - x ^ 2 - 1 = 0 := by linarith
  rw [h0, mul_zero, zero_div, add_zero] at key
  have hnn : 0 ≤ s * (w - x) ^ 2 / (x * w ^ 2) :=
    div_nonneg (mul_nonneg hs (sq_nonneg _)) (mul_nonneg hx.le (sq_nonneg _))
  linarith

private theorem excess_step {s : ℝ} (hs : 0 ≤ s) {M : ℕ} (hM : 1 ≤ M) :
    s / ((M : ℝ) * ((M : ℝ) + 1)) * √(M : ℝ) ≤ 2 * s / √(M : ℝ) - 2 * s / √((M : ℝ) + 1) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  have hx0 : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hM0
  have hxw : √(M : ℝ) ≤ √((M : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hw2 : √((M : ℝ) + 1) ^ 2 = √(M : ℝ) ^ 2 + 1 := by
    rw [Real.sq_sqrt hM1, Real.sq_sqrt hM0.le]
  have h := excess_step_real hx0 hxw hw2 hs
  rw [Real.sq_sqrt hM0.le, Real.sq_sqrt hM1] at h
  exact h

private theorem excess_psi_eq_div {s : ℝ} {y : ℕ} (hy : s ≤ (y : ℝ)) :
    relativeExcess s y = ((y : ℝ) - s) / (y : ℝ) := by
  unfold relativeExcess
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ (y : ℝ) - s)]

private theorem excess_a_gen {s : ℝ} {M : ℕ} (hM : 1 ≤ M) (hsM : s ≤ (M : ℝ)) :
    excessWeight s (M + 1) = s / ((M : ℝ) * ((M : ℝ) + 1)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM0' : (M : ℝ) ≠ 0 := hM0.ne'
  have hM1' : (M : ℝ) + 1 ≠ 0 := by positivity
  have hsM1 : s ≤ ((M + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h1 : relativeExcess s (M + 1) = ((M : ℝ) + 1 - s) / ((M : ℝ) + 1) := by
    rw [excess_psi_eq_div hsM1, Nat.cast_add_one]
  have h2 : relativeExcess s M = ((M : ℝ) - s) / (M : ℝ) := excess_psi_eq_div hsM
  unfold excessWeight
  rw [Nat.add_sub_cancel, h1, h2]
  field_simp
  ring

private theorem excess_a_floor {s : ℝ} {N : ℕ} (hN1 : (N : ℝ) ≤ s)
    (hN2 : s < (N : ℝ) + 1) :
    excessWeight s (N + 1) = ((N : ℝ) + 1 - s) / ((N : ℝ) + 1) := by
  have hsN1 : s ≤ ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h1 : relativeExcess s (N + 1) = ((N : ℝ) + 1 - s) / ((N : ℝ) + 1) := by
    rw [excess_psi_eq_div hsN1, Nat.cast_add_one]
  unfold excessWeight
  rw [Nat.add_sub_cancel, h1, excess_psi_of_le hN1, sub_zero]

private theorem excess_base_real {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hzy : z ≤ y) :
    (x ^ 2 - y ^ 2) / x ^ 2 * z ≤ 2 * y - 2 * y ^ 2 / x := by
  have hx' : x ≠ 0 := hx.ne'
  have key : 2 * y - 2 * y ^ 2 / x - (x ^ 2 - y ^ 2) / x ^ 2 * z
      = (x - y) * (2 * x * y - (x + y) * z) / x ^ 2 := by
    field_simp
    ring
  have hk : 0 ≤ 2 * x * y - (x + y) * z := by
    nlinarith [mul_nonneg (add_nonneg hx.le hy) (sub_nonneg.2 hzy),
      mul_nonneg hy (sub_nonneg.2 hxy)]
  have hnn : 0 ≤ (x - y) * (2 * x * y - (x + y) * z) / x ^ 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.2 hxy) hk) (sq_nonneg x)
  linarith

private theorem excess_base {s : ℝ} {N : ℕ} (hs : 0 ≤ s) (hN1 : (N : ℝ) ≤ s)
    (hN2 : s < (N : ℝ) + 1) :
    ((N : ℝ) + 1 - s) / ((N : ℝ) + 1) * √(N : ℝ) ≤ 2 * √s - 2 * s / √((N : ℝ) + 1) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hx : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hxy : √s ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt hN2.le
  have hzy : √(N : ℝ) ≤ √s := Real.sqrt_le_sqrt hN1
  have hx2 : √((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hN0
  have hy2 : √s ^ 2 = s := Real.sq_sqrt hs
  have h := excess_base_real hx (Real.sqrt_nonneg s) hxy hzy
  rw [hx2, hy2] at h
  exact h

private theorem excess_sqrt_partial {s : ℝ} (hs : 1 ≤ s) (n : ℕ) :
    ∑ i ∈ Finset.range n, excessWeight s i * √((i - 1 : ℕ) : ℝ) ≤ 2 * √s := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (N : ℝ) ≤ s ∧ s < (N : ℝ) + 1 :=
    ⟨⌊s⌋₊, Nat.floor_le hs0, Nat.lt_floor_add_one s⟩
  have hzero : ∀ k : ℕ, k ≤ N + 1 →
      ∑ i ∈ Finset.range k, excessWeight s i * √((i - 1 : ℕ) : ℝ) = 0 := by
    intro k hk
    apply Finset.sum_eq_zero
    intro i hi
    have hiN : i ≤ N := by
      have := Finset.mem_range.mp hi
      omega
    rw [excess_a_of_le ((Nat.cast_le.mpr hiN).trans hN1), zero_mul]
  have hind : ∀ M : ℕ, N + 1 ≤ M →
      ∑ i ∈ Finset.range (M + 1), excessWeight s i * √((i - 1 : ℕ) : ℝ) ≤
        2 * √s - 2 * s / √(M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, hzero (N + 1) le_rfl, zero_add, Nat.add_sub_cancel,
        Nat.cast_add_one, excess_a_floor hN1 hN2]
      exact excess_base hs0 hN1 hN2
    | succ M hM ih =>
      have hM1 : 1 ≤ M := by omega
      have hsM : s ≤ (M : ℝ) := by
        have h' : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hstep := excess_step hs0 hM1
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, excess_a_gen hM1 hsM,
        Nat.cast_add_one]
      linarith
  by_cases hn : n ≤ N + 1
  · rw [hzero n hn]
    linarith [Real.sqrt_nonneg s]
  · obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
    have h2 : 0 ≤ 2 * s / √(M : ℝ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith [hind M (by omega)]

private theorem excess_summable_sqrt {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun m : ℕ => excessWeight s m * √((m - 1 : ℕ) : ℝ)) := by
  have hs0 : 0 ≤ s := by linarith
  have hg : ∀ m : ℕ, 0 ≤ excessWeight s m * √((m - 1 : ℕ) : ℝ) :=
    fun m => mul_nonneg (excessWeight_nonneg hs0 m) (Real.sqrt_nonneg _)
  exact summable_of_sum_range_le hg (fun n => excess_sqrt_partial hs n)

private theorem excess_tsum_sqrt_le {s : ℝ} (hs : 1 ≤ s) :
    ∑' m : ℕ, excessWeight s m * √((m - 1 : ℕ) : ℝ) ≤ 2 * √s := by
  have hs0 : 0 ≤ s := by linarith
  have hg : ∀ m : ℕ, 0 ≤ excessWeight s m * √((m - 1 : ℕ) : ℝ) :=
    fun m => mul_nonneg (excessWeight_nonneg hs0 m) (Real.sqrt_nonneg _)
  exact Real.tsum_le_of_sum_range_le hg (fun n => excess_sqrt_partial hs n)

/-- The square-root weighted increments have sum at most `1 + √s`. -/
theorem tsum_excessWeight_mul_sqrt_le {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun m : ℕ => excessWeight s m * (1 + √((m - 1 : ℕ) : ℝ) / 2)) ∧
      ∑' m : ℕ, excessWeight s m * (1 + √((m - 1 : ℕ) : ℝ) / 2) ≤ 1 + √s := by
  have hs0 : 0 ≤ s := by linarith
  have hfun : (fun m : ℕ => excessWeight s m * (1 + √((m - 1 : ℕ) : ℝ) / 2)) =
      fun m : ℕ => excessWeight s m + 1 / 2 * (excessWeight s m * √((m - 1 : ℕ) : ℝ)) := by
    funext m
    ring
  have hsa : Summable (excessWeight s) := summable_excessWeight hs0
  have hsg : Summable (fun m : ℕ => excessWeight s m * √((m - 1 : ℕ) : ℝ)) :=
    excess_summable_sqrt hs
  rw [hfun]
  refine ⟨hsa.add (hsg.mul_left (1 / 2)), ?_⟩
  rw [hsa.tsum_add (hsg.mul_left (1 / 2)), tsum_mul_left]
  have h1 : ∑' m : ℕ, excessWeight s m ≤ 1 := excess_tsum_a_le hs0
  have h2 := excess_tsum_sqrt_le hs
  linarith

end Real
