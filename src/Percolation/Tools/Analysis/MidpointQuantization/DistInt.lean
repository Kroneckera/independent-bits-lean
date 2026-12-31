/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.Arcs

/-!
# Nonnegative energy and proximity to an integer

Each arc contributes a sum of squares and an unused-length penalty. Counting the long arcs
then controls the distance from the reciprocal mesh size to the integers.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- A step term `t ↦ if a ≤ t then c else 0` with `c ≥ 0` is monotone, hence interval integrable. -/
private theorem intervalIntegrable_ite_le (a c : ℝ) (hc : 0 ≤ c) (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ => if a ≤ t then c else 0) volume x y := by
  refine Monotone.intervalIntegrable (fun u v huv => ?_)
  by_cases hu : a ≤ u
  · rw [ite_eq_left hu, ite_eq_left (hu.trans huv)]
  · rw [ite_eq_right hu]
    split_ifs
    · exact hc
    · exact le_rfl

/-- The integral of a step term over `[0, 1]`. -/
private theorem integral_ite_le_zero_one (a c : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..1, (if a ≤ t then c else 0) = c * (1 - a) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_ite_le a c hc 0 a) (intervalIntegrable_ite_le a c hc a 1)
  have hleft : ∫ t in (0 : ℝ)..a, (if a ≤ t then c else 0) = 0 := by
    rcases eq_or_lt_of_le ha.1 with h0 | hpos
    · rw [← h0, intervalIntegral.integral_same]
    · have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
        rw [MeasureTheory.ae_iff]
        simp
      have hcongr : ∫ t in (0 : ℝ)..a, (if a ≤ t then c else 0) =
          ∫ t in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae] with t ht hmem
        rw [Set.uIoc_of_le hpos.le] at hmem
        have hlt : t < a := lt_of_le_of_ne hmem.2 ht
        exact ite_eq_right (not_le.2 hlt)
      rw [hcongr]
      simp
  have hright : ∫ t in a..1, (if a ≤ t then c else 0) = c * (1 - a) := by
    have heq : Set.EqOn (fun t : ℝ => if a ≤ t then c else 0) (fun _ => c) (Set.uIcc a 1) := by
      intro t ht
      rw [Set.uIcc_of_le ha.2] at ht
      exact ite_eq_left ht.1
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm]
  rw [← hsplit, hleft, hright, zero_add]

/-- The integral of the discrete CDF over `[0, 1]` is `∑ w a * (1 - a)`. -/
private theorem integral_discreteCDF_zero_one (S : Finset ℝ) (w : ℝ → ℝ)
    (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∫ t in (0 : ℝ)..1, discreteCDF S w t = ∑ a ∈ S, w a * (1 - a) := by
  unfold discreteCDF
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun a ha => integral_ite_le_zero_one a (w a) (hS a ha) (hw a ha)
  · intro a ha
    exact intervalIntegrable_ite_le a (w a) (hw a ha) 0 1

/-- The increment of `energyU` over `[0, 1]` is `1/2 - ∑ w a * a`. -/
theorem energyU_one_sub_zero (S : Finset ℝ) (w : ℝ → ℝ) (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hsum : ∑ a ∈ S, w a = 1) (s : ℝ) :
    energyU (discreteCDF S w) s 1 - energyU (discreteCDF S w) s 0 =
      1 / 2 - ∑ a ∈ S, w a * a := by
  have hint : ∫ y in (0 : ℝ)..1, energyV (discreteCDF S w) y =
      (∑ a ∈ S, w a * (1 - a)) - 1 / 2 := by
    have hcont : IntervalIntegrable (fun y : ℝ => y) volume 0 1 :=
      (continuous_id).intervalIntegrable 0 1
    simp only [energyV]
    rw [intervalIntegral.integral_sub (discreteCDF_monotone_of_nonneg S w hw).intervalIntegrable
      hcont, integral_discreteCDF_zero_one S w hS hw, integral_id]
    norm_num
  have hsplit : ∑ a ∈ S, w a * (1 - a) = 1 - ∑ a ∈ S, w a * a := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  unfold energyU
  rw [intervalIntegral.integral_same, hint, hsplit]
  ring

/-- Telescoping of a contiguous chain of arcs from `0` to `1`:
`∑ᵢ (φ (bᵢ) - φ (aᵢ)) = φ 1 - φ 0`. -/
private theorem sum_arc_telescope {K : ℕ} (hK : 0 < K) (a b : Fin K → ℝ) (ha0 : a ⟨0, hK⟩ = 0)
    (hbK : b ⟨K - 1, Nat.sub_lt hK one_pos⟩ = 1)
    (hcont : ∀ (i : Fin K) (hi : i.val + 1 < K), b i = a ⟨i.val + 1, hi⟩) (φ : ℝ → ℝ) :
    ∑ i : Fin K, (φ (b i) - φ (a i)) = φ 1 - φ 0 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ j, A j = if h : j < K then a ⟨j, h⟩ else 1 :=
    ⟨fun j => if h : j < K then a ⟨j, h⟩ else 1, fun j => rfl⟩
  have hAa : ∀ i : Fin K, a i = A i.val := fun i => by
    rw [hA, dite_eq_left i.isLt]
  have hAb : ∀ i : Fin K, b i = A (i.val + 1) := by
    intro i
    by_cases hi : i.val + 1 < K
    · rw [hcont i hi, hA, dite_eq_left hi]
    · have hlt := i.isLt
      have hiK : i = ⟨K - 1, Nat.sub_lt hK one_pos⟩ :=
        Fin.ext (by change i.val = K - 1; omega)
      have hnot : ¬ ((⟨K - 1, Nat.sub_lt hK one_pos⟩ : Fin K).val + 1 < K) := by
        change ¬ (K - 1 + 1 < K)
        omega
      rw [hiK, hbK, hA, dite_eq_right hnot]
  calc ∑ i : Fin K, (φ (b i) - φ (a i))
      = ∑ i : Fin K, (φ (A (i.val + 1)) - φ (A i.val)) :=
        Finset.sum_congr rfl fun i _ => by rw [hAb i, hAa i]
    _ = ∑ j ∈ Finset.range K, (φ (A (j + 1)) - φ (A j)) :=
        Fin.sum_univ_eq_sum_range (fun j => φ (A (j + 1)) - φ (A j)) K
    _ = φ (A K) - φ (A 0) := Finset.sum_range_sub (fun j => φ (A j)) K
    _ = φ 1 - φ 0 := by
        have h1 : A K = 1 := by rw [hA, dite_eq_right (lt_irrefl K)]
        have h0 : A 0 = 0 := by rw [hA, dite_eq_left hK, ha0]
        rw [h1, h0]

/-- Halving a quotient: `h / 2 * (80 E / h ^ 4) = 40 E / h ^ 3`. -/
private theorem half_mul_eighty_div (E h : ℝ) (hh : h ≠ 0) :
    h / 2 * (80 * E / h ^ 4) = 40 * E / h ^ 3 := by
  field_simp
  ring

/-- Splitting a quotient over the common denominator `2 * h`. -/
private theorem add_mul_div_two_mul (A B h : ℝ) (hh : h ≠ 0) :
    (A + h * B) / (2 * h) = A / (2 * h) + B / 2 := by
  field_simp

/-- Rewriting `1 / (2 * h) - F` through the two sign-class counts `F` and `G`. -/
private theorem sub_card_div_two_mul (h F G : ℝ) (hh : h ≠ 0) :
    1 / (2 * h) - F = ((1 - h * (F + G)) - h * (F - G)) / (2 * h) := by
  field_simp
  ring

/-- Short/long arc energy estimates: slack `∑ (l - d)`, short-arc sums `∑ d` and `∑ d²`,
long-arc count `L.card ≤ 2 / h`, and Cauchy–Schwarz bounds on `∑_L |d² - h²|` and
`∑_L |d - h|`. -/
theorem arc_length_error_le {ι : Type*} (T : Finset ι) (h E : ℝ) (hh : 0 < h)
    (d l : ι → ℝ) (hd0 : ∀ i ∈ T, 0 ≤ d i) (hdl : ∀ i ∈ T, d i ≤ l i)
    (hl : ∑ i ∈ T, l i = 1)
    (hlow : ∑ i ∈ T, (d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 + h ^ 4 / 45 * (l i - d i)) ≤ E) :
    let L := T.filter (fun i => h / 2 ≤ d i)
    let Sh := T.filter (fun i => ¬ (h / 2 ≤ d i))
    ∑ i ∈ T, (l i - d i) ≤ 45 * E / h ^ 4 ∧
    ∑ i ∈ Sh, d i ≤ 80 * E / h ^ 4 ∧
    ∑ i ∈ Sh, d i ^ 2 ≤ 40 * E / h ^ 3 ∧
    (L.card : ℝ) ≤ 2 / h ∧
    ∑ i ∈ L, |d i ^ 2 - h ^ 2| ≤ √(180 * E) / h ∧
    ∑ i ∈ L, |d i - h| ≤ √(180 * E) / h ^ 2 := by
  classical
  intro L Sh
  have hh0 : h ≠ 0 := hh.ne'
  have hLmem : ∀ i ∈ L, i ∈ T ∧ h / 2 ≤ d i := fun i hi => Finset.mem_filter.1 hi
  have hShmem : ∀ i ∈ Sh, i ∈ T ∧ d i < h / 2 := fun i hi => by
    have h' := Finset.mem_filter.1 hi
    exact ⟨h'.1, not_le.1 h'.2⟩
  have hl0 : ∀ i ∈ T, 0 ≤ l i := fun i hi => (hd0 i hi).trans (hdl i hi)
  have hA0 : ∀ i ∈ T, 0 ≤ d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 := fun i hi =>
    div_nonneg (mul_nonneg (hd0 i hi) (sq_nonneg _)) (by norm_num)
  have hB0 : ∀ i ∈ T, 0 ≤ h ^ 4 / 45 * (l i - d i) := fun i hi =>
    mul_nonneg (div_nonneg (by positivity) (by norm_num)) (sub_nonneg.2 (hdl i hi))
  have hAsum : ∑ i ∈ T, d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 ≤ E := by
    have h1 : 0 ≤ ∑ i ∈ T, h ^ 4 / 45 * (l i - d i) := Finset.sum_nonneg hB0
    rw [Finset.sum_add_distrib] at hlow
    linarith only [hlow, h1]
  have hBsum : h ^ 4 / 45 * ∑ i ∈ T, (l i - d i) ≤ E := by
    have h1 : 0 ≤ ∑ i ∈ T, d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 := Finset.sum_nonneg hA0
    rw [Finset.sum_add_distrib] at hlow
    rw [Finset.mul_sum]
    linarith only [hlow, h1]
  have hld : ∑ i ∈ T, (l i - d i) ≤ 45 * E / h ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hBsum]
  have hpt_short : ∀ i ∈ Sh, h ^ 4 / 80 * d i ≤ d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 := by
    intro i hi
    obtain ⟨hiT, hdlt⟩ := hShmem i hi
    have hd := hd0 i hiT
    have hd2 : d i ^ 2 ≤ (h / 2) ^ 2 := pow_le_pow_left₀ hd hdlt.le 2
    have hq : (h / 2) ^ 2 = h ^ 2 / 4 := by ring
    have h1 : 3 * h ^ 2 / 4 ≤ h ^ 2 - d i ^ 2 := by
      linarith only [hd2, hq]
    have h2 : (3 * h ^ 2 / 4) ^ 2 ≤ (h ^ 2 - d i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (d i ^ 2 - h ^ 2) ^ 2 = (h ^ 2 - d i ^ 2) ^ 2 := by ring
    have h5 : (3 * h ^ 2 / 4) ^ 2 = 9 * h ^ 4 / 16 := by ring
    have h4 : d i * (9 * h ^ 4 / 16) ≤ d i * (d i ^ 2 - h ^ 2) ^ 2 := by
      rw [h3]
      exact mul_le_mul_of_nonneg_left (h5 ▸ h2) hd
    linarith only [h4]
  have hShd : ∑ i ∈ Sh, d i ≤ 80 * E / h ^ 4 := by
    have h1 : ∑ i ∈ Sh, h ^ 4 / 80 * d i ≤ ∑ i ∈ Sh, d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 :=
      Finset.sum_le_sum hpt_short
    have h2 : ∑ i ∈ Sh, d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 ≤ E :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => hA0 i hi)) hAsum
    rw [← Finset.mul_sum] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith only [h1, h2]
  have hShd2 : ∑ i ∈ Sh, d i ^ 2 ≤ 40 * E / h ^ 3 := by
    have h1 : ∑ i ∈ Sh, d i ^ 2 ≤ ∑ i ∈ Sh, h / 2 * d i :=
      Finset.sum_le_sum fun i hi => by
        obtain ⟨hiT, hdlt⟩ := hShmem i hi
        have hd := hd0 i hiT
        linarith only [mul_nonneg hd (sub_nonneg.2 hdlt.le)]
    rw [← Finset.mul_sum] at h1
    have h2 : h / 2 * ∑ i ∈ Sh, d i ≤ h / 2 * (80 * E / h ^ 4) :=
      mul_le_mul_of_nonneg_left hShd (by positivity)
    have h3 : h / 2 * (80 * E / h ^ 4) = 40 * E / h ^ 3 :=
      half_mul_eighty_div E h hh0
    exact h1.trans (h2.trans_eq h3)
  have hLpos : ∀ i ∈ L, 0 < d i := fun i hi => lt_of_lt_of_le (half_pos hh) (hLmem i hi).2
  have hCS : (∑ i ∈ L, |d i ^ 2 - h ^ 2|) ^ 2 ≤
      (∑ i ∈ L, 1 / d i) * ∑ i ∈ L, d i * (d i ^ 2 - h ^ 2) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul L (r := fun i => |d i ^ 2 - h ^ 2|)
      (f := fun i => 1 / d i) (g := fun i => d i * (d i ^ 2 - h ^ 2) ^ 2)
      (fun i hi => (one_div_pos.2 (hLpos i hi)).le)
      (fun i hi => mul_nonneg (hLpos i hi).le (sq_nonneg _)) ?_
    intro i hi
    have hdne : d i ≠ 0 := (hLpos i hi).ne'
    change |d i ^ 2 - h ^ 2| ^ 2 ≤ 1 / d i * (d i * (d i ^ 2 - h ^ 2) ^ 2)
    rw [sq_abs, ← mul_assoc, one_div_mul_cancel hdne, one_mul]
  have hc : (L.card : ℝ) * (h / 2) ≤ 1 := by
    have h1 : ∑ i ∈ L, h / 2 ≤ ∑ i ∈ L, l i := Finset.sum_le_sum fun i hi => by
      exact (hLmem i hi).2.trans (hdl i (hLmem i hi).1)
    have h2 : ∑ i ∈ L, l i ≤ ∑ i ∈ T, l i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _ => hl0 i hi)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith only [h1, h2, hl]
  have hc' : (L.card : ℝ) ≤ 2 / h := by
    rw [le_div_iff₀ hh]
    linarith only [hc]
  have hGle : ∑ i ∈ L, 1 / d i ≤ 2 / h * (2 / h) := by
    calc ∑ i ∈ L, 1 / d i ≤ ∑ i ∈ L, 2 / h := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := one_div_le_one_div_of_le (half_pos hh) (hLmem i hi).2
          rwa [one_div_div] at this
      _ = (L.card : ℝ) * (2 / h) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 / h * (2 / h) := mul_le_mul_of_nonneg_right hc' (by positivity)
  have hQ : ∑ i ∈ L, d i * (d i ^ 2 - h ^ 2) ^ 2 ≤ 45 * E := by
    have h1 : ∑ i ∈ L, d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 ≤ E :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => hA0 i hi)) hAsum
    have h2 : ∑ i ∈ L, d i * (d i ^ 2 - h ^ 2) ^ 2 =
        45 * ∑ i ∈ L, d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith only [h1, h2]
  have hA2 : (∑ i ∈ L, |d i ^ 2 - h ^ 2|) ^ 2 ≤ 180 * E / h ^ 2 := by
    calc (∑ i ∈ L, |d i ^ 2 - h ^ 2|) ^ 2
        ≤ (∑ i ∈ L, 1 / d i) * ∑ i ∈ L, d i * (d i ^ 2 - h ^ 2) ^ 2 := hCS
      _ ≤ (2 / h * (2 / h)) * (45 * E) :=
          mul_le_mul hGle hQ
            (Finset.sum_nonneg fun i hi => mul_nonneg (hLpos i hi).le (sq_nonneg _)) (by positivity)
      _ = 180 * E / h ^ 2 := by ring
  have hA : ∑ i ∈ L, |d i ^ 2 - h ^ 2| ≤ √(180 * E) / h := by
    have hA0' : 0 ≤ ∑ i ∈ L, |d i ^ 2 - h ^ 2| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hsq : ((∑ i ∈ L, |d i ^ 2 - h ^ 2|) * h) ^ 2 ≤ 180 * E := by
      have h1 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg h)
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hh0)] at h1
      rw [mul_pow]
      exact h1
    rw [le_div_iff₀ hh]
    calc (∑ i ∈ L, |d i ^ 2 - h ^ 2|) * h
        = √(((∑ i ∈ L, |d i ^ 2 - h ^ 2|) * h) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg hA0' hh.le)).symm
      _ ≤ √(180 * E) := Real.sqrt_le_sqrt hsq
  have hdev : ∑ i ∈ L, |d i - h| ≤ √(180 * E) / h ^ 2 := by
    have h1 : h * ∑ i ∈ L, |d i - h| ≤ ∑ i ∈ L, |d i ^ 2 - h ^ 2| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hpos : 0 < d i + h := add_pos (hLpos i hi) hh
      have hfac : |d i ^ 2 - h ^ 2| = |d i - h| * (d i + h) := by
        rw [show d i ^ 2 - h ^ 2 = (d i - h) * (d i + h) by ring, abs_mul, abs_of_pos hpos]
      rw [hfac]
      linarith only [mul_nonneg (abs_nonneg (d i - h)) (hLpos i hi).le]
    have h4 : (∑ i ∈ L, |d i - h|) * h ^ 2 ≤ √(180 * E) := by
      have h5 := mul_le_mul_of_nonneg_right (le_trans h1 hA) hh.le
      rw [div_mul_cancel₀ _ hh0] at h5
      linarith only [h5]
    rw [le_div_iff₀ (pow_pos hh 2)]
    exact h4
  exact ⟨hld, hShd, hShd2, hc', hA, hdev⟩

private theorem scaled_arc_error_le {h E X L B : ℝ} (hh : 0 < h) (hE : 0 ≤ E)
    (hPbd : |1 - h * L| ≤ 125 * E / h ^ 4 + √(180 * E) / h ^ 2)
    (hMbd : |h ^ 2 * B| ≤ 2 * |X - 1 / 2| + 40 * E / h ^ 3 + √(180 * E) / h) :
    |((1 - h * L) - h * B) / (2 * h)| ≤ 200 * (√E / h ^ 3 + E / h ^ 5 + |X - 1 / 2| / h ^ 2) := by
  set R := √(180 * E)
  have hR14 : R ≤ 14 * √E := by
    have h180 : √(180 : ℝ) ≤ 14 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    rw [show R = √(180 * E) from rfl, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 180) E]
    exact mul_le_mul_of_nonneg_right h180 (Real.sqrt_nonneg _)
  have hRdiv : R / (2 * h ^ 3) ≤ 7 * (√E / h ^ 3) := by
    have h1 : R / (2 * h ^ 3) ≤ 14 * √E / (2 * h ^ 3) := by gcongr
    have h2 : 14 * √E / (2 * h ^ 3) = 7 * (√E / h ^ 3) := by ring
    linarith only [h1, h2]
  have hP1 : |1 - h * L| / (2 * h) ≤ 125 / 2 * (E / h ^ 5) + 7 * (√E / h ^ 3) := by
    have h1 : |1 - h * L| / (2 * h) ≤ (125 * E / h ^ 4 + R / h ^ 2) / (2 * h) := by
      gcongr
    have h2 : (125 * E / h ^ 4 + R / h ^ 2) / (2 * h) =
        125 / 2 * (E / h ^ 5) + R / (2 * h ^ 3) := by ring
    linarith only [h1, h2, hRdiv]
  have hY := hMbd
  rw [abs_mul, abs_of_pos (pow_pos hh 2)] at hY
  have hM2 : |B| ≤
      (2 * |X - 1 / 2| + 40 * E / h ^ 3 + R / h) / h ^ 2 := by
    rw [le_div_iff₀ (pow_pos hh 2)]
    linarith only [hY]
  have hP2 : |B| / 2 ≤
      |X - 1 / 2| / h ^ 2 + 20 * (E / h ^ 5) + 7 * (√E / h ^ 3) := by
    have h1 : |B| / 2 ≤
        (2 * |X - 1 / 2| + 40 * E / h ^ 3 + R / h) / h ^ 2 / 2 := by gcongr
    have h2 : (2 * |X - 1 / 2| + 40 * E / h ^ 3 + R / h) / h ^ 2 / 2 =
        |X - 1 / 2| / h ^ 2 + 20 * (E / h ^ 5) + R / (2 * h ^ 3) := by ring
    linarith only [h1, h2, hRdiv]
  have hsplitabs : |(1 - h * L) - h * B| /
      (2 * h) ≤ |1 - h * L| / (2 * h) +
        |B| / 2 := by
    have h1 : |(1 - h * L) - h * B| ≤
        |1 - h * L| + h * |B| := by
      calc _ ≤ |1 - h * L| + |h * B| :=
            abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_pos hh]
    have h2 : (|1 - h * L| + h * |B|) /
        (2 * h) = |1 - h * L| / (2 * h) +
          |B| / 2 :=
          add_mul_div_two_mul _ _ h hh.ne'
    calc _ ≤ (|1 - h * L| + h * |B|) /
          (2 * h) := by gcongr
      _ = _ := h2
  have hEa : 0 ≤ E / h ^ 5 := div_nonneg hE (by positivity)
  have hsE : 0 ≤ √E / h ^ 3 := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hc3 : 0 ≤ |X - 1 / 2| / h ^ 2 := div_nonneg (abs_nonneg _) (by positivity)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
  linarith only [hsplitabs, hP1, hP2, hEa, hsE, hc3]

/-- Combining the short/long bounds to bound `|1 / (2 h) - N₊|`. -/
private theorem exists_nat_near_arc_count {ι : Type*} (T : Finset ι) (h E X : ℝ) (hh : 0 < h)
    (hE : 0 ≤ E) (d l : ι → ℝ) (fall : ι → Bool)
    (hd0 : ∀ i ∈ T, 0 ≤ d i) (hdl : ∀ i ∈ T, d i ≤ l i)
    (hl : ∑ i ∈ T, l i = 1)
    (hsig : ∑ i ∈ T, (if fall i then (-1 : ℝ) else 1) * d i ^ 2 = 1 - 2 * X)
    (hlow : ∑ i ∈ T, (d i * (d i ^ 2 - h ^ 2) ^ 2 / 45 + h ^ 4 / 45 * (l i - d i)) ≤ E) :
    ∃ k : ℕ, |1 / (2 * h) - (k : ℝ)| ≤ 200 * (√E / h ^ 3 + E / h ^ 5 + |X - 1 / 2| / h ^ 2) := by
  classical
  set L := T.filter (fun i => h / 2 ≤ d i)
  set Sh := T.filter (fun i => ¬ (h / 2 ≤ d i))
  set R := √(180 * E)
  obtain ⟨hld, hShd, hShd2, _, hA, hdev⟩ := arc_length_error_le T h E hh d l hd0 hdl hl hlow
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ L, f i + ∑ i ∈ Sh, f i = ∑ i ∈ T, f i := fun f =>
    Finset.sum_filter_add_sum_filter_not T _ f
  have hShmem : ∀ i ∈ Sh, i ∈ T := fun i hi => (Finset.mem_filter.1 hi).1
  have hP : 1 - h * (L.card : ℝ) = ∑ i ∈ T, (l i - d i) + ∑ i ∈ Sh, d i + ∑ i ∈ L, (d i - h) := by
    have e1 : ∑ i ∈ T, l i = ∑ i ∈ T, (l i - d i) + ∑ i ∈ T, d i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i ∈ L, (d i - h) = ∑ i ∈ L, d i - (L.card : ℝ) * h := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have e3 := hsplit d
    linarith only [e1, e2, e3, hl]
  have hPbd : |1 - h * (L.card : ℝ)| ≤ 125 * E / h ^ 4 + R / h ^ 2 := by
    rw [hP]
    have hX1 : 0 ≤ ∑ i ∈ T, (l i - d i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.2 (hdl i hi)
    have hX2 : 0 ≤ ∑ i ∈ Sh, d i := Finset.sum_nonneg fun i hi => hd0 i (hShmem i hi)
    have hX3' := abs_le.1 (le_trans (Finset.abs_sum_le_sum_abs _ _) hdev)
    have hE4 : 0 ≤ 125 * E / h ^ 4 :=
      div_nonneg (mul_nonneg (by norm_num) hE) (by positivity)
    have hsplit125 : 125 * E / h ^ 4 = 45 * E / h ^ 4 + 80 * E / h ^ 4 := by ring
    rw [abs_le]
    exact ⟨by linarith only [hX3'.1, hX1, hX2, hE4],
      by linarith only [hX3'.2, hld, hShd, hsplit125]⟩
  have hσabs : ∀ i : ι, |(if fall i then (-1 : ℝ) else 1)| = 1 := fun i => by
    split_ifs <;> norm_num
  have hMbd : |h ^ 2 * ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1)| ≤
      2 * |X - 1 / 2| + 40 * E / h ^ 3 + R / h := by
    have hsplitσ := hsplit (fun i => (if fall i then (-1 : ℝ) else 1) * d i ^ 2)
    have hLpart : ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) * d i ^ 2 =
        h ^ 2 * ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) +
          ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) * (d i ^ 2 - h ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hS1 : |∑ i ∈ Sh, (if fall i then (-1 : ℝ) else 1) * d i ^ 2| ≤ 40 * E / h ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => by
        rw [abs_mul, hσabs i, one_mul, abs_of_nonneg (sq_nonneg _)]).trans hShd2)
    have hS2 : |∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) * (d i ^ 2 - h ^ 2)| ≤ R / h :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => by
        rw [abs_mul, hσabs i, one_mul]).trans hA)
    have h12 : |1 - 2 * X| = 2 * |X - 1 / 2| := by
      rw [show 1 - 2 * X = -(2 * (X - 1 / 2)) by ring, abs_neg, abs_mul, abs_two]
    have hid : h ^ 2 * ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) =
        (1 - 2 * X) - ∑ i ∈ Sh, (if fall i then (-1 : ℝ) else 1) * d i ^ 2 -
          ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) * (d i ^ 2 - h ^ 2) := by
      linear_combination hsig + hsplitσ - hLpart
    have hS1' := abs_le.1 hS1
    have hS2' := abs_le.1 hS2
    rw [hid, abs_le]
    constructor <;> linarith only [hS1'.1, hS1'.2, hS2'.1, hS2'.2, le_abs_self (1 - 2 * X),
      neg_abs_le (1 - 2 * X), h12]
  have hcount : (L.card : ℝ) = ((L.filter (fun i => fall i = false)).card : ℝ) +
      ((L.filter (fun i => fall i = true)).card : ℝ) := by
    have e : ∑ i ∈ L, (1 : ℝ) = ∑ i ∈ L, ((if fall i = false then (1 : ℝ) else 0) +
        (if fall i = true then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun i _ => by cases fall i <;> simp
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul, mul_one] at e
    linarith only [e]
  have hsgn : ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) =
      ((L.filter (fun i => fall i = false)).card : ℝ) -
        ((L.filter (fun i => fall i = true)).card : ℝ) := by
    have e : ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1) =
        ∑ i ∈ L, ((if fall i = false then (1 : ℝ) else 0) -
          (if fall i = true then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun i _ => by cases fall i <;> simp
    rw [e, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  refine ⟨(L.filter (fun i => fall i = false)).card, ?_⟩
  have hkey : 1 / (2 * h) - ((L.filter (fun i => fall i = false)).card : ℝ) =
      ((1 - h * (L.card : ℝ)) - h * ∑ i ∈ L, (if fall i then (-1 : ℝ) else 1)) / (2 * h) := by
    rw [hsgn, hcount]
    exact sub_card_div_two_mul h _ _ hh.ne'
  rw [hkey]
  exact scaled_arc_error_le hh hE hPbd hMbd

/-- The low endpoint in terms of the peak and the effective length. -/
theorem EnergyArcData.hlow {F : ℝ → ℝ} {s : ℝ} (A : EnergyArcData F s) :
    (if A.falling then energyU F s A.b else energyU F s A.a) = A.H - A.d ^ 2 / 2 :=
  A.valid.hlow

/-- The energy lower bound in terms of the peak height. -/
theorem EnergyArcData.henergy {F : ℝ → ℝ} {s : ℝ} (A : EnergyArcData F s) :
    A.d * ((A.H - A.d ^ 2 / 6) ^ 2 + (A.d ^ 2 - (s / 2) ^ 2) ^ 2 / 45) +
      (s / 2) ^ 4 / 45 * (A.b - A.a - A.d) ≤
    ∫ t in A.a..A.b, (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 +
      (s / 2) ^ 4 / 45) := A.valid.henergy

/-- Every arc contributes nonnegative energy, for every real mesh parameter. -/
theorem EnergyArcData.energy_nonneg {F : ℝ → ℝ} {s : ℝ} (A : EnergyArcData F s) :
    0 ≤ ∫ t in A.a..A.b, (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 +
      (s / 2) ^ 4 / 45) := by
  apply le_trans _ A.henergy
  exact add_nonneg (mul_nonneg A.valid.hd0 (by positivity))
    (mul_nonneg (by positivity) (sub_nonneg.mpr A.valid.hdl))

/-- Nonnegativity for any finite probability distribution on the unit interval. -/
theorem midpointEnergy_nonneg {S : Finset ℝ} {w : ℝ → ℝ} (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hsum : ∑ a ∈ S, w a = 1) (s : ℝ) :
    0 ≤ midpointEnergy (discreteCDF S w) s := by
  obtain ⟨_, _, arcs, -, -, -, he⟩ := exists_energy_arcs S w hS hw hsum s
  rw [he]
  exact Finset.sum_nonneg fun i _ => (arcs i).energy_nonneg

/-- **Nonnegativity and distance-to-integers bound**: for every finitely supported
probability law `(S, w)` on `[0, 1]` and `0 < s ≤ 1`, `E_* ≥ 0` and `dist (1 / s, ℤ)` is bounded
by an absolute multiple of `√E_* / h³ + E_* / h⁵ + |E X - 1 / 2| / h²` where `h = s / 2`. -/
theorem midpointEnergy_dist_int :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℝ) (w : ℝ → ℝ),
      (∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) → (∀ a ∈ S, 0 ≤ w a) → ∑ a ∈ S, w a = 1 →
      ∀ s ∈ Ioc (0 : ℝ) 1,
        ∃ k : ℤ, |1 / s - (k : ℝ)| ≤
          C * (√(midpointEnergy (discreteCDF S w) s) / (s / 2) ^ 3 +
            midpointEnergy (discreteCDF S w) s / (s / 2) ^ 5 +
            |∑ a ∈ S, w a * a - 1 / 2| / (s / 2) ^ 2) := by
  refine ⟨200, by norm_num, fun S w hS hw hsum s hs => ?_⟩
  obtain ⟨K, hK, arcs, ha0, hbK, hcont, hEq⟩ := exists_energy_arcs S w hS hw hsum s
  have hs2 : (0 : ℝ) < s / 2 := half_pos hs.1
  have hd0 : ∀ i : Fin K, 0 ≤ (arcs i).d := fun i => (arcs i).valid.hd0
  have hdl : ∀ i : Fin K, (arcs i).d ≤ (arcs i).b - (arcs i).a := fun i => (arcs i).valid.hdl
  have hlow_i : ∀ i : Fin K, (arcs i).d * ((arcs i).d ^ 2 - (s / 2) ^ 2) ^ 2 / 45 +
      (s / 2) ^ 4 / 45 * ((arcs i).b - (arcs i).a - (arcs i).d) ≤
      ∫ t in (arcs i).a..(arcs i).b, (energyU (discreteCDF S w) s t ^ 2 -
        2 * (s / 2) ^ 2 / 15 * energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45) := by
    intro i
    have h1 := (arcs i).henergy
    have h2 : 0 ≤ (arcs i).d * ((arcs i).H - (arcs i).d ^ 2 / 6) ^ 2 :=
      mul_nonneg (hd0 i) (sq_nonneg _)
    linarith only [h1, h2]
  have hE0 := midpointEnergy_nonneg hS hw hsum s
  have hlow : ∑ i : Fin K, ((arcs i).d * ((arcs i).d ^ 2 - (s / 2) ^ 2) ^ 2 / 45 +
      (s / 2) ^ 4 / 45 * ((arcs i).b - (arcs i).a - (arcs i).d)) ≤
      midpointEnergy (discreteCDF S w) s := by
    rw [hEq]
    exact Finset.sum_le_sum fun i _ => hlow_i i
  have htel : ∑ i : Fin K, (energyU (discreteCDF S w) s (arcs i).b -
      energyU (discreteCDF S w) s (arcs i).a) =
      energyU (discreteCDF S w) s 1 - energyU (discreteCDF S w) s 0 :=
    sum_arc_telescope hK (fun i => (arcs i).a) (fun i => (arcs i).b) ha0 hbK hcont _
  have hl_sum : ∑ i : Fin K, ((arcs i).b - (arcs i).a) = 1 :=
    (sum_arc_telescope hK (fun i => (arcs i).a) (fun i => (arcs i).b) ha0 hbK hcont
      (fun x => x)).trans (by norm_num)
  have hu1 := energyU_one_sub_zero S w hS hw hsum s
  have hu : ∀ i : Fin K, energyU (discreteCDF S w) s (arcs i).b -
      energyU (discreteCDF S w) s (arcs i).a =
      (if (arcs i).falling then (-1 : ℝ) else 1) * (arcs i).d ^ 2 / 2 := by
    intro i
    have hH := (arcs i).hH
    have hlw := (arcs i).hlow
    cases hf : (arcs i).falling
    · simp only [hf, Bool.false_eq_true, ite_false] at hH hlw ⊢
      linarith only [hH, hlw]
    · simp only [hf, ite_true] at hH hlw ⊢
      linarith only [hH, hlw]
  have hsig_half : ∑ i : Fin K, (if (arcs i).falling then (-1 : ℝ) else 1) * (arcs i).d ^ 2 / 2 =
      1 / 2 - ∑ a ∈ S, w a * a := by
    rw [← hu1, ← htel]
    exact Finset.sum_congr rfl fun i _ => (hu i).symm
  have hsig : ∑ i : Fin K, (if (arcs i).falling then (-1 : ℝ) else 1) * (arcs i).d ^ 2 =
      1 - 2 * ∑ a ∈ S, w a * a := by
    have e : ∑ i : Fin K, (if (arcs i).falling then (-1 : ℝ) else 1) * (arcs i).d ^ 2 =
        2 * ∑ i : Fin K, (if (arcs i).falling then (-1 : ℝ) else 1) * (arcs i).d ^ 2 / 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hsig_half]
    ring
  obtain ⟨k, hk⟩ := exists_nat_near_arc_count Finset.univ (s / 2)
    (midpointEnergy (discreteCDF S w) s)
    (∑ a ∈ S, w a * a) hs2 hE0 (fun i => (arcs i).d) (fun i => (arcs i).b - (arcs i).a)
    (fun i => (arcs i).falling) (fun i _ => hd0 i) (fun i _ => hdl i) hl_sum hsig hlow
  refine ⟨(k : ℤ), ?_⟩
  have e : 1 / s = 1 / (2 * (s / 2)) := by congr 1; ring
  rw [e, Int.cast_natCast]
  exact hk

end Percolation
