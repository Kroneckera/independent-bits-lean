/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.EqualityCase

/-!
# Geometry of nearly optimal arcs

Compare long arcs with successive half-cells of the midpoint grid. Bounds for short arcs
and cumulative length errors control the positions and orientations of the long arcs.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- The midpoint distribution function is nondecreasing. -/
theorem midpointCDF_monotone (k : ℕ) : Monotone (midpointCDF k) := by
  unfold midpointCDF
  exact discreteCDF_monotone_of_nonneg _ _ fun a _ => by positivity

/-- The midpoint distribution function takes values in the unit interval. -/
theorem midpointCDF_mem_Icc (k : ℕ) (hk : 0 < k) (t : ℝ) :
    0 ≤ midpointCDF k t ∧ midpointCDF k t ≤ 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [midpointCDF_eq_count k hk t]
  refine ⟨by positivity, (div_le_one hkpos).2 ?_⟩
  exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_range k).le)

/-- Value of the midpoint CDF on the `r`-th half-cell `[r / (2k), (r + 1) / (2k))`. -/
theorem midpointCDF_on_cell (k : ℕ) (hk : 0 < k) (r : ℕ) (hr : r < 2 * k) (t : ℝ)
    (h1 : (r : ℝ) / (2 * k) ≤ t) (h2 : t < ((r : ℝ) + 1) / (2 * k)) :
    midpointCDF k t = if r % 2 = 0 then (r : ℝ) / (2 * k) else ((r : ℝ) + 1) / (2 * k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' r
  · simp only [show (2 * j) % 2 = 0 by omega, ↓reduceIte]
    have e1 : ((2 * j : ℕ) : ℝ) / (2 * k) = (j : ℝ) / k := by
      push_cast; field_simp
    have e2 : (((2 * j : ℕ) : ℝ) + 1) / (2 * k) = ((j : ℝ) + 1 / 2) / k := by
      push_cast; field_simp
    rw [e1] at h1 ⊢
    rw [e2] at h2
    exact midpointCDF_cell_low k hk t j (by omega) h1 h2
  · simp only [show ¬ ((2 * j + 1) % 2 = 0) by omega, ↓reduceIte]
    have e1 : ((2 * j + 1 : ℕ) : ℝ) / (2 * k) = ((j : ℝ) + 1 / 2) / k := by
      push_cast; field_simp
    have e2 : (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 * k) = ((j : ℝ) + 1) / k := by
      push_cast; field_simp; ring
    rw [e2]
    rw [e1] at h1
    rw [e2] at h2
    exact midpointCDF_cell_high k hk t j (by omega) h1 h2

/-- Bound `∫ |c - G|` over an interval of arbitrary orientation when `|c - G| ≤ 1`. -/
theorem integral_abs_sub_le_length (G : ℝ → ℝ) (c x y : ℝ) (hbd : ∀ t, |c - G t| ≤ 1) :
    ∫ t in x..y, |c - G t| ≤ |x - y| := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (f := fun t => |c - G t|) (C := 1)
    (fun t _ => by simpa [Real.norm_eq_abs, abs_abs] using hbd t)
  rw [Real.norm_eq_abs, one_mul] at h1
  exact (le_abs_self _).trans (h1.trans (abs_sub_comm y x).le)

/-- Mismatch bound: if `G = c` on the cell `[u, v)`, then `∫_a^b |c - G| ≤ |a - u| + |b - v|`. -/
private theorem integral_abs_sub_le_of_cell (G : ℝ → ℝ) (c u v a b : ℝ) (huv : u < v)
    (hG : ∀ t, u ≤ t → t < v → G t = c) (hbd : ∀ t, |c - G t| ≤ 1)
    (hint : ∀ x y : ℝ, IntervalIntegrable (fun t => |c - G t|) volume x y) :
    ∫ t in a..b, |c - G t| ≤ |a - u| + |b - v| := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ v := by
    rw [MeasureTheory.ae_iff]; simp
  have hmid : ∫ t in u..v, |c - G t| = 0 := by
    have hcongr : ∫ t in u..v, |c - G t| = ∫ _ in u..v, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with t ht hmem
      rw [Set.uIoc_of_le huv.le] at hmem
      show |c - G t| = 0
      rw [hG t hmem.1.le (lt_of_le_of_ne hmem.2 ht), sub_self, abs_zero]
    rw [hcongr, intervalIntegral.integral_const, smul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a u) (hint u b),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u v) (hint v b), hmid, zero_add]
  have h1 := integral_abs_sub_le_length G c a u hbd
  have h2 := integral_abs_sub_le_length G c v b hbd
  rw [abs_sub_comm v b] at h2
  linarith

/-- Splitting `|F - G|` through the constant `c`: the triangle inequality under the integral. -/
theorem integral_abs_sub_le_add (F G : ℝ → ℝ) (c a b : ℝ) (hab : a ≤ b)
    (hF : IntervalIntegrable (fun t => |F t - c|) volume a b)
    (hG : IntervalIntegrable (fun t => |c - G t|) volume a b)
    (hFG : IntervalIntegrable (fun t => |F t - G t|) volume a b) :
    ∫ t in a..b, |F t - G t| ≤ (∫ t in a..b, |F t - c|) + ∫ t in a..b, |c - G t| := by
  exact (intervalIntegral.integral_mono_on hab hFG (hF.add hG)
    fun t _ => abs_sub_le (F t) c (G t)).trans_eq (intervalIntegral.integral_add hF hG)

/-- Offset bound: if `|c' - c| ≤ e` then `∫_a^b |c' - G| ≤ e (b - a) + ∫_a^b |c - G|`. -/
private theorem integral_abs_sub_le_offset (G : ℝ → ℝ) (c c' e a b : ℝ) (hab : a ≤ b)
    (he : |c' - c| ≤ e) (hint' : IntervalIntegrable (fun t => |c' - G t|) volume a b)
    (hint : IntervalIntegrable (fun t => |c - G t|) volume a b) :
    ∫ t in a..b, |c' - G t| ≤ e * (b - a) + ∫ t in a..b, |c - G t| := by
  have hpt : ∀ t ∈ Set.Icc a b, |c' - G t| ≤ e + |c - G t| := fun t _ => by
    have := abs_sub_le c' c (G t)
    linarith
  calc ∫ t in a..b, |c' - G t| ≤ ∫ t in a..b, (e + |c - G t|) :=
        intervalIntegral.integral_mono_on hab hint' (intervalIntegrable_const.add hint) hpt
    _ = e * (b - a) + ∫ t in a..b, |c - G t| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hint,
          intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Per-arc distance integral: the arc identity `hl1` in terms of the distance of `F` to the
arc's left endpoint (falling arc) or right endpoint (rising arc). -/
theorem arc_dist_integral (F : ℝ → ℝ) (a b d : ℝ) (fl : Bool)
    (hl1 : ∫ t in a..b, |energyV F t - (if fl then -(t - a) else b - t)| =
      ((b - a) ^ 2 - d ^ 2) / 2) :
    ∫ t in a..b, |F t - (if fl then a else b)| = ((b - a) ^ 2 - d ^ 2) / 2 := by
  rw [← hl1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  cases fl
  · simp only [energyV, Bool.false_eq_true, ↓reduceIte]
    congr 1; ring
  · simp only [energyV, ↓reduceIte]
    congr 1; ring

/-- Numerical consequences of `δ ≤ (2h)⁵ / 100000` for `0 < h ≤ 1/2`. -/
theorem arc_tolerance_bounds (h δ : ℝ) (hh : 0 < h) (hh1 : h ≤ 1 / 2) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 100000 * (2 * h) ^ 5) :
    9600 * δ ^ 2 ≤ h ^ 5 ∧ 170 * δ ≤ h ^ 2 ∧ 30 * δ < h ^ 3 ∧ 45 * δ ≤ h := by
  have hδ' : δ ≤ 32 / 100000 * h ^ 5 := by
    have e : (2 * h) ^ 5 = 32 * h ^ 5 := by ring
    rw [e] at hδ; linarith
  have hh1' : h ≤ 1 := by linarith
  have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
  have h2nn : 0 ≤ h ^ 2 := by positivity
  have h3 : 0 < h ^ 3 := by positivity
  have h4 : h ^ 4 ≤ 1 := pow_le_one₀ hh.le hh1'
  have h3le : h ^ 3 ≤ 1 := pow_le_one₀ hh.le hh1'
  have h5 : 0 ≤ h ^ 5 := by positivity
  have h5le : h ^ 5 ≤ 1 := pow_le_one₀ hh.le hh1'
  have hd2 : δ ^ 2 ≤ (32 / 100000 * h ^ 5) ^ 2 := pow_le_pow_left₀ hδ0.le hδ' 2
  have hsq : (32 / 100000 * h ^ 5) ^ 2 = (32 / 100000) ^ 2 * (h ^ 5 * h ^ 5) := by ring
  have hprod : h ^ 5 * h ^ 5 ≤ h ^ 5 := mul_le_of_le_one_right h5 h5le
  have p1 : h ^ 2 * h ^ 3 ≤ h ^ 2 := by
    have := mul_le_mul_of_nonneg_left h3le h2nn; linarith
  have p2 : h ^ 3 * h ^ 2 ≤ h ^ 3 / 4 := by
    have := mul_le_mul_of_nonneg_left hh2 h3.le; linarith
  have p3 : h * h ^ 4 ≤ h := by
    have := mul_le_mul_of_nonneg_left h4 hh.le; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · linarith
  · linarith

/-- The two level estimates of a long arc, from the squared per-arc energy bounds. -/
private theorem arc_height_sub_le (h δ X Y : ℝ) (hh : 0 < h) (hX : h * X ^ 2 ≤ 2 * δ ^ 2)
    (hY : h * Y ^ 2 ≤ 90 * δ ^ 2) (hδ : 9600 * δ ^ 2 ≤ h ^ 5) :
    |X + Y / 6| ≤ h ^ 2 / 20 ∧ |X - Y / 3| ≤ h ^ 2 / 20 := by
  have hδsq := sq_nonneg δ
  have hZ : ∀ Z : ℝ, h * Z ^ 2 ≤ 24 * δ ^ 2 → |Z| ≤ h ^ 2 / 20 := by
    intro Z hZ
    have e : h * (h ^ 2 / 20) ^ 2 = h ^ 5 / 400 := by ring
    have h1 : h * Z ^ 2 ≤ h * (h ^ 2 / 20) ^ 2 := by linarith
    exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h1 hh) (by positivity)
  constructor
  · apply hZ
    have e1 : 2 * (h * X ^ 2) + h * Y ^ 2 / 18 - h * (X + Y / 6) ^ 2 = h * (X - Y / 6) ^ 2 := by
      ring
    have := mul_nonneg hh.le (sq_nonneg (X - Y / 6))
    linarith
  · apply hZ
    have e2 : 2 * (h * X ^ 2) + 2 * (h * Y ^ 2) / 9 - h * (X - Y / 3) ^ 2 =
        h * (X + Y / 3) ^ 2 := by ring
    have := mul_nonneg hh.le (sq_nonneg (X + Y / 3))
    linarith

/-- A long arc (`h / 2 ≤ d`): its top value `H` is within `h² / 20` of `h² / 6`, and its bottom
value `H - d² / 2` is within `h² / 20` of `-h² / 3`. -/
private theorem long_arc_levels (h δ d H : ℝ) (hh : 0 < h) (hd : h / 2 ≤ d)
    (hX : d * (H - d ^ 2 / 6) ^ 2 ≤ δ ^ 2) (hY : d * ((d ^ 2 - h ^ 2) ^ 2 / 45) ≤ δ ^ 2)
    (hδ : 9600 * δ ^ 2 ≤ h ^ 5) :
    |H - h ^ 2 / 6| ≤ h ^ 2 / 20 ∧ |H - d ^ 2 / 2 + h ^ 2 / 3| ≤ h ^ 2 / 20 := by
  have hhd : h ≤ 2 * d := by linarith
  have hX' : h * (H - d ^ 2 / 6) ^ 2 ≤ 2 * δ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hhd (sq_nonneg (H - d ^ 2 / 6))
    have h2 : 2 * d * (H - d ^ 2 / 6) ^ 2 = 2 * (d * (H - d ^ 2 / 6) ^ 2) := by ring
    linarith
  have hY' : h * (d ^ 2 - h ^ 2) ^ 2 ≤ 90 * δ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hhd (sq_nonneg (d ^ 2 - h ^ 2))
    have h2 : d * (d ^ 2 - h ^ 2) ^ 2 = 45 * (d * ((d ^ 2 - h ^ 2) ^ 2 / 45)) := by ring
    linarith
  have key := arc_height_sub_le h δ (H - d ^ 2 / 6) (d ^ 2 - h ^ 2) hh hX' hY' hδ
  have e1 : H - h ^ 2 / 6 = (H - d ^ 2 / 6) + (d ^ 2 - h ^ 2) / 6 := by ring
  have e2 : H - d ^ 2 / 2 + h ^ 2 / 3 = (H - d ^ 2 / 6) - (d ^ 2 - h ^ 2) / 3 := by ring
  rw [e1, e2]
  exact key

/-- Parity step at a long arc: it is falling exactly when the number `q` of long arcs before it
is even, since the level of `u` is `h² / 6` on even counts and `-h² / 3` on odd counts. -/
private theorem long_arc_parity (h x y H e : ℝ) (fl : Bool) (q : ℕ) (hh : 0 < h)
    (hfl : (fl = true → x = H ∧ y = H - e / 2) ∧ (fl = false → x = H - e / 2 ∧ y = H))
    (htop : |H - h ^ 2 / 6| ≤ h ^ 2 / 20) (hbot : |H - e / 2 + h ^ 2 / 3| ≤ h ^ 2 / 20)
    (hx : |x - if q % 2 = 0 then h ^ 2 / 6 else h ^ 2 / 6 - h ^ 2 / 2| ≤ h ^ 2 / 10) :
    fl = true ↔ q % 2 = 0 := by
  have hhp : 0 < h ^ 2 := by positivity
  by_cases hq : q % 2 = 0
  · have hx' : |x - h ^ 2 / 6| ≤ h ^ 2 / 10 := by simpa [hq] using hx
    have hfl' : fl = true := by
      by_contra hne
      have hf : fl = false := by simpa using hne
      obtain ⟨hx1, -⟩ := hfl.2 hf
      rw [hx1] at hx'
      have h1 := abs_le.1 hx'
      have h2 := abs_le.1 hbot
      linarith [h1.1, h1.2, h2.1, h2.2]
    exact ⟨fun _ => hq, fun _ => hfl'⟩
  · have hx' : |x - (h ^ 2 / 6 - h ^ 2 / 2)| ≤ h ^ 2 / 10 := by simpa [hq] using hx
    have hfl' : fl = false := by
      by_contra hne
      have ht : fl = true := by simpa using hne
      obtain ⟨hx1, -⟩ := hfl.1 ht
      rw [hx1] at hx'
      have h1 := abs_le.1 hx'
      have h2 := abs_le.1 htop
      linarith [h1.1, h1.2, h2.1, h2.2]
    simp [hfl', hq]

/-- After a long arc the top/bottom value sits at the level of the new count parity. -/
private theorem long_arc_next (h x y H e : ℝ) (fl : Bool) (q : ℕ)
    (hfl : (fl = true → x = H ∧ y = H - e / 2) ∧ (fl = false → x = H - e / 2 ∧ y = H))
    (htop : |H - h ^ 2 / 6| ≤ h ^ 2 / 20) (hbot : |H - e / 2 + h ^ 2 / 3| ≤ h ^ 2 / 20)
    (hpar : fl = true ↔ q % 2 = 0) :
    |y - if (q + 1) % 2 = 0 then h ^ 2 / 6 else h ^ 2 / 6 - h ^ 2 / 2| ≤ h ^ 2 / 20 := by
  by_cases hq : q % 2 = 0
  · obtain ⟨-, hy⟩ := hfl.1 (hpar.2 hq)
    have hq1 : ¬ ((q + 1) % 2 = 0) := by omega
    simp only [hq1, ↓reduceIte]
    have e' : y - (h ^ 2 / 6 - h ^ 2 / 2) = H - e / 2 + h ^ 2 / 3 := by rw [hy]; ring
    rw [e']
    exact hbot
  · have hf : fl = false := by
      by_contra hne
      exact hq (hpar.1 (by simpa using hne))
    obtain ⟨-, hy⟩ := hfl.2 hf
    have hq1 : (q + 1) % 2 = 0 := by omega
    simp only [hq1, ↓reduceIte]
    rw [hy]
    exact htop

/-- Prefix invariant of the energy primitive: after the first `m` arcs, `u` stays within
`h² / 20 + (short-arc defect)` of the level prescribed by the parity of the number of long arcs. -/
private theorem energy_invariant (K : ℕ) (h : ℝ) (hh : 0 < h) (dd HH U : ℕ → ℝ)
    (fal : ℕ → Bool)
    (hU : ∀ n < K, (fal n = true → U n = HH n ∧ U (n + 1) = HH n - dd n ^ 2 / 2) ∧
      (fal n = false → U n = HH n - dd n ^ 2 / 2 ∧ U (n + 1) = HH n))
    (htop : ∀ n < K, h / 2 ≤ dd n → |HH n - h ^ 2 / 6| ≤ h ^ 2 / 20)
    (hbot : ∀ n < K, h / 2 ≤ dd n → |HH n - dd n ^ 2 / 2 + h ^ 2 / 3| ≤ h ^ 2 / 20)
    (hsig : ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then 0 else dd j ^ 2 / 2) ≤ h ^ 2 / 20)
    (hU0 : U 0 = h ^ 2 / 6) :
    ∀ m ≤ K, |U m - if (∑ j ∈ Finset.range m, if h / 2 ≤ dd j then 1 else 0) % 2 = 0
        then h ^ 2 / 6 else h ^ 2 / 6 - h ^ 2 / 2| ≤
      h ^ 2 / 20 + ∑ j ∈ Finset.range m, (if h / 2 ≤ dd j then 0 else dd j ^ 2 / 2) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod, ↓reduceIte, hU0, sub_self,
      abs_zero, add_zero]
    positivity
  | succ m ih =>
    intro hm
    have hmK : m < K := by omega
    have ihm := ih (by omega)
    have hσnn : 0 ≤ ∑ j ∈ Finset.range m, (if h / 2 ≤ dd j then (0 : ℝ) else dd j ^ 2 / 2) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hσle : ∑ j ∈ Finset.range m, (if h / 2 ≤ dd j then (0 : ℝ) else dd j ^ 2 / 2) ≤
        h ^ 2 / 20 := by
      refine le_trans ?_ hsig
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) ?_
      intro j _ _
      split_ifs <;> positivity
    simp only [Finset.sum_range_succ]
    by_cases hL : h / 2 ≤ dd m
    · simp only [hL, ↓reduceIte, add_zero]
      have hpar := long_arc_parity h (U m) (U (m + 1)) (HH m) (dd m ^ 2) (fal m)
        (∑ j ∈ Finset.range m, if h / 2 ≤ dd j then 1 else 0) hh (hU m hmK)
        (htop m hmK hL) (hbot m hmK hL) (le_trans ihm (by linarith))
      have hnext := long_arc_next h (U m) (U (m + 1)) (HH m) (dd m ^ 2) (fal m)
        (∑ j ∈ Finset.range m, if h / 2 ≤ dd j then 1 else 0) (hU m hmK)
        (htop m hmK hL) (hbot m hmK hL) hpar
      exact le_trans hnext (by linarith)
    · simp only [hL, ↓reduceIte, add_zero]
      have hdiff : |U (m + 1) - U m| ≤ dd m ^ 2 / 2 := by
        have hsq := sq_nonneg (dd m)
        cases hf : fal m
        · obtain ⟨e1, e2⟩ := (hU m hmK).2 hf
          rw [abs_le]; constructor <;> linarith
        · obtain ⟨e1, e2⟩ := (hU m hmK).1 hf
          rw [abs_le]; constructor <;> linarith
      set lev : ℝ := if (∑ j ∈ Finset.range m, if h / 2 ≤ dd j then 1 else 0) % 2 = 0
        then h ^ 2 / 6 else h ^ 2 / 6 - h ^ 2 / 2 with hlev
      have htri := abs_sub_le (U (m + 1)) (U m) lev
      linarith [ihm]

/-- Global arc bounds with `E = δ²`: the length defect, the short-arc distances and the number of
long arcs, from `arc_length_error_le`. -/
theorem arc_defect_bound (K : ℕ) (h δ : ℝ) (dd l : ℕ → ℝ) (hh : 0 < h)
    (hd0 : ∀ j ∈ Finset.range K, 0 ≤ dd j) (hdl : ∀ j ∈ Finset.range K, dd j ≤ l j)
    (hl : ∑ j ∈ Finset.range K, l j = 1)
    (hlow : ∑ j ∈ Finset.range K,
      (dd j * (dd j ^ 2 - h ^ 2) ^ 2 / 45 + h ^ 4 / 45 * (l j - dd j)) ≤ δ ^ 2) :
    ∑ j ∈ Finset.range K, (l j - dd j) ≤ 45 * δ ^ 2 / h ^ 4 ∧
    ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |l j - h| else l j) ≤
      125 * δ ^ 2 / h ^ 4 + √(180 * δ ^ 2) / h ^ 2 ∧
    (((Finset.range K).filter (fun j => h / 2 ≤ dd j)).card : ℝ) ≤ 2 / h ∧
    ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then (0 : ℝ) else dd j ^ 2 / 2) ≤
      20 * δ ^ 2 / h ^ 3 := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ :=
    arc_length_error_le (Finset.range K) h (δ ^ 2) hh dd l hd0 hdl hl hlow
  have hterm : ∀ j ∈ Finset.range K, (if h / 2 ≤ dd j then |l j - h| else l j) ≤
      (l j - dd j) + (if h / 2 ≤ dd j then |dd j - h| else dd j) := by
    intro j hj
    have hjl := hdl j hj
    split_ifs with hP
    · have h1 := abs_sub_le (l j) (dd j) h
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ l j - dd j)] at h1
      linarith
    · linarith
  have hD := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hD
  have hs1 : ∑ x ∈ Finset.range K, (if h / 2 ≤ dd x then |dd x - h| else dd x) =
      ∑ x ∈ (Finset.range K).filter (fun j => h / 2 ≤ dd j), |dd x - h| +
        ∑ x ∈ (Finset.range K).filter (fun j => ¬ (h / 2 ≤ dd j)), dd x :=
    Finset.sum_ite _ _
  have hs2 : ∑ x ∈ Finset.range K, (if h / 2 ≤ dd x then (0 : ℝ) else dd x ^ 2 / 2) =
      (∑ x ∈ (Finset.range K).filter (fun j => ¬ (h / 2 ≤ dd j)), dd x ^ 2) / 2 := by
    rw [Finset.sum_div, Finset.sum_ite]
    simp
  refine ⟨b1, ?_, b4, ?_⟩
  · refine hD.trans ?_
    rw [hs1]
    calc _ ≤ 45 * δ ^ 2 / h ^ 4 + (√(180 * δ ^ 2) / h ^ 2 + 80 * δ ^ 2 / h ^ 4) :=
          add_le_add b1 (add_le_add b6 b2)
      _ = 125 * δ ^ 2 / h ^ 4 + √(180 * δ ^ 2) / h ^ 2 := by ring
  · rw [hs2]
    calc _ ≤ 40 * δ ^ 2 / h ^ 3 / 2 := by gcongr
      _ = 20 * δ ^ 2 / h ^ 3 := by ring

/-- Prefix positions: `A m` equals `h` times the number of long arcs before `m`, up to the
total defect `∑_j (if long then |l_j - h| else l_j)`. -/
theorem prefix_position (K : ℕ) (h : ℝ) (A dd : ℕ → ℝ) (hA0 : A 0 = 0)
    (hlen : ∀ j < K, 0 ≤ A (j + 1) - A j) (m : ℕ) (hm : m ≤ K) :
    |A m - h * ((∑ j ∈ Finset.range m, if h / 2 ≤ dd j then 1 else 0 : ℕ) : ℝ)| ≤
      ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |A (j + 1) - A j - h| else A (j + 1) - A j) := by
  have hA : A m = ∑ j ∈ Finset.range m, (A (j + 1) - A j) := by
    rw [Finset.sum_range_sub A m, hA0, sub_zero]
  have hcnt : ((∑ j ∈ Finset.range m, if h / 2 ≤ dd j then 1 else 0 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range m, (if h / 2 ≤ dd j then (1 : ℝ) else 0) := by
    push_cast; rfl
  have hterm : ∀ j, A (j + 1) - A j - h * (if h / 2 ≤ dd j then (1 : ℝ) else 0) =
      if h / 2 ≤ dd j then A (j + 1) - A j - h else A (j + 1) - A j := by
    intro j; split_ifs <;> ring
  rw [hcnt, hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  calc |∑ j ∈ Finset.range m, (if h / 2 ≤ dd j then A (j + 1) - A j - h else A (j + 1) - A j)|
      ≤ ∑ j ∈ Finset.range m,
          |if h / 2 ≤ dd j then A (j + 1) - A j - h else A (j + 1) - A j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m,
          (if h / 2 ≤ dd j then |A (j + 1) - A j - h| else A (j + 1) - A j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjK : j < K := lt_of_lt_of_le (Finset.mem_range.1 hj) hm
        split_ifs
        · exact le_refl _
        · exact (abs_of_nonneg (hlen j hjK)).le
    _ ≤ ∑ j ∈ Finset.range K,
          (if h / 2 ≤ dd j then |A (j + 1) - A j - h| else A (j + 1) - A j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hm) ?_
        intro j hj _
        have hjK : j < K := Finset.mem_range.1 hj
        split_ifs
        · exact abs_nonneg _
        · exact hlen j hjK

/-- Counting the long arcs: an even count `q` with `|1 - q h| ≤ D < h / 2` equals `2 k`, when
`|1 / (2h) - k| < 1 / 4`. -/
private theorem count_eq_two_mul (k q : ℕ) (h D : ℝ) (hh : 0 < h)
    (hk : |1 / (2 * h) - (k : ℝ)| < 1 / 4) (hq2 : q % 2 = 0)
    (hD : |1 - (q : ℝ) * h| ≤ D) (hDh : D < h / 2) : q = 2 * k := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := ⟨q / 2, by omega⟩
  push_cast at hD
  have e : 1 / (2 * h) - (m : ℝ) = (1 - 2 * (m : ℝ) * h) / (2 * h) := by
    field_simp
  have h1 : |1 / (2 * h) - (m : ℝ)| < 1 / 4 := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h), div_lt_iff₀ (by positivity)]
    have : |1 - 2 * (m : ℝ) * h| < h / 2 := lt_of_le_of_lt hD hDh
    linarith
  have h2 := abs_lt.1 h1
  have h3 := abs_lt.1 hk
  have hmk1 : (m : ℝ) < (k : ℝ) + 1 := by linarith [h2.1, h2.2, h3.1, h3.2]
  have hmk2 : (k : ℝ) < (m : ℝ) + 1 := by linarith [h2.1, h2.2, h3.1, h3.2]
  have hm1 : m < k + 1 := by exact_mod_cast hmk1
  have hk1 : k < m + 1 := by exact_mod_cast hmk2
  omega

/-- Fractional cell bound: `h r` is within `D` of `r / (2k)` when `|1 - 2k h| ≤ D` and `r ≤ 2k`. -/
private theorem frac_sub_bound (k r : ℕ) (h D : ℝ) (hk : 0 < k) (hr : r ≤ 2 * k)
    (hD : |1 - h * (2 * (k : ℝ))| ≤ D) : |h * (r : ℝ) - (r : ℝ) / (2 * (k : ℝ))| ≤ D := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
  have hr' : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hr
  have e : h * (r : ℝ) - (r : ℝ) / (2 * (k : ℝ)) =
      ((r : ℝ) / (2 * (k : ℝ))) * (h * (2 * (k : ℝ)) - 1) := by
    field_simp
  have hfrac0 : 0 ≤ (r : ℝ) / (2 * (k : ℝ)) := by positivity
  have hfrac1 : (r : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hr'
  rw [e, abs_mul, abs_of_nonneg hfrac0, abs_sub_comm]
  calc (r : ℝ) / (2 * (k : ℝ)) * |1 - h * (2 * (k : ℝ))| ≤ 1 * |1 - h * (2 * (k : ℝ))| :=
        mul_le_mul_of_nonneg_right hfrac1 (abs_nonneg _)
    _ ≤ D := by rw [one_mul]; exact hD

/-- Global structure of the arc decomposition: the number of long arcs is `2k`, a long arc is
falling exactly when the number of long arcs before it is even, and the total defect `D` obeys
`|1 - 2 k h| ≤ D ≤ 15 δ / h²`. -/
theorem arc_structure (K k : ℕ) (h δ : ℝ) (hh : 0 < h) (hh1 : h ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100000 * (2 * h) ^ 5)
    (hk : |1 / (2 * h) - (k : ℝ)| < 1 / 4)
    (A dd HH U : ℕ → ℝ) (fal : ℕ → Bool) (hA0 : A 0 = 0) (hAK : A K = 1)
    (hlen : ∀ j < K, 0 ≤ A (j + 1) - A j) (hdd0 : ∀ j < K, 0 ≤ dd j)
    (hddl : ∀ j < K, dd j ≤ A (j + 1) - A j)
    (hU : ∀ n < K, (fal n = true → U n = HH n ∧ U (n + 1) = HH n - dd n ^ 2 / 2) ∧
      (fal n = false → U n = HH n - dd n ^ 2 / 2 ∧ U (n + 1) = HH n))
    (hU0 : U 0 = h ^ 2 / 6) (hUK : |U K - h ^ 2 / 6| ≤ δ ^ 2)
    (hEn : ∀ n < K, dd n * (HH n - dd n ^ 2 / 6) ^ 2 ≤ δ ^ 2 ∧
      dd n * ((dd n ^ 2 - h ^ 2) ^ 2 / 45) ≤ δ ^ 2)
    (hlow : ∑ j ∈ Finset.range K, (dd j * (dd j ^ 2 - h ^ 2) ^ 2 / 45 +
      h ^ 4 / 45 * (A (j + 1) - A j - dd j)) ≤ δ ^ 2) :
    (∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then 1 else 0)) = 2 * k ∧
    (∀ n < K, h / 2 ≤ dd n →
      (fal n = true ↔ (∑ j ∈ Finset.range n, (if h / 2 ≤ dd j then 1 else 0)) % 2 = 0)) ∧
    |1 - h * (2 * (k : ℝ))| ≤
      ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |A (j + 1) - A j - h| else A (j + 1) - A j) ∧
    ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |A (j + 1) - A j - h| else A (j + 1) - A j) ≤
      15 * δ / h ^ 2 := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := arc_tolerance_bounds h δ hh hh1 hδ0 hδ
  have hsum1 : ∑ j ∈ Finset.range K, (A (j + 1) - A j) = 1 := by
    rw [Finset.sum_range_sub A K, hAK, hA0, sub_zero]
  obtain ⟨-, hD2, -, hσ⟩ := arc_defect_bound K h δ dd (fun j => A (j + 1) - A j) hh
    (fun j hj => hdd0 j (Finset.mem_range.1 hj)) (fun j hj => hddl j (Finset.mem_range.1 hj))
    hsum1 hlow
  have hD2' : ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |A (j + 1) - A j - h|
      else A (j + 1) - A j) ≤ 125 * δ ^ 2 / h ^ 4 + √(180 * δ ^ 2) / h ^ 2 := hD2
  have hσ' : ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then (0 : ℝ) else dd j ^ 2 / 2) ≤
      20 * δ ^ 2 / h ^ 3 := hσ
  have hsqrt : √(180 * δ ^ 2) ≤ 14 * δ := by
    calc √(180 * δ ^ 2) ≤ √((14 * δ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg δ])
      _ = 14 * δ := Real.sqrt_sq (by positivity)
  have hA1 : 125 * δ ^ 2 / h ^ 4 ≤ δ / h ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg hδ0.le (sq_nonneg h))
      (sub_nonneg.2 (show 125 * δ ≤ h ^ 2 by linarith only [hn2, hδ0]))]
  have hDle : ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |A (j + 1) - A j - h|
      else A (j + 1) - A j) ≤ 15 * δ / h ^ 2 := by
    have h1 : √(180 * δ ^ 2) / h ^ 2 ≤ 14 * δ / h ^ 2 := by gcongr
    have h2 : 15 * δ / h ^ 2 = δ / h ^ 2 + 14 * δ / h ^ 2 := by ring
    exact hD2'.trans ((add_le_add hA1 h1).trans_eq h2.symm)
  have hDh : ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then |A (j + 1) - A j - h|
      else A (j + 1) - A j) < h / 2 := by
    refine lt_of_le_of_lt hDle ?_
    rw [div_lt_iff₀ (by positivity)]
    have e : h / 2 * h ^ 2 = h ^ 3 / 2 := by ring
    rw [e]; linarith only [hn3]
  have hsig : ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then (0 : ℝ) else dd j ^ 2 / 2) ≤
      h ^ 2 / 20 := by
    refine le_trans hσ' ?_
    rw [div_le_iff₀ (by positivity)]
    have e : h ^ 2 / 20 * h ^ 3 = h ^ 5 / 20 := by ring
    rw [e]; linarith only [hn1, sq_nonneg δ]
  have htop : ∀ n < K, h / 2 ≤ dd n → |HH n - h ^ 2 / 6| ≤ h ^ 2 / 20 := fun n hn hL =>
    (long_arc_levels h δ (dd n) (HH n) hh hL (hEn n hn).1 (hEn n hn).2 hn1).1
  have hbot : ∀ n < K, h / 2 ≤ dd n → |HH n - dd n ^ 2 / 2 + h ^ 2 / 3| ≤ h ^ 2 / 20 :=
    fun n hn hL => (long_arc_levels h δ (dd n) (HH n) hh hL (hEn n hn).1 (hEn n hn).2 hn1).2
  have hinv := energy_invariant K h hh dd HH U fal hU htop hbot hsig hU0
  have hδsq : δ ^ 2 ≤ h ^ 2 / 100 := by
    have h1 : δ ≤ h / 45 := by linarith only [hn4]
    have h2 : δ ^ 2 ≤ (h / 45) ^ 2 := pow_le_pow_left₀ hδ0.le h1 2
    linarith only [h2, sq_nonneg h]
  have hend : (∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then 1 else 0)) % 2 = 0 := by
    by_contra hodd
    have hK := hinv K le_rfl
    simp only [hodd, ↓reduceIte] at hK
    have h1 := abs_le.1 hK
    have h2 := abs_le.1 hUK
    have h3 : 0 < h ^ 2 := by positivity
    linarith only [h1.2, h2.1, hδsq, h3, hsig]
  have hpos := prefix_position K h A dd hA0 hlen K le_rfl
  rw [hAK] at hpos
  have hq : (∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then 1 else 0)) = 2 * k :=
    count_eq_two_mul k _ h _ hh hk hend (by rw [mul_comm]; exact hpos) hDh
  refine ⟨hq, ?_, ?_, hDle⟩
  · intro n hn hL
    have hn' := hinv n (le_of_lt hn)
    have hσn : ∑ j ∈ Finset.range n, (if h / 2 ≤ dd j then (0 : ℝ) else dd j ^ 2 / 2) ≤
        h ^ 2 / 20 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn.le)
        (fun j _ _ => by split_ifs <;> positivity)).trans hsig
    exact long_arc_parity h (U n) (U (n + 1)) (HH n) (dd n ^ 2) (fal n) _ hh (hU n hn)
      (htop n hn hL) (hbot n hn hL) (le_trans hn' (by linarith only [hσn]))
  · have hpos' := hpos
    rw [hq] at hpos'
    push_cast at hpos'
    exact hpos'

/-- Integrability of the deviation of a monotone function from a constant. -/
theorem ii_abs_sub_const (F : ℝ → ℝ) (hF : Monotone F) (c a b : ℝ) :
    IntervalIntegrable (fun t => |F t - c|) volume a b :=
  (hF.intervalIntegrable.sub intervalIntegrable_const).abs

/-- Integrability of the deviation from a monotone function. -/
theorem ii_abs_const_sub (G : ℝ → ℝ) (hG : Monotone G) (c a b : ℝ) :
    IntervalIntegrable (fun t => |c - G t|) volume a b :=
  (intervalIntegrable_const.sub hG.intervalIntegrable).abs

/-- Integrability of the absolute difference of two monotone functions. -/
theorem ii_abs_sub_sub (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G) (a b : ℝ) :
    IntervalIntegrable (fun t => |F t - G t|) volume a b :=
  (hF.intervalIntegrable.sub hG.intervalIntegrable).abs

/-- A long arc: the integral of `|c' - G|` with `c'` its endpoint (left if falling, right if
rising) is at most `2 D (b - a) + 4 D`, when `G` is the midpoint staircase on the cell
`[r / (2k), (r + 1) / (2k))` matching the arc through the parity of `r`. -/
theorem arc_mismatch_long (G : ℝ → ℝ) (hGm : Monotone G)
    (hG01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1) (k r : ℕ) (h D : ℝ) (fl : Bool) (a b : ℝ)
    (hk : 0 < k) (hr : r < 2 * k) (hab : a ≤ b)
    (hcell : ∀ t, (r : ℝ) / (2 * k) ≤ t → t < ((r : ℝ) + 1) / (2 * k) →
      G t = if r % 2 = 0 then (r : ℝ) / (2 * k) else ((r : ℝ) + 1) / (2 * k))
    (hfl : fl = true ↔ r % 2 = 0) (hD : |1 - h * (2 * (k : ℝ))| ≤ D)
    (hpa : |a - h * (r : ℝ)| ≤ D) (hpb : |b - h * ((r : ℝ) + 1)| ≤ D) :
    ∫ t in a..b, |(if fl then a else b) - G t| ≤ 2 * D * (b - a) + 4 * D := by
  have hr1 : r + 1 ≤ 2 * k := by omega
  have hfr0 := frac_sub_bound k r h D hk hr.le hD
  have hfr1 := frac_sub_bound k (r + 1) h D hk hr1 hD
  rw [Nat.cast_add, Nat.cast_one] at hfr1
  have hA : |a - (r : ℝ) / (2 * k)| ≤ 2 * D := by
    have := abs_sub_le a (h * (r : ℝ)) ((r : ℝ) / (2 * k))
    linarith
  have hB : |b - ((r : ℝ) + 1) / (2 * k)| ≤ 2 * D := by
    have := abs_sub_le b (h * ((r : ℝ) + 1)) (((r : ℝ) + 1) / (2 * k))
    linarith
  have hcn : |(if fl then a else b) - (if r % 2 = 0 then (r : ℝ) / (2 * k)
      else ((r : ℝ) + 1) / (2 * k))| ≤ 2 * D := by
    by_cases hr2 : r % 2 = 0
    · have hf : fl = true := hfl.2 hr2
      simp only [hf, hr2, ↓reduceIte]
      exact hA
    · have hf : fl = false := by
        by_contra hne
        exact hr2 (hfl.1 (by simpa using hne))
      simp only [hf, hr2, ↓reduceIte]
      exact hB
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hu0 : (0 : ℝ) ≤ (r : ℝ) / (2 * k) := by positivity
  have hu1 : (r : ℝ) / (2 * k) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hr.le
  have hv0 : (0 : ℝ) ≤ ((r : ℝ) + 1) / (2 * k) := by positivity
  have hv1 : ((r : ℝ) + 1) / (2 * k) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hr1
  have hbd : ∀ t, |(if r % 2 = 0 then (r : ℝ) / (2 * k) else ((r : ℝ) + 1) / (2 * k)) - G t|
      ≤ 1 := by
    intro t
    have hGt := hG01 t
    rw [abs_le]
    split_ifs <;> exact ⟨by linarith [hGt.1, hGt.2], by linarith [hGt.1, hGt.2]⟩
  have huv : (r : ℝ) / (2 * k) < ((r : ℝ) + 1) / (2 * k) := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]; linarith
  have hmis := integral_abs_sub_le_of_cell G _ _ _ a b huv (fun t h1 h2 => hcell t h1 h2) hbd
    (fun x y => ii_abs_const_sub G hGm _ x y)
  have hoff := integral_abs_sub_le_offset G _ _ (2 * D) a b hab hcn
    (ii_abs_const_sub G hGm _ a b) (ii_abs_const_sub G hGm _ a b)
  linarith

end Percolation
