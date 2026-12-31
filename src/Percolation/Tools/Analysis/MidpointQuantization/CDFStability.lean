/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.ArcStructure

/-!
# Quantitative stability in distribution

Sum the arc errors and combine the resulting integral estimate with integer rounding.
The same positive integer controls both errors.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- The `L¹` estimate summed over the arcs: `∫₀¹ |F - G| ≤ 200 δ / h³`. -/
private theorem arc_L1_sum (K k : ℕ) (h δ : ℝ) (hh : 0 < h) (hh1 : h ≤ 1 / 2) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 100000 * (2 * h) ^ 5) (hk0 : 0 < k)
    (F G : ℝ → ℝ) (hFm : Monotone F) (hGm : Monotone G) (hG01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1)
    (hcell : ∀ r < 2 * k, ∀ t, (r : ℝ) / (2 * k) ≤ t → t < ((r : ℝ) + 1) / (2 * k) →
      G t = if r % 2 = 0 then (r : ℝ) / (2 * k) else ((r : ℝ) + 1) / (2 * k))
    (A dd : ℕ → ℝ) (fal : ℕ → Bool) (hA0 : A 0 = 0) (hAK : A K = 1)
    (hlen : ∀ j < K, 0 ≤ A (j + 1) - A j) (hdd0 : ∀ j < K, 0 ≤ dd j)
    (hddl : ∀ j < K, dd j ≤ A (j + 1) - A j)
    (harc : ∀ n < K, ∫ t in A n..A (n + 1), |F t - (if fal n then A n else A (n + 1))| =
      ((A (n + 1) - A n) ^ 2 - dd n ^ 2) / 2)
    (hlow : ∑ j ∈ Finset.range K, (dd j * (dd j ^ 2 - h ^ 2) ^ 2 / 45 +
      h ^ 4 / 45 * (A (j + 1) - A j - dd j)) ≤ δ ^ 2)
    (D : ℝ) (hDdef : D = ∑ j ∈ Finset.range K,
      (if h / 2 ≤ dd j then |A (j + 1) - A j - h| else A (j + 1) - A j))
    (hS2 : ∀ n < K, h / 2 ≤ dd n →
      (fal n = true ↔ (∑ j ∈ Finset.range n, (if h / 2 ≤ dd j then 1 else 0)) % 2 = 0))
    (hS1 : (∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then 1 else 0)) = 2 * k)
    (hS3 : |1 - h * (2 * (k : ℝ))| ≤ D) (hS4 : D ≤ 15 * δ / h ^ 2) :
    ∫ t in (0 : ℝ)..1, |F t - G t| ≤ 200 * δ / h ^ 3 := by
  obtain ⟨hn1, hn2, hn3, hn4⟩ := arc_tolerance_bounds h δ hh hh1 hδ0 hδ
  have hsum1 : ∑ j ∈ Finset.range K, (A (j + 1) - A j) = 1 := by
    rw [Finset.sum_range_sub A K, hAK, hA0, sub_zero]
  have hA01 : ∀ n ≤ K, 0 ≤ A n ∧ A n ≤ 1 := by
    intro n hn
    have hsum_n : A n = ∑ j ∈ Finset.range n, (A (j + 1) - A j) := by
      rw [Finset.sum_range_sub A n, hA0, sub_zero]
    constructor
    · rw [hsum_n]
      exact Finset.sum_nonneg fun j hj => hlen j (lt_of_lt_of_le (Finset.mem_range.1 hj) hn)
    · rw [hsum_n]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hn)
        fun j hj _ => hlen j (Finset.mem_range.1 hj)).trans_eq hsum1
  obtain ⟨hL1, -, hL3, -⟩ := arc_defect_bound K h δ dd (fun j => A (j + 1) - A j) hh
    (fun j hj => hdd0 j (Finset.mem_range.1 hj)) (fun j hj => hddl j (Finset.mem_range.1 hj))
    hsum1 hlow
  have hL1' : ∑ j ∈ Finset.range K, (A (j + 1) - A j - dd j) ≤ 45 * δ ^ 2 / h ^ 4 := hL1
  have hL3' : (((Finset.range K).filter (fun j => h / 2 ≤ dd j)).card : ℝ) ≤ 2 / h := hL3
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    refine Finset.sum_nonneg fun j hj => ?_
    have := hlen j (Finset.mem_range.1 hj)
    split_ifs
    · exact abs_nonneg _
    · exact this
  have hterm : ∀ n ∈ Finset.range K, ∫ t in A n..A (n + 1), |F t - G t| ≤
      (A (n + 1) - A n - dd n) + (if h / 2 ≤ dd n then 2 * D * (A (n + 1) - A n) + 4 * D
        else A (n + 1) - A n) := by
    intro n hn
    have hnK : n < K := Finset.mem_range.1 hn
    obtain ⟨ha0, ha1⟩ := hA01 n hnK.le
    obtain ⟨hb0, hb1⟩ := hA01 (n + 1) hnK
    have hab : A n ≤ A (n + 1) := sub_nonneg.1 (hlen n hnK)
    have hsplit := integral_abs_sub_le_add F G (if fal n then A n else A (n + 1)) (A n)
      (A (n + 1)) hab (ii_abs_sub_const F hFm _ _ _) (ii_abs_const_sub G hGm _ _ _)
      (ii_abs_sub_sub F G hFm hGm _ _)
    rw [harc n hnK] at hsplit
    have hquad : ((A (n + 1) - A n) ^ 2 - dd n ^ 2) / 2 ≤ A (n + 1) - A n - dd n := by
      have h2 := hddl n hnK
      have hprod := mul_nonneg (sub_nonneg.2 h2)
        (show 0 ≤ 2 - (A (n + 1) - A n) - dd n by linarith only [ha0, hb1, h2])
      have e : (A (n + 1) - A n - dd n) * (2 - (A (n + 1) - A n) - dd n) =
          2 * (A (n + 1) - A n - dd n) - ((A (n + 1) - A n) ^ 2 - dd n ^ 2) := by ring
      linarith only [hprod, e]
    have hQ : ∫ t in A n..A (n + 1), |(if fal n then A n else A (n + 1)) - G t| ≤
        (if h / 2 ≤ dd n then 2 * D * (A (n + 1) - A n) + 4 * D else A (n + 1) - A n) := by
      by_cases hP : h / 2 ≤ dd n
      · simp only [hP, ↓reduceIte]
        have hL := hS2 n hnK hP
        have hsucc : ∑ j ∈ Finset.range (n + 1), (if h / 2 ≤ dd j then 1 else 0) =
            (∑ j ∈ Finset.range n, (if h / 2 ≤ dd j then 1 else 0)) + 1 := by
          rw [Finset.sum_range_succ]
          simp [hP]
        have hle : ∑ j ∈ Finset.range (n + 1), (if h / 2 ≤ dd j then 1 else 0) ≤
            ∑ j ∈ Finset.range K, (if h / 2 ≤ dd j then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt hnK))
        have hr : (∑ j ∈ Finset.range n, (if h / 2 ≤ dd j then 1 else 0)) < 2 * k := by
          omega
        have hpa := prefix_position K h A dd hA0 hlen n hnK.le
        rw [← hDdef] at hpa
        have hpb := prefix_position K h A dd hA0 hlen (n + 1) (Nat.succ_le_of_lt hnK)
        rw [← hDdef, hsucc, Nat.cast_add, Nat.cast_one] at hpb
        exact arc_mismatch_long G hGm hG01 k _ h D (fal n) (A n) (A (n + 1)) hk0 hr hab
          (hcell _ hr) hL hS3 hpa hpb
      · simp only [hP, ↓reduceIte]
        have hbd : ∀ t, |(if fal n then A n else A (n + 1)) - G t| ≤ 1 := by
          intro t
          have hGt := hG01 t
          rw [abs_le]
          split_ifs <;> exact ⟨by linarith only [hGt.1, hGt.2, ha0, ha1, hb0, hb1],
            by linarith only [hGt.1, hGt.2, ha0, ha1, hb0, hb1]⟩
        refine (integral_abs_sub_le_length G _ (A n) (A (n + 1)) hbd).trans (le_of_eq ?_)
        rw [abs_sub_comm, abs_of_nonneg (hlen n hnK)]
    linarith only [hsplit, hquad, hQ]
  have hdec : ∑ n ∈ Finset.range K, ∫ t in A n..A (n + 1), |F t - G t| =
      ∫ t in (0 : ℝ)..1, |F t - G t| := by
    have := intervalIntegral.sum_integral_adjacent_intervals (a := A) (n := K)
      (f := fun t => |F t - G t|) (fun n _ => ii_abs_sub_sub F G hFm hGm _ _)
    rw [hA0, hAK] at this
    exact this
  have hsum_all : ∫ t in (0 : ℝ)..1, |F t - G t| ≤ ∑ n ∈ Finset.range K,
      ((A (n + 1) - A n - dd n) + (if h / 2 ≤ dd n then 2 * D * (A (n + 1) - A n) + 4 * D
        else A (n + 1) - A n)) := by
    rw [← hdec]
    exact Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum_all
  have hg : ∑ n ∈ Finset.range K, (if h / 2 ≤ dd n then 2 * D * (A (n + 1) - A n) + 4 * D
      else A (n + 1) - A n) ≤ 3 * D + 8 * D / h := by
    have e : ∀ n ∈ Finset.range K, (if h / 2 ≤ dd n then 2 * D * (A (n + 1) - A n) + 4 * D
        else A (n + 1) - A n) = 2 * D * (if h / 2 ≤ dd n then A (n + 1) - A n else 0) +
        4 * D * (if h / 2 ≤ dd n then (1 : ℝ) else 0) +
        (if h / 2 ≤ dd n then 0 else A (n + 1) - A n) := fun n _ => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    have hS1' : ∑ n ∈ Finset.range K, (if h / 2 ≤ dd n then A (n + 1) - A n else 0) ≤ 1 := by
      calc _ ≤ ∑ n ∈ Finset.range K, (A (n + 1) - A n) := by
            refine Finset.sum_le_sum fun n hn => ?_
            split_ifs
            · exact le_rfl
            · exact hlen n (Finset.mem_range.1 hn)
        _ = 1 := hsum1
    have hS3' : ∑ n ∈ Finset.range K, (if h / 2 ≤ dd n then (0 : ℝ) else A (n + 1) - A n) ≤ D := by
      rw [hDdef]
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have h2D : 2 * D * (∑ n ∈ Finset.range K, (if h / 2 ≤ dd n then A (n + 1) - A n else 0))
        ≤ 2 * D := by
      have := mul_le_mul_of_nonneg_left hS1' (by linarith only [hD0] : (0 : ℝ) ≤ 2 * D)
      linarith only [this]
    have h4D : 4 * D * (((Finset.range K).filter (fun j => h / 2 ≤ dd j)).card : ℝ)
        ≤ 8 * D / h := by
      have := mul_le_mul_of_nonneg_left hL3' (by linarith only [hD0] : (0 : ℝ) ≤ 4 * D)
      have e8 : 4 * D * (2 / h) = 8 * D / h := by ring
      linarith only [this, e8]
    linarith only [h2D, h4D, hS3']
  have hA2 : 3 * D ≤ 3 * D / h := by
    rw [le_div_iff₀ hh]
    have hp := mul_nonneg hD0 (show (0 : ℝ) ≤ 1 - h by linarith only [hh1])
    have e : 3 * D * h = 3 * D - 3 * (D * (1 - h)) := by ring
    linarith only [hp, e]
  have hA3 : D / h ≤ 15 * δ / h ^ 3 := by
    calc D / h ≤ 15 * δ / h ^ 2 / h := by gcongr
      _ = 15 * δ / h ^ 3 := by ring
  have hA4 : 45 * δ ^ 2 / h ^ 4 ≤ δ / h ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp := mul_nonneg (mul_nonneg hδ0.le (pow_nonneg hh.le 3)) (sub_nonneg.2 hn4)
    have e : δ * h ^ 4 - 45 * δ ^ 2 * h ^ 3 = δ * h ^ 3 * (h - 45 * δ) := by ring
    linarith only [hp, e]
  have hA5 : 0 ≤ δ / h ^ 3 := by positivity
  have hA6 : 200 * δ / h ^ 3 = 200 * (δ / h ^ 3) := by ring
  have hA7 : 8 * D / h = 8 * (D / h) := by ring
  have hA8 : 3 * D / h = 3 * (D / h) := by ring
  have hA9 : 15 * δ / h ^ 3 = 15 * (δ / h ^ 3) := by ring
  have hfin := hsum_all.trans (add_le_add hL1' hg)
  linarith only [hfin, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9]

/-- Endpoint relations of one energy arc: a falling arc has `u(a) = H` and `u(b) = H - d² / 2`,
a rising arc has `u(a) = H - d² / 2` and `u(b) = H`. -/
private theorem energy_arc_relations (F : ℝ → ℝ) (s : ℝ) (i : EnergyArcData F s) :
    (i.falling = true → energyU F s i.a = i.H ∧ energyU F s i.b = i.H - i.d ^ 2 / 2) ∧
    (i.falling = false → energyU F s i.a = i.H - i.d ^ 2 / 2 ∧ energyU F s i.b = i.H) := by
  have hH := i.hH
  have hlow := i.hlow
  constructor
  · intro hf
    simp only [hf] at hH hlow
    simp only [↓reduceIte] at hH hlow
    exact ⟨hH.symm, hlow⟩
  · intro hf
    simp only [hf] at hH hlow
    exact ⟨hlow, hH.symm⟩

/-- The arc decomposition of `harcs`, rewritten with `ℕ`-indexed data, gives the `L¹` bound. -/
private theorem arcs_L1_bound (S : Finset ℝ) (w : ℝ → ℝ) (hS : ∀ a ∈ S, a ∈ Icc (0 : ℝ) 1)
    (hw : ∀ a ∈ S, 0 ≤ w a) (hsum : ∑ a ∈ S, w a = 1) (s : ℝ) (hs1 : s ≤ 1) (hs0 : 0 < s)
    (δ : ℝ) (hδ0 : 0 < δ)
    (hδs : δ ≤ 1 / 100000 * s ^ 5) (hE : midpointEnergy (discreteCDF S w) s ≤ δ ^ 2)
    (hX : |∑ a ∈ S, w a * a - 1 / 2| ≤ δ ^ 2) (k : ℕ) (hk : |1 / s - (k : ℝ)| < 1 / 4)
    (K : ℕ) (hK : 0 < K) (arcs : Fin K → EnergyArcData (discreteCDF S w) s)
    (ha0 : (arcs ⟨0, hK⟩).a = 0) (hbK : (arcs ⟨K - 1, Nat.sub_lt hK one_pos⟩).b = 1)
    (hcont : ∀ (i : Fin K) (hi : i.val + 1 < K), (arcs i).b = (arcs ⟨i.val + 1, hi⟩).a)
    (hEq : midpointEnergy (discreteCDF S w) s = ∑ i : Fin K, ∫ t in (arcs i).a..(arcs i).b,
      (energyU (discreteCDF S w) s t ^ 2 - 2 * (s / 2) ^ 2 / 15 *
        energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45)) :
    ∫ t in (0 : ℝ)..1, |discreteCDF S w t - midpointCDF k t| ≤ 200 * δ / (s / 2) ^ 3 := by
  have hk0 : 0 < k := by
    have h1 : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith only [hs1]
    have h2 := (abs_lt.1 hk).2
    have h3 : (0 : ℝ) < k := by linarith only [h1, h2]
    exact_mod_cast h3
  have hh : 0 < s / 2 := by positivity
  have hh1 : s / 2 ≤ 1 / 2 := by linarith only [hs1]
  have hδ' : δ ≤ 1 / 100000 * (2 * (s / 2)) ^ 5 := by
    rw [show 2 * (s / 2) = s by ring]; exact hδs
  have hk' : |1 / (2 * (s / 2)) - (k : ℝ)| < 1 / 4 := by
    rw [show 2 * (s / 2) = s by ring]; exact hk
  obtain ⟨A, hAa, hAK⟩ : ∃ A : ℕ → ℝ, (∀ n (hn : n < K), A n = (arcs ⟨n, hn⟩).a) ∧ A K = 1 :=
    ⟨fun n => if hn : n < K then (arcs ⟨n, hn⟩).a else 1, fun n hn => by simp [hn],
      by simp⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → ℝ, ∀ n (hn : n < K), dd n = (arcs ⟨n, hn⟩).d :=
    ⟨fun n => if hn : n < K then (arcs ⟨n, hn⟩).d else 0, fun n hn => by simp [hn]⟩
  obtain ⟨fal, hfal⟩ : ∃ fal : ℕ → Bool, ∀ n (hn : n < K), fal n = (arcs ⟨n, hn⟩).falling :=
    ⟨fun n => if hn : n < K then (arcs ⟨n, hn⟩).falling else false, fun n hn => by simp [hn]⟩
  obtain ⟨HH, hHH⟩ : ∃ HH : ℕ → ℝ, ∀ n (hn : n < K), HH n = (arcs ⟨n, hn⟩).H :=
    ⟨fun n => if hn : n < K then (arcs ⟨n, hn⟩).H else 0, fun n hn => by simp [hn]⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, ∀ n, U n = energyU (discreteCDF S w) s (A n) :=
    ⟨_, fun n => rfl⟩
  have hA0 : A 0 = 0 := by rw [hAa 0 hK]; exact ha0
  have hAb : ∀ n (hn : n < K), A (n + 1) = (arcs ⟨n, hn⟩).b := by
    intro n hn
    by_cases h1 : n + 1 < K
    · rw [hAa (n + 1) h1]; exact (hcont ⟨n, hn⟩ h1).symm
    · have hn' : (⟨n, hn⟩ : Fin K) = ⟨K - 1, Nat.sub_lt hK one_pos⟩ :=
        Fin.ext (by change n = K - 1; omega)
      rw [show n + 1 = K by omega, hAK, hn', hbK]
  have hlen : ∀ j < K, 0 ≤ A (j + 1) - A j := fun j hj => by
    rw [hAb j hj, hAa j hj]; linarith only [(arcs ⟨j, hj⟩).valid.hab]
  have hdd0 : ∀ j < K, 0 ≤ dd j := fun j hj => by
    rw [hdd j hj]; exact (arcs ⟨j, hj⟩).valid.hd0
  have hddl : ∀ j < K, dd j ≤ A (j + 1) - A j := fun j hj => by
    rw [hdd j hj, hAb j hj, hAa j hj]; exact (arcs ⟨j, hj⟩).valid.hdl
  have harc : ∀ n < K, ∫ t in A n..A (n + 1),
      |discreteCDF S w t - (if fal n then A n else A (n + 1))| =
        ((A (n + 1) - A n) ^ 2 - dd n ^ 2) / 2 := fun n hn => by
    rw [hAa n hn, hAb n hn, hfal n hn, hdd n hn]
    exact arc_dist_integral _ _ _ _ _ (arcs ⟨n, hn⟩).valid.hl1
  have hUrel : ∀ n < K, (fal n = true → U n = HH n ∧ U (n + 1) = HH n - dd n ^ 2 / 2) ∧
      (fal n = false → U n = HH n - dd n ^ 2 / 2 ∧ U (n + 1) = HH n) := fun n hn => by
    rw [hU n, hU (n + 1), hAa n hn, hAb n hn, hHH n hn, hdd n hn, hfal n hn]
    exact energy_arc_relations (discreteCDF S w) s (arcs ⟨n, hn⟩)
  have hU0 : U 0 = (s / 2) ^ 2 / 6 := by
    rw [hU 0, hA0]; exact energyU_zero_val _ _
  have hUK' : |energyU (discreteCDF S w) s 1 - (s / 2) ^ 2 / 6| ≤ δ ^ 2 := by
    have e := energyU_one_sub_zero S w hS hw hsum s
    rw [energyU_zero_val] at e
    have e2 : energyU (discreteCDF S w) s 1 - (s / 2) ^ 2 / 6 =
        -(∑ a ∈ S, w a * a - 1 / 2) := by linarith only [e]
    rw [e2, abs_neg]
    exact hX
  have hUK : |U K - (s / 2) ^ 2 / 6| ≤ δ ^ 2 := by
    rw [hU K, hAK]; exact hUK'
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, ∀ n, Z n = dd n * (HH n - dd n ^ 2 / 6) ^ 2 +
      (dd n * ((dd n ^ 2 - (s / 2) ^ 2) ^ 2 / 45) + (s / 2) ^ 4 / 45 * (A (n + 1) - A n - dd n)) :=
    ⟨_, fun n => rfl⟩
  have hZarc : ∀ i : Fin K, Z i = (arcs i).d * (((arcs i).H - (arcs i).d ^ 2 / 6) ^ 2 +
      ((arcs i).d ^ 2 - (s / 2) ^ 2) ^ 2 / 45) +
        (s / 2) ^ 4 / 45 * ((arcs i).b - (arcs i).a - (arcs i).d) := by
    intro i
    rw [hZ, hdd i.val i.isLt, hHH i.val i.isLt, hAb i.val i.isLt, hAa i.val i.isLt]
    ring
  have hsumZ : ∑ n ∈ Finset.range K, Z n ≤ δ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range Z K]
    calc ∑ i : Fin K, Z i ≤ ∑ i : Fin K, ∫ t in (arcs i).a..(arcs i).b,
          (energyU (discreteCDF S w) s t ^ 2 - 2 * (s / 2) ^ 2 / 15 *
            energyV (discreteCDF S w) t ^ 2 + (s / 2) ^ 4 / 45) :=
          Finset.sum_le_sum fun i _ => by rw [hZarc i]; exact (arcs i).henergy
      _ = midpointEnergy (discreteCDF S w) s := hEq.symm
      _ ≤ δ ^ 2 := hE
  have hZnn : ∀ j < K, 0 ≤ Z j := fun j hj => by
    rw [hZ]
    have n1 : 0 ≤ dd j * (HH j - dd j ^ 2 / 6) ^ 2 := mul_nonneg (hdd0 j hj) (sq_nonneg _)
    have n2 : 0 ≤ dd j * ((dd j ^ 2 - (s / 2) ^ 2) ^ 2 / 45) :=
      mul_nonneg (hdd0 j hj) (div_nonneg (sq_nonneg _) (by norm_num))
    have n3 : 0 ≤ (s / 2) ^ 4 / 45 * (A (j + 1) - A j - dd j) :=
      mul_nonneg (div_nonneg (by positivity) (by norm_num)) (sub_nonneg.2 (hddl j hj))
    linarith only [n1, n2, n3]
  have hEn : ∀ n < K, dd n * (HH n - dd n ^ 2 / 6) ^ 2 ≤ δ ^ 2 ∧
      dd n * ((dd n ^ 2 - (s / 2) ^ 2) ^ 2 / 45) ≤ δ ^ 2 := fun n hn => by
    have hs := (Finset.single_le_sum (f := Z) (fun j hj => hZnn j (Finset.mem_range.1 hj))
      (Finset.mem_range.2 hn)).trans hsumZ
    rw [hZ] at hs
    have n1 : 0 ≤ dd n * (HH n - dd n ^ 2 / 6) ^ 2 := mul_nonneg (hdd0 n hn) (sq_nonneg _)
    have n2 : 0 ≤ dd n * ((dd n ^ 2 - (s / 2) ^ 2) ^ 2 / 45) :=
      mul_nonneg (hdd0 n hn) (div_nonneg (sq_nonneg _) (by norm_num))
    have n3 : 0 ≤ (s / 2) ^ 4 / 45 * (A (n + 1) - A n - dd n) :=
      mul_nonneg (div_nonneg (by positivity) (by norm_num)) (sub_nonneg.2 (hddl n hn))
    exact ⟨by linarith only [hs, n2, n3], by linarith only [hs, n1, n3]⟩
  have hlow : ∑ j ∈ Finset.range K, (dd j * (dd j ^ 2 - (s / 2) ^ 2) ^ 2 / 45 +
      (s / 2) ^ 4 / 45 * (A (j + 1) - A j - dd j)) ≤ δ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) hsumZ
    rw [hZ]
    have n1 : 0 ≤ dd j * (HH j - dd j ^ 2 / 6) ^ 2 :=
      mul_nonneg (hdd0 j (Finset.mem_range.1 hj)) (sq_nonneg _)
    linarith only [n1]
  obtain ⟨hS1, hS2, hS3, hS4⟩ := arc_structure K k (s / 2) δ hh hh1 hδ0 hδ' hk' A dd HH U fal
    hA0 hAK hlen hdd0 hddl (fun n hn => hUrel n hn) hU0 hUK hEn hlow
  exact arc_L1_sum K k (s / 2) δ hh hh1 hδ0 hδ' hk0 (discreteCDF S w) (midpointCDF k)
    (discreteCDF_monotone_of_nonneg S w hw) (midpointCDF_monotone k)
    (fun t => midpointCDF_mem_Icc k hk0 t)
    (fun r hr t h1 h2 => midpointCDF_on_cell k hk0 r hr t h1 h2)
    A dd fal hA0 hAK hlen hdd0 hddl harc hlow _ rfl hS2 hS1 hS3 hS4

/-- `L¹` arc-matching bound between a discrete CDF with small midpoint energy and the midpoint CDF
of the nearest integer `k`. -/
private theorem l1_part_of_arcs :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ ∀ (S : Finset ℝ) (w : ℝ → ℝ),
      (∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) → (∀ a ∈ S, 0 ≤ w a) → ∑ a ∈ S, w a = 1 →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ c₁ * s ^ 5 →
        midpointEnergy (discreteCDF S w) s ≤ δ ^ 2 →
        |∑ a ∈ S, w a * a - 1 / 2| ≤ δ ^ 2 →
        ∀ k : ℕ, |1 / s - (k : ℝ)| < 1 / 4 →
          ∫ t in (0 : ℝ)..1, |discreteCDF S w t - midpointCDF k t| ≤
            C₂ * δ / s ^ 3 := by
  refine ⟨1 / 100000, 10000, by norm_num, by norm_num, ?_⟩
  intro S w hS hw hsum s hs δ hδ hδs hE hX k hk
  obtain ⟨hs0, hs1⟩ := hs
  have hδs' : δ ≤ 1 / 100000 * s ^ 5 := hδs
  obtain ⟨K, hK, arcs, ha0, hbK, hcont, hEq⟩ := exists_energy_arcs S w hS hw hsum s
  have key := arcs_L1_bound S w hS hw hsum s hs1 hs0 δ hδ hδs' hE hX k hk K hK arcs ha0 hbK
    hcont hEq
  have e1 : 200 * δ / (s / 2) ^ 3 = 1600 * δ / s ^ 3 := by
    field_simp
    ring
  refine key.trans ?_
  rw [e1]
  gcongr
  norm_num

/-- **Arc-matching `L¹` stability for a discrete CDF**: when `E_* ≤ δ²` and `|E X - 1 / 2| ≤ δ²`
with `δ ≤ c s⁵`, some positive integer `k` satisfies
`|1 / s - k| + ∫₀¹ |F - F_k| ≤ C δ s⁻³`. -/
theorem exists_nat_dist_add_l1_cdf_le :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ (S : Finset ℝ) (w : ℝ → ℝ),
      (∀ a ∈ S, a ∈ Icc (0 : ℝ) 1) → (∀ a ∈ S, 0 ≤ w a) → ∑ a ∈ S, w a = 1 →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ ≤ c * s ^ 5 →
        midpointEnergy (discreteCDF S w) s ≤ δ ^ 2 →
        |∑ a ∈ S, w a * a - 1 / 2| ≤ δ ^ 2 →
        ∃ k : ℕ, 0 < k ∧
          |1 / s - (k : ℝ)| + ∫ t in (0 : ℝ)..1, |discreteCDF S w t - midpointCDF k t| ≤
            C * δ / s ^ 3 := by
  obtain ⟨C₀, hC₀, hdist⟩ := midpointEnergy_dist_int
  obtain ⟨c₁, C₂, hc₁, hC₂, hL1⟩ := l1_part_of_arcs
  obtain ⟨c, hc, hcc₁, hcC⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ 1 / (64 * (C₀ + 1)) :=
    ⟨min c₁ (1 / (64 * (C₀ + 1))), lt_min hc₁ (div_pos one_pos (by linarith only [hC₀])),
      min_le_left _ _, min_le_right _ _⟩
  refine ⟨c, 16 * C₀ + C₂ + 1, hc, by linarith only [hC₀, hC₂], ?_⟩
  intro S w hS hw hsum s hs δ hδ hδc hE hX
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hδ1 : δ ≤ c₁ * s ^ 5 := hδc.trans (mul_le_mul_of_nonneg_right hcc₁ (by positivity))
  obtain ⟨k, hk⟩ := hdist S w hS hw hsum s hs
  let T := δ / s ^ 3
  have hT_def : T = δ / s ^ 3 := rfl
  have hδT : δ = T * s ^ 3 := by rw [hT_def]; field_simp
  have hTpos : 0 < T := by rw [hT_def]; positivity
  have hTc2 : T ≤ c * s ^ 2 := by
    rw [hT_def, div_le_iff₀ (by positivity)]
    have e : c * s ^ 2 * s ^ 3 = c * s ^ 5 := by ring
    rw [e]; exact hδc
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hTc : T ≤ c := hTc2.trans (mul_le_of_le_one_right hc.le hs2)
  have hTs : T * s ≤ c := by
    calc T * s ≤ c * s ^ 2 * s := mul_le_mul_of_nonneg_right hTc2 hs0.le
      _ = c * s ^ 3 := by ring
      _ ≤ c := mul_le_of_le_one_right hc.le (pow_le_one₀ hs0.le hs1)
  have hTs4 : T * s ^ 4 ≤ c := by
    calc T * s ^ 4 ≤ c * s ^ 2 * s ^ 4 := mul_le_mul_of_nonneg_right hTc2 (by positivity)
      _ = c * s ^ 6 := by ring
      _ ≤ c := mul_le_of_le_one_right hc.le (pow_le_one₀ hs0.le hs1)
  have hsqE : √(midpointEnergy (discreteCDF S w) s) ≤ δ :=
    (Real.sqrt_le_sqrt hE).trans_eq (Real.sqrt_sq hδ.le)
  have hA : √(midpointEnergy (discreteCDF S w) s) / (s / 2) ^ 3 ≤ 8 * T := by
    rw [div_le_iff₀ (by positivity)]
    have e : 8 * T * (s / 2) ^ 3 = T * s ^ 3 := by ring
    linarith only [hsqE, hδT, e]
  have hB : midpointEnergy (discreteCDF S w) s / (s / 2) ^ 5 ≤ 32 * c * T := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : δ ^ 2 = T ^ 2 * s ^ 6 := by rw [hδT]; ring
    have e2 : T ^ 2 * s ^ 6 = (T * s) * (T * s ^ 5) := by ring
    have e3 : (T * s) * (T * s ^ 5) ≤ c * (T * s ^ 5) :=
      mul_le_mul_of_nonneg_right hTs (by positivity)
    have e4 : 32 * c * T * (s / 2) ^ 5 = c * (T * s ^ 5) := by ring
    linarith only [hE, e1, e2, e3, e4]
  have hC' : |∑ a ∈ S, w a * a - 1 / 2| / (s / 2) ^ 2 ≤ 4 * c * T := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : |∑ a ∈ S, w a * a - 1 / 2| ≤ T ^ 2 * s ^ 6 := by
      have h2 : δ ^ 2 = T ^ 2 * s ^ 6 := by rw [hδT]; ring
      linarith only [hX, h2]
    have e2 : T ^ 2 * s ^ 6 = (T * s ^ 4) * (T * s ^ 2) := by ring
    have e3 : (T * s ^ 4) * (T * s ^ 2) ≤ c * (T * s ^ 2) :=
      mul_le_mul_of_nonneg_right hTs4 (by positivity)
    have e4 : 4 * c * T * (s / 2) ^ 2 = c * (T * s ^ 2) := by ring
    linarith only [e1, e2, e3, e4]
  have hc64' : c ≤ 1 / 64 := by
    have h1 : (1 : ℝ) / (64 * (C₀ + 1)) ≤ 1 / 64 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hC₀])
    linarith only [hcC, h1]
  have h36 : 36 * c * T ≤ T := by
    calc 36 * c * T ≤ 1 * T := mul_le_mul_of_nonneg_right (by linarith only [hc64']) hTpos.le
      _ = T := one_mul T
  have hsum3 : √(midpointEnergy (discreteCDF S w) s) / (s / 2) ^ 3 +
      midpointEnergy (discreteCDF S w) s / (s / 2) ^ 5 +
      |∑ a ∈ S, w a * a - 1 / 2| / (s / 2) ^ 2 ≤ 9 * T := by linarith only [hA, hB, hC', h36]
  have hk_abs : |1 / s - (k : ℝ)| ≤ 9 * C₀ * T := by
    linarith only [hk, mul_le_mul_of_nonneg_left hsum3 hC₀.le]
  have hsmall : |1 / s - (k : ℝ)| < 1 / 4 := by
    have hC0T : 9 * C₀ * T ≤ 9 * C₀ * c :=
      mul_le_mul_of_nonneg_left hTc (by linarith only [hC₀])
    have hc64 : 9 * C₀ * c ≤ 9 * C₀ / (64 * (C₀ + 1)) := by
      have := mul_le_mul_of_nonneg_left hcC (by linarith only [hC₀] : (0 : ℝ) ≤ 9 * C₀)
      rwa [mul_one_div] at this
    have hfrac : 9 * C₀ / (64 * (C₀ + 1)) < 1 / 4 := by
      rw [div_lt_iff₀ (by linarith only [hC₀])]; linarith only [hC₀]
    linarith only [hk_abs, hC0T, hc64, hfrac]
  have hinv : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith only [hs1]
  have hkR : (0 : ℝ) < (k : ℝ) := by linarith only [(abs_lt.1 hsmall).2, hinv]
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hkR.le
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
  have hk'R : ((k' : ℕ) : ℝ) = (k : ℝ) := by rw [← hk']; norm_cast
  have hk'pos : 0 < k' := by
    have : (0 : ℝ) < (k' : ℝ) := by rw [hk'R]; exact hkR
    exact_mod_cast this
  have hL : ∫ t in (0 : ℝ)..1, |discreteCDF S w t - midpointCDF k' t| ≤ C₂ * T := by
    have := hL1 S w hS hw hsum s hs δ hδ hδ1 hE hX k' (by rw [hk'R]; exact hsmall)
    rw [hT_def]
    simpa only [mul_div_assoc] using this
  refine ⟨k', hk'pos, ?_⟩
  have hfin : |1 / s - ((k' : ℕ) : ℝ)| ≤ 9 * C₀ * T := by rw [hk'R]; exact hk_abs
  have hCform : (16 * C₀ + C₂ + 1) * δ / s ^ 3 = (16 * C₀ + C₂ + 1) * T := by
    rw [hT_def]; ring
  rw [hCform]
  have e : (16 * C₀ + C₂ + 1) * T = 16 * C₀ * T + C₂ * T + T := by ring
  have hpos : 0 ≤ 7 * C₀ * T + T :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀.le) hTpos.le) hTpos.le
  linarith only [hfin, hL, hpos, e]

end Percolation
