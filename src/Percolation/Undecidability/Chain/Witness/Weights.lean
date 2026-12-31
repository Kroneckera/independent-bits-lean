/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Shift

/-!
# Allocation of the spoke biases

The jumps of a perturbed cumulative profile sum to one. Each spoke bias is admissible
for sufficiently rare breaks. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- The jumps of the shifted cumulative profile are nonnegative. -/
theorem witnessSpokeWeight_nonneg {k : ℕ} (hk : 0 < k) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : 2 * η ≤ 1) {p : Fin k → ℝ} (hp_rng : ∀ z, p z ∈ Set.Icc (0 : ℝ) 1)
    (hp_mono : Monotone p) (w : Fin (k + 1)) :
    0 ≤ witnessSpokeWeight k η p w := by
  unfold witnessSpokeWeight
  dsimp only
  split_ifs with h0 hwk
  · have := (hp_rng ⟨0, hk⟩).1; nlinarith only [hη0, hη1, this]
  · have hle : p ⟨w.val - 1, by omega⟩ ≤ p ⟨w.val, hwk⟩ :=
      hp_mono (Fin.mk_le_mk.2 (by omega))
    nlinarith only [hη1, hle]
  · have := (hp_rng ⟨k - 1, by omega⟩).2; nlinarith only [hη1, this]

/-- The total weight on the left of a cut is the shifted profile at that cut. -/
theorem sum_witnessSpokeWeight_le {k : ℕ} (hk : 0 < k) (η : ℝ) (p : Fin k → ℝ)
    (z : Fin k) :
    (∑ w : Fin (k + 1), if w.val ≤ z.val then witnessSpokeWeight k η p w else 0) =
      (1 - 2 * η) * p z + 2 * η := by
  have haux : ∀ m : ℕ, (hm : m < k) →
      (∑ w : Fin (k + 1), if w.val ≤ m then witnessSpokeWeight k η p w else 0) =
        (1 - 2 * η) * p ⟨m, hm⟩ + 2 * η := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [witnessSpokeWeight, hk]
      · intro w _ hne
        have : ¬ w.val ≤ 0 := by intro h; exact hne (Fin.ext (show w.val = 0 by omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      intro hm
      have hsplit : ∀ w : Fin (k + 1),
          (if w.val ≤ m + 1 then witnessSpokeWeight k η p w else 0) =
            (if w.val ≤ m then witnessSpokeWeight k η p w else 0) +
            (if w = ⟨m + 1, by omega⟩ then witnessSpokeWeight k η p w else 0) := fun w => by
        by_cases h1 : w.val ≤ m
        · have h2 : w.val ≤ m + 1 := by omega
          have h3 : w ≠ ⟨m + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2, h3]
        · by_cases h2 : w = ⟨m + 1, by omega⟩
          · rw [h2]; simp only [Nat.le_refl, ↓reduceIte, not_le.2 (Nat.lt_succ_self m), zero_add]
          · have h3 : ¬ w.val ≤ m + 1 := by
              intro h; exact h2 (Fin.ext (by dsimp; omega))
            simp [h1, h2, h3]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ih (by omega)]
      simp only [witnessSpokeWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        hm, ↓reduceDIte, Nat.add_sub_cancel]
      ring
  simpa only [Fin.eta] using haux z.val z.isLt

/-- The masses placed on the spine vertices sum to one. -/
theorem sum_witnessSpokeWeight {k : ℕ} (hk : 0 < k) (η : ℝ) (p : Fin k → ℝ) :
    ∑ w : Fin (k + 1), witnessSpokeWeight k η p w = 1 := by
  have hsplit : ∀ w : Fin (k + 1), witnessSpokeWeight k η p w =
      (if w.val ≤ k - 1 then witnessSpokeWeight k η p w else 0) +
      (if w = Fin.last k then witnessSpokeWeight k η p w else 0) := fun w => by
    by_cases h : w.val ≤ k - 1
    · have hne : w ≠ Fin.last k := fun heq => by
        have := congrArg Fin.val heq; simp only [Fin.val_last] at this; omega
      simp [h, hne]
    · have heq : w = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [heq]; simp only [Fin.val_last, show ¬ k ≤ k - 1 by omega, ↓reduceIte, zero_add]
  rw [Finset.sum_congr rfl fun w _ => hsplit w, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sum_witnessSpokeWeight_le hk η p ⟨k - 1, by omega⟩]
  have hk0 : k ≠ 0 := hk.ne'
  simp only [witnessSpokeWeight, Fin.val_last, hk0, lt_irrefl, ↓reduceIte, hk, ↓reduceDIte]
  ring

/-- The right mass is the complement of the shifted profile. -/
theorem sum_witnessSpokeWeight_gt {k : ℕ} (hk : 0 < k) (η : ℝ) (p : Fin k → ℝ)
    (z : Fin k) :
    (∑ w : Fin (k + 1), if z.val < w.val then witnessSpokeWeight k η p w else 0) =
      1 - ((1 - 2 * η) * p z + 2 * η) := by
  have hadd : (∑ w : Fin (k + 1), if w.val ≤ z.val then witnessSpokeWeight k η p w else 0) +
      (∑ w : Fin (k + 1), if z.val < w.val then witnessSpokeWeight k η p w else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_witnessSpokeWeight hk η p]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : w.val ≤ z.val
    · have h2 : ¬ z.val < w.val := not_lt.2 h
      simp [h, h2]
    · have h2 : z.val < w.val := lt_of_not_ge h
      simp [h, h2]
  linarith only [hadd, sum_witnessSpokeWeight_le hk η p z]

/-- Each screen misses a junction with probability between `q²` and `q`. -/
theorem witnessScreenMiss_bounds {k : ℕ} {q vStar : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hv : vStar ∈ Set.Icc (0 : ℝ) 1) (sc : Fin 2) (w : Fin (k + 1)) :
    q ^ 2 ≤ witnessScreenMiss (k := k) q vStar sc w ∧
      witnessScreenMiss (k := k) q vStar sc w ≤ q := by
  unfold witnessScreenMiss
  split_ifs with h0 hsc
  · have hlo : q ≤ vStar + (1 - vStar) * q := by nlinarith only [hq0, hq1, hv.1, hv.2]
    have hhi : vStar + (1 - vStar) * q ≤ 1 := by nlinarith only [hq0, hq1, hv.1, hv.2]
    exact ⟨by nlinarith only [hq0, hlo], by nlinarith only [hq0, hhi]⟩
  · have hlo : q ≤ 1 - vStar + vStar * q := by nlinarith only [hq0, hq1, hv.1, hv.2]
    have hhi : 1 - vStar + vStar * q ≤ 1 := by nlinarith only [hq0, hq1, hv.1, hv.2]
    exact ⟨by nlinarith only [hq0, hlo], by nlinarith only [hq0, hhi]⟩
  · exact ⟨by nlinarith only [hq0, hq1], le_rfl⟩

/-- All spokes have admissible biases below one for sufficiently rare breaks. -/
theorem spokeOnlyBias_mem_Ico_eventually {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1) ∧
      (∀ i : Fin 4, 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r) ≤ 1) ∧
      ((k : ℝ) * r) ^ 4 ≤ 1 / 4 ∧
      (∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) := by
  have hr_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hr_lt1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (Iio_mem_nhds zero_lt_one)
  have hD_small : ∀ idx : Fin 8, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      witnessShiftD (cfg.u idx) ((k : ℝ) * r) ≤ 1 / 2 := fun idx =>
    (witnessShiftD_tendsto_zero (k := k) (u := cfg.u idx)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hD_all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ idx : Fin 8,
      witnessShiftD (cfg.u idx) ((k : ℝ) * r) ≤ 1 / 2 :=
    Filter.eventually_all.2 hD_small
  have hkr4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((k : ℝ) * r) ^ 4 ≤ 1 / 4 := by
    have ht : Tendsto (fun r : ℝ => ((k : ℝ) * r) ^ 4) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero, zero_pow (by norm_num : 4 ≠ 0)] using (hid.const_mul (k : ℝ)).pow 4
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hr_pos, hr_lt1, hD_all, hkr4] with r hr0 hr1 hD h4
  have hkr0 : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg k) hr0.le
  refine ⟨⟨hr0, hr1⟩, fun i => by linarith only [hD ⟨i.val, by omega⟩],
    fun i => by linarith only [hD ⟨i.val + 4, by omega⟩], h4, ?_⟩
  intro p w
  by_cases hlt : p.val < 4
  · let i : Fin 4 := ⟨p.val, hlt⟩
    have hp_eq : p = weakProbe i := Fin.ext rfl
    rw [hp_eq, spokeOnlyBias_weak_eq]
    have hd1 : 0 ≤ witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) :=
      witnessShiftD_nonneg hkr0
    have hd2 : 0 ≤ witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r) :=
      witnessShiftD_nonneg hkr0
    have hmw0 : 0 ≤ witnessSpokeWeight k (witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))
        (cfg.prof i) w :=
      witnessSpokeWeight_nonneg cfg.hk hd2 (by linarith only [hD ⟨i.val +
          4, by omega⟩]) (cfg.range i) (cfg.mono i) w
    have hmw1 : witnessSpokeWeight k (witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))
        (cfg.prof i) w ≤ 1 := by
      have hle := Finset.single_le_sum
        (f := witnessSpokeWeight k (witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) *
            r)) (cfg.prof i))
        (fun w' _ => witnessSpokeWeight_nonneg cfg.hk hd2
            (by linarith only [hD ⟨i.val + 4, by omega⟩])
          (cfg.range i) (cfg.mono i) w') (Finset.mem_univ w)
      rwa [sum_witnessSpokeWeight cfg.hk] at hle
    have hbi_le : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
      linarith only [hD ⟨i.val, by omega⟩]
    refine ⟨mul_nonneg (mul_nonneg (pow_nonneg hkr0 4) (by linarith only [hd1])) hmw0, ?_⟩
    have hprod : ((k : ℝ) * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) ≤
        (1 / 4 : ℝ) * 2 :=
      mul_le_mul h4 hbi_le (by linarith only [hd1]) (by norm_num)
    nlinarith only [hmw0, hmw1, hprod, pow_nonneg hkr0 4]
  · have hsc : ∃ sc : Fin 2, p = screenProbe sc := by
      refine ⟨⟨p.val - 4, by omega⟩, Fin.ext ?_⟩
      simp only [screenProbe]; omega
    rcases hsc with ⟨sc, rfl⟩
    have hmiss := witnessScreenMiss_bounds hq0 (by linarith only [hq1] : q < 1) cfg.hv sc w
    have heq := spokeOnlyBias_screen_eq r q cfg sc w
    exact ⟨by linarith only [heq, hq1, hmiss.2], by nlinarith only [heq, hq0, hmiss.1]⟩

end Percolation.BondChain.Spokes
