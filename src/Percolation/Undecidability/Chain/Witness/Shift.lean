/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Network

/-!
# Calibration at the boundary of the unit interval

The square-root perturbation realizes targets below one. A fourth-root perturbation
dominates the reference scale at the remaining endpoint. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- The shift is nonnegative at every nonnegative reference scale. -/
theorem witnessShiftD_nonneg {u kr : ℝ} (hkr : 0 ≤ kr) :
    0 ≤ witnessShiftD u kr := by
  unfold witnessShiftD
  split_ifs with hlt
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact Real.rpow_nonneg hkr _

/-- Every perturbation vanishes as the spine break probability decreases to zero. -/
theorem witnessShiftD_tendsto_zero {k : ℕ} {u : ℝ} :
    Tendsto (fun r : ℝ => witnessShiftD u ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 0) := by
  have hkr : Tendsto (fun r : ℝ => (k : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using hid.const_mul (k : ℝ)
  unfold witnessShiftD
  split_ifs with hlt
  · have h1 : Tendsto (fun r : ℝ => Real.sqrt ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hkr
    simpa only [zero_mul] using h1.mul_const (Real.sqrt (u / (1 - u)))
  · have h1 : Tendsto (fun r : ℝ => ((k : ℝ) * r) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        hc.tendsto.comp hkr
    exact h1

private theorem witnessShiftD_ratio_tendsto_lt_one {k : ℕ} (hk : 0 < k) {u c : ℝ}
    (hu0 : 0 ≤ u) (hlt : u < 1) (hc : 0 < c) {f ρ b : ℝ → ℝ} {C : ℝ}
    (hρ : Tendsto (fun r => ρ r / ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 1))
    (hb : Tendsto b (𝓝[>] 0) (𝓝 1))
    (hC : ∀ᶠ r in 𝓝[>] 0, |f r - c * b r * witnessShiftD u ((k : ℝ) * r)| ≤ C * r) :
    Tendsto (fun r => (f r) ^ 2 / ((f r) ^ 2 + c ^ 2 * ρ r)) (𝓝[>] 0) (𝓝 u) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hr_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsqrt_r : Tendsto (fun r : ℝ => r / Real.sqrt ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => Real.sqrt r / Real.sqrt (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using hsq.div_const (Real.sqrt (k : ℝ))
    refine h1.congr' ?_
    filter_upwards [hr_pos] with r hr
    rw [Real.sqrt_mul hkpos.le, ← div_div]
    field_simp [Real.sqrt_ne_zero'.2 hkpos, Real.sqrt_ne_zero'.2 hr]
    exact Real.sq_sqrt hr.le
  have h1u : 0 < 1 - u := sub_pos.2 hlt
  have hD_eq : ∀ r, witnessShiftD u ((k : ℝ) * r) =
      Real.sqrt ((k : ℝ) * r) * Real.sqrt (u / (1 - u)) := fun r => by
    simp only [witnessShiftD, hlt, ↓reduceIte]
  have hf_div : Tendsto (fun r => f r / Real.sqrt ((k : ℝ) * r)) (𝓝[>] 0)
      (𝓝 (c * Real.sqrt (u / (1 - u)))) := by
    have hmain : Tendsto (fun r => c * b r * Real.sqrt (u / (1 - u))) (𝓝[>] 0)
        (𝓝 (c * Real.sqrt (u / (1 - u)))) := by
      simpa only [mul_one] using (hb.const_mul c).mul_const (Real.sqrt (u / (1 - u)))
    have herr : Tendsto (fun r => f r / Real.sqrt ((k : ℝ) * r) -
        c * b r * Real.sqrt (u / (1 - u))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hsqrt_r.const_mul |C|)
      filter_upwards [hr_pos, hC] with r hr hCr
      have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr
      have hsq_pos : 0 < Real.sqrt ((k : ℝ) * r) := Real.sqrt_pos.2 hkr_pos
      rw [Real.norm_eq_abs]; rw [hD_eq r] at hCr
      have hrew : f r / Real.sqrt ((k : ℝ) * r) - c * b r * Real.sqrt (u / (1 - u)) =
          (f r - c * b r * (Real.sqrt ((k : ℝ) * r) * Real.sqrt (u / (1 - u)))) /
            Real.sqrt ((k : ℝ) * r) := by
        field_simp [hsq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hsq_pos]
      calc |f r - c * b r * (Real.sqrt ((k : ℝ) * r) * Real.sqrt (u / (1 - u)))| /
            Real.sqrt ((k : ℝ) * r)
          ≤ (C * r) / Real.sqrt ((k : ℝ) * r) := div_le_div_of_nonneg_right hCr hsq_pos.le
        _ ≤ (|C| * r) / Real.sqrt ((k : ℝ) * r) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hr.le)
              hsq_pos.le
        _ = |C| * (r / Real.sqrt ((k : ℝ) * r)) := by ring
    simpa only [sub_add_cancel, zero_add] using herr.add hmain
  have hnum : Tendsto (fun r => (f r) ^ 2 / ((k : ℝ) * r)) (𝓝[>] 0)
      (𝓝 (c ^ 2 * (u / (1 - u)))) := by
    have hsq := hf_div.pow 2
    have hl : (c * Real.sqrt (u / (1 - u))) ^ 2 = c ^ 2 * (u / (1 - u)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hu0 h1u.le)]
    rw [hl] at hsq
    refine hsq.congr' ?_
    filter_upwards [hr_pos] with r hr
    rw [div_pow, Real.sq_sqrt (mul_pos hkpos hr).le]
  have hden_lim : c ^ 2 * (u / (1 - u)) + c ^ 2 * 1 = c ^ 2 / (1 - u) := by
    field_simp [h1u.ne']; ring
  have hden_ne : c ^ 2 * (u / (1 - u)) + c ^ 2 * 1 ≠ 0 := by
    rw [hden_lim]; exact div_ne_zero (pow_ne_zero 2 hc.ne') h1u.ne'
  have hq := hnum.div (hnum.add (hρ.const_mul (c ^ 2))) hden_ne
  have hval : c ^ 2 * (u / (1 - u)) / (c ^ 2 * (u / (1 - u)) + c ^ 2 * 1) = u := by
    rw [hden_lim]; field_simp [hc.ne', h1u.ne']
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [hr_pos] with r hr
  have hkr_ne : (k : ℝ) * r ≠ 0 := (mul_pos hkpos hr).ne'
  dsimp only [Pi.div_apply]
  field_simp [hkr_ne]

private theorem witnessShiftD_ratio_tendsto_eq_one {k : ℕ} (hk : 0 < k) {c : ℝ}
    (hc : 0 < c) {f ρ b : ℝ → ℝ} {C : ℝ}
    (hρ : Tendsto (fun r => ρ r / ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 1))
    (hb : Tendsto b (𝓝[>] 0) (𝓝 1))
    (hC : ∀ᶠ r in 𝓝[>] 0, |f r - c * b r * witnessShiftD 1 ((k : ℝ) * r)| ≤ C * r) :
    Tendsto (fun r => (f r) ^ 2 / ((f r) ^ 2 + c ^ 2 * ρ r)) (𝓝[>] 0) (𝓝 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hr_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hρ_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ρ r := by
    filter_upwards [hr_pos, hρ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr h1
    exact (div_pos_iff_of_pos_right (mul_pos hkpos hr)).1 h1
  have hD_eq : ∀ r, witnessShiftD 1 ((k : ℝ) * r) = ((k : ℝ) * r) ^ (1 / 4 : ℝ) := fun r => by
    simp only [witnessShiftD, lt_irrefl, ↓reduceIte]
  have hkr_tendsto : Tendsto (fun r : ℝ => (k : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using hid.const_mul (k : ℝ)
  have hr_pow34 : Tendsto (fun r : ℝ => r / ((k : ℝ) * r) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h34 : Tendsto (fun r : ℝ => ((k : ℝ) * r) ^ (3 / 4 : ℝ) / (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun x : ℝ => x ^ (3 / 4 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (3 / 4 : ℝ) (Or.inr (by norm_num))
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), zero_div]
        using (hc0.tendsto.comp hkr_tendsto).div_const (k : ℝ)
    refine h34.congr' ?_
    filter_upwards [hr_pos] with r hr
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr
    have hadd : ((k : ℝ) * r) ^ (3 / 4 : ℝ) * ((k : ℝ) * r) ^ (1 / 4 : ℝ) = (k : ℝ) * r := by
      rw [← Real.rpow_add hkr_pos]; norm_num
    field_simp [hkpos.ne', (Real.rpow_pos_of_pos hkr_pos _).ne']
    linarith only [hadd]
  have hf_ge : ∀ᶠ r in 𝓝[>] (0 : ℝ), (c / 2) * ((k : ℝ) * r) ^ (1 / 4 : ℝ) ≤ f r := by
    filter_upwards [hr_pos, hC, hb.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      hr_pow34.eventually (Iio_mem_nhds (by positivity : 0 < c / (4 * (|C| + 1))))] with
      r hr hCr hb34 h34
    have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr
    have hp4 : 0 < ((k : ℝ) * r) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hkr_pos _
    rw [hD_eq r] at hCr
    have hlb := (abs_le.1 hCr).1
    have hCr_bound : C * r ≤ (c / 4) * ((k : ℝ) * r) ^ (1 / 4 : ℝ) := by
      have h1 : r < (c / (4 * (|C| + 1))) * ((k : ℝ) * r) ^ (1 / 4 : ℝ) :=
        (div_lt_iff₀ hp4).1 h34
      have hC_le : C ≤ |C| + 1 := by linarith only [le_abs_self C]
      have hC1 : 0 < |C| + 1 := by positivity
      calc C * r ≤ (|C| + 1) * r := mul_le_mul_of_nonneg_right hC_le hr.le
        _ ≤ (|C| + 1) * ((c / (4 * (|C| + 1))) * ((k : ℝ) * r) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1.le hC1.le
        _ = (c / 4) * ((k : ℝ) * r) ^ (1 / 4 : ℝ) := by field_simp [hC1.ne']
    have hcb : (3 / 4 : ℝ) * c * ((k : ℝ) * r) ^ (1 / 4 : ℝ) ≤
        c * b r * ((k : ℝ) * r) ^ (1 / 4 : ℝ) := by
      have h1 : (3 / 4 : ℝ) * c < c * b r := by nlinarith only [hc, hb34]
      exact mul_le_mul_of_nonneg_right h1.le hp4.le
    linarith only [hlb, hCr_bound, hcb]
  have hdiv_zero : Tendsto (fun r => c ^ 2 * ρ r / (f r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hkr_sq : Tendsto (fun r : ℝ => ((k : ℝ) * r) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun x : ℝ => x ^ (1 / 2 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        hc0.tendsto.comp hkr_tendsto
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hkr_sq.const_mul (8 : ℝ))
    · filter_upwards [hρ_pos] with r hρr
      exact div_nonneg (mul_nonneg (sq_nonneg c) hρr.le) (sq_nonneg _)
    · filter_upwards [hr_pos, hρ_pos, hf_ge,
        hρ.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with r hr hρr hfg hρ2
      have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr
      have hp4 : 0 < ((k : ℝ) * r) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hkr_pos _
      have hρ_le : ρ r ≤ 2 * ((k : ℝ) * r) := (div_lt_iff₀ hkr_pos).1 hρ2 |>.le
      have hsq_pos : 0 < ((c / 2) * ((k : ℝ) * r) ^ (1 / 4 : ℝ)) ^ 2 := by positivity
      have hf_sq : ((c / 2) * ((k : ℝ) * r) ^ (1 / 4 : ℝ)) ^ 2 ≤ (f r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfg 2
      have hp4_sq : (((k : ℝ) * r) ^ (1 / 4 : ℝ)) ^ 2 = ((k : ℝ) * r) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkr_pos.le]; norm_num
      set t : ℝ := ((k : ℝ) * r) ^ (1 / 2 : ℝ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hkr_pos _
      have ht_sq : (k : ℝ) * r = t ^ 2 := by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hkr_pos.le]; norm_num
      calc c ^ 2 * ρ r / (f r) ^ 2
          ≤ c ^ 2 * (2 * ((k : ℝ) * r)) / ((c / 2) * ((k : ℝ) * r) ^ (1 / 4 : ℝ)) ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hρ_le (sq_nonneg c))
              hsq_pos hf_sq
        _ = 8 * t := by
            rw [mul_pow, hp4_sq, ht_sq]
            field_simp [hc.ne', ht_pos.ne']; ring
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div
    (tendsto_const_nhds.add hdiv_zero) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simp only [add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hr_pos, hf_ge] with r hr hfg
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr
  have hf_pos : 0 < f r := lt_of_lt_of_le (by positivity) hfg
  have hf_ne : (f r) ^ 2 ≠ 0 := pow_ne_zero 2 hf_pos.ne'
  dsimp only [Pi.div_apply]
  field_simp [hf_ne]

/-- A linear error in the shift does not change its limiting scalar reading. -/
theorem witnessShiftD_ratio_tendsto {k : ℕ} (hk : 0 < k) {u c : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hc : 0 < c) {f ρ : ℝ → ℝ}
    (hρ : Tendsto (fun r => ρ r / ((k : ℝ) * r)) (𝓝[>] 0) (𝓝 1))
    (hf : ∃ b : ℝ → ℝ, Tendsto b (𝓝[>] 0) (𝓝 1) ∧
      ∃ C : ℝ, ∀ᶠ r in 𝓝[>] 0, |f r - c * b r * witnessShiftD u ((k : ℝ) * r)| ≤ C * r) :
    Tendsto (fun r => (f r) ^ 2 / ((f r) ^ 2 + c ^ 2 * ρ r)) (𝓝[>] 0) (𝓝 u) := by
  rcases hf with ⟨b, hb, C, hC⟩
  by_cases hlt : u < 1
  · exact witnessShiftD_ratio_tendsto_lt_one hk hu.1 hlt hc hρ hb hC
  · have hu1 : u = 1 := le_antisymm hu.2 (not_lt.1 hlt)
    subst hu1
    exact witnessShiftD_ratio_tendsto_eq_one hk hc hρ hb hC

end Percolation.BondChain.Spokes
