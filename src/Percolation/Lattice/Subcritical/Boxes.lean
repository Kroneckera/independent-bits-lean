/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.CorrelationLength

/-!
# Boxes suffice for the criterion of the subcritical phase

Source: *Monotone Functions of Independent Bits*, the chapter on sharpness.

The mean number of exits `φ_p(S)` of a finite set `S ∋ 0` decides the phase: `p < p_c` exactly when
`φ_p(S) < 1` for some `S` (`Lattice.lt_criticalBias_iff_exists_exitMean_lt_one`). It is enough to
look at the boxes `Λ_n`.

* `Lattice.tendsto_exitMean_box`: `φ_p(Λ_n) → 0` for `p < p_c`.
* `Lattice.lt_criticalBias_iff_exists_exitMean_box_lt_one`: `p < p_c` exactly when `φ_p(Λ_n) < 1`
  for some `n`.
* `Lattice.lt_criticalBias_iff_exists_mul_armProb_lt_one`: `p < p_c` exactly when
  `2 d (2 n + 1) ^ d π_p(n) < 1` for some `n`, with the one-arm probability `π`.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- **The mean number of exits of a box tends to zero** in the subcritical phase. -/
theorem tendsto_exitMean_box (hd : 0 < d) (h : p < criticalBias d) :
    Tendsto (fun n => exitMean p (box d n)) atTop (𝓝 0) := by
  have h0 : ∀ n, 0 ≤ exitMean p (box d n) := fun n => Network.exitMean_nonneg step p _
  rcases (show (0 : unitInterval) ≤ p from p.property.1).eq_or_lt with rfl | hp
  · simp [exitMean, Network.exitMean_def]
  have hl := invCorrLength_pos hd hp h
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d
    (r := Real.exp (-invCorrLength d p)) (by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hl))).const_mul
        (2 * d * 3 ^ d : ℝ)
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall h0) ((eventually_ge_atTop 1).mono fun n hn => ?_) hlim
  have hc : ((sphere d n).card : ℝ) ≤ 3 ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]
    have h1 : ((sphere d n).card : ℝ) ≤ (2 * n + 1) ^ d := by exact_mod_cast card_sphere_le d n
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc exitMean p (box d n) ≤ 2 * d * p * sphereMean d p n := exitMean_box_le d p n
    _ ≤ 2 * d * 1 * (3 ^ d * (n : ℝ) ^ d * Real.exp (-(invCorrLength d p * n))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left p.property.2 (by positivity)) ?_
        (sphereMean_nonneg d p n) (by positivity)
      exact (sphereMean_le d p n).trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    _ = _ := by
      rw [← Real.exp_natCast_mul]
      ring_nf

/-- **Boxes suffice**: `p < p_c` exactly when the mean number of exits of some box is less than
`1`. -/
theorem lt_criticalBias_iff_exists_exitMean_box_lt_one (hd : 0 < d) :
    p < criticalBias d ↔ ∃ n, exitMean p (box d n) < 1 := by
  refine ⟨fun h => ((tendsto_exitMean_box hd h).eventually_lt_const one_pos).exists, ?_⟩
  rintro ⟨n, hn⟩
  exact (lt_criticalBias_iff_exists_exitMean_lt_one hd).2 ⟨box d n, by simp [mem_box], hn⟩

/-- **A finite certificate of the subcritical phase in terms of arms**: `p < p_c` exactly when
`2 d (2 n + 1) ^ d π_p(n) < 1` for some `n`, where `π_p(n)` is the one-arm probability. -/
theorem lt_criticalBias_iff_exists_mul_armProb_lt_one (hd : 0 < d) :
    p < criticalBias d ↔ ∃ n : ℕ, 2 * d * (2 * n + 1) ^ d * armProb d p n < 1 := by
  constructor
  · intro h
    obtain ⟨c, hc, harm⟩ := exists_armProb_le_exp h
    have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d
      (r := Real.exp (-c)) (by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc))).const_mul
          (2 * d * 3 ^ d : ℝ)
    rw [mul_zero] at hlim
    obtain ⟨n, hn, hn1⟩ := ((hlim.eventually_lt_const one_pos).and (eventually_ge_atTop 1)).exists
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc 2 * d * (2 * n + 1 : ℝ) ^ d * armProb d p n
        ≤ 2 * d * (3 * n) ^ d * Real.exp (-(c * n)) := by
          gcongr
          · exact armProb_nonneg d p n
          · linarith
          · exact harm n
      _ = 2 * d * 3 ^ d * (n ^ d * Real.exp (-c) ^ n) := by
          rw [← Real.exp_natCast_mul, mul_pow]
          ring_nf
  · rintro ⟨n, hn⟩
    refine (lt_criticalBias_iff_exists_exitMean_box_lt_one hd).2 ⟨n, lt_of_le_of_lt ?_ hn⟩
    have harm := armProb_nonneg d p n
    have hsum : sphereMean d p n ≤ (2 * n + 1) ^ d * armProb d p n := by
      refine (sphereMean_le_sum_twoPoint d p n).trans ((Finset.sum_le_card_nsmul _ _
        (armProb d p n) fun x hx => ?_).trans ?_)
      · exact (twoPoint_le_armProb p x).trans_eq (by rw [mem_sphere.1 hx])
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_sphere_le d n) harm
    calc exitMean p (box d n) ≤ 2 * d * p * sphereMean d p n := exitMean_box_le d p n
      _ ≤ 2 * d * 1 * ((2 * n + 1) ^ d * armProb d p n) := by
          have hs := sphereMean_nonneg d p n
          have hp := p.property.2
          gcongr
      _ = _ := by ring

end Percolation.Lattice
