/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Estimates
public import Percolation.Lattice.Subcritical.Renewal.Volume
public import Percolation.Lattice.Subcritical.Sharpness
public import Percolation.Tools.Probability.ExponentialMoment

/-!
# The exponential tail of the size of a subcritical cluster

For bond percolation on `ℤ^d` at a bias `p < p_c`, some exponential moment of the number of the
sites in the open cluster `C(0)` is at most `2`, and the number has an exponential tail:
`E_p exp (s |C(0)|) ≤ 2` and `P_p(|C(0)| ≥ n) ≤ 2 exp (-s n)` for all `n`, with some `s > 0`
(`Lattice.exists_lintegral_exp_ncard_cluster_le_two`). The cluster is almost surely finite.

The tail bound `Lattice.law_le_encard_cluster_le` is used at a radius that is large compared with
the rate of decay of the one-arm probability; the exponential moment is then summed over the size.

Source: the chapter on the subcritical two-point function of the book *Monotone Functions of
Independent Bits*.
-/

@[expose] public section

open BernoulliCube MeasureTheory
open scoped ENNReal

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- **The size of a subcritical cluster has an exponential tail.** For `d ≥ 1` and `p < p_c` there
is `a > 0` with `P(|C(0)| ≥ n) ≤ exp (1 - a n)` for all `n`. -/
theorem exists_law_le_encard_cluster_le (hd : 0 < d) (h : p < criticalBias d) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, law d p {ω | (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} ≤
      ENNReal.ofReal (Real.exp (1 - a * n)) := by
  obtain ⟨c, hc, harm⟩ := exists_armProb_le_exp h
  set β := max 4 ⌈c⁻¹⌉₊
  have hβ : (β : ℝ)⁻¹ ≤ c := by
    refine inv_le_of_inv_le₀ hc ((Nat.le_ceil _).trans ?_)
    exact_mod_cast le_max_right _ _
  refine ⟨1 / (4 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d, by positivity, fun n => ?_⟩
  refine (law_le_encard_cluster_le (fun y => (twoPoint_le_armProb p y).trans (harm _))
    (radius_le_exp hd (le_max_left _ _) hβ) n).trans_eq ?_
  rw [one_div_mul_eq_div]

/-- **Exponential moments of the size of a subcritical cluster.** For `d ≥ 1` and `p < p_c` there is
`s > 0` with `E_p exp (s |C(0)|) ≤ 2` and `P_p(|C(0)| ≥ n) ≤ 2 exp (-s n)` for all `n`, and the
cluster `C(0)` is almost surely finite. -/
theorem exists_lintegral_exp_ncard_cluster_le_two (hd : 0 < d) (h : p < criticalBias d) :
    ∃ s : ℝ, 0 < s ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (cluster ω (0 : Site d)).ncard)) ∂law d p ≤ 2 ∧
      (∀ n : ℕ, law d p {ω | (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} ≤
        ENNReal.ofReal (2 * Real.exp (-(s * n)))) ∧
      law d p {ω | (cluster ω (0 : Site d)).Infinite} = 0 := by
  obtain ⟨a, ha, htail⟩ := exists_law_le_encard_cluster_le hd h
  obtain ⟨s, hs, hsa, hint⟩ := exists_lintegral_exp_mul_natCast_le_two (μ := law d p)
    (N := fun ω => (cluster ω (0 : Site d)).ncard) (Real.exp_pos 1).le ha
    (by positivity : 0 < a / 3) fun n => by
      rw [← Real.exp_add, ← sub_eq_add_neg]
      have hsub : {ω | n ≤ (cluster ω (0 : Site d)).ncard} ⊆
          {ω | (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} := fun ω hω =>
        (Nat.cast_le.2 hω).trans (Set.ncard_le_encard _)
      exact (measure_mono hsub).trans (htail n)
  have hexp (n : ℕ) : law d p {ω | (n : ℕ∞) ≤ (cluster ω (0 : Site d)).encard} ≤
      ENNReal.ofReal (2 * Real.exp (-(s * n))) := by
    have hlog := Real.log_two_gt_d9
    have h2 (x : ℝ) : 2 * Real.exp x = Real.exp (Real.log 2 + x) := by
      rw [Real.exp_add, Real.exp_log two_pos]
    rw [h2]
    rcases le_total (s * n) (Real.log 2) with hn | hn
    · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by linarith)))
    · refine (htail n).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have : s * n ≤ a / 3 * n := by gcongr
      linarith
  refine ⟨s, hs, hint, hexp, ?_⟩
  -- the infinite clusters have at least `n` sites for every `n`
  have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.exp (-(s * n)))) .atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 2 * Real.exp (-(s * n))) .atTop (nhds (2 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hs)).const_mul 2
    simpa using ENNReal.tendsto_ofReal h1
  refine le_antisymm (ge_of_tendsto' hlim fun n => (measure_mono fun ω hω => ?_).trans (hexp n))
    zero_le
  have hω : (cluster ω (0 : Site d)).Infinite := hω
  rw [Set.mem_ofPred_eq, hω.encard_eq]
  exact le_top

end Percolation.Lattice
