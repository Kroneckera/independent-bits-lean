/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.Fan

/-!
# Fans with a large ratio of covariance and defect

Consider the fan with `m` hidden vertices, whose spokes are open with probability `1 - ε` and whose
path has edges of probability `ε`. As `ε → 0`, the ratio of the covariance of the two connections
with the root and the defect tends to at least `m + 2` (`Network.exists_lt_rootCov_termLaw_fan`). So
in a bound `v ≤ C δ` for all bond networks with at most `m` hidden vertices the constant is at least
`m + 2`.
-/

@[expose] public section

open BernoulliCube Filter Topology
open scoped Percolation.Partitions

namespace Percolation.Network

/-- The defect and the covariance of a fan whose path has edges of probability `a` and whose spokes
have probability `b`: `δ = a ^ (m + 1) (1 - b) ^ (m + 2)`, and
`v ≥ (2 b - a b ^ 2 + m b (1 - a)) δ`. -/
theorem termLaw_fan_defect_and_rootCov_ge {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (m : ℕ) :
    let μ := (fan m).termLaw Sum.inl (Sum.elim (fun _ => b) fun _ => a)
    μ (alone 0) = a ^ (m + 1) * (1 - b) ^ (m + 2) ∧
      (2 * b - a * b ^ 2 + m * (b * (1 - a))) * μ (alone 0) ≤ rootCov μ 0 1 2 := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  have h1b : 0 ≤ 1 - b := sub_nonneg.2 hb.2
  intro μ
  induction m with
  | zero =>
    obtain ⟨h0, -, -, hv⟩ := lawJoin_hyperedgeLaw_twoEdgeLaw a b b
    simp only [μ, termLaw_fan_zero, h0, hv]
    refine ⟨by ring, le_of_eq ?_⟩
    push_cast
    ring
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set ν := (fan m).termLaw Sum.inl (Sum.elim (fun _ => b) fun _ => a) with hν
    have hp : IsBias (Sum.elim (fun _ : Fin (m + 2) => b) fun _ : Fin (m + 1) => a) :=
      Sum.forall.2 ⟨fun _ => hb, fun _ => ha⟩
    have hsum : ∑ π, ν π = 1 := (fan m).sum_termLaw_eq_one _ _
    have hq : connProb ν 0 2 ≤ 1 := by
      rw [hν, connProb_termLaw]
      exact bernProb_le_one hp _
    have hδ : 0 ≤ ν (alone 0) := (fan m).termLaw_nonneg _ hp _
    simp only [μ, termLaw_fan_succ, ← hν]
    rw [lawSeries_alone_zero, rootCov_lawSeries hsum (sum_twoEdgeLaw _ _), twoEdgeLaw_alone_zero,
      connProb_twoEdgeLaw_zero_one, rootCov_twoEdgeLaw]
    refine ⟨by rw [ih1]; ring, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right ih2 (mul_nonneg ha.1 h1b)
    have h2 := mul_nonneg (sub_nonneg.2 hq) (mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) hδ)
      (mul_nonneg ha.1 h1b))
    push_cast
    linarith

/-- **Fans with a large covariance.** For every `C < m + 2` some fan with `m` hidden vertices has a
positive defect `δ` and a covariance `v > C δ`. Its spokes are open with probability `1 - ε`, and
the edges of its path with probability `ε`. -/
theorem exists_lt_rootCov_termLaw_fan (m : ℕ) {C : ℝ} (hC : C < m + 2) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      0 < (fan m).termLaw Sum.inl (Sum.elim (fun _ => 1 - ε) fun _ => ε) (alone 0) ∧
        C * (fan m).termLaw Sum.inl (Sum.elim (fun _ => 1 - ε) fun _ => ε) (alone 0) <
          rootCov ((fan m).termLaw Sum.inl (Sum.elim (fun _ => 1 - ε) fun _ => ε)) 0 1 2 := by
  have hcont : ContinuousAt (fun ε : ℝ => 2 * (1 - ε) - ε * (1 - ε) ^ 2 +
      m * ((1 - ε) * (1 - ε))) 0 := by fun_prop
  have hlim : C < 2 * (1 - (0 : ℝ)) - 0 * (1 - 0) ^ 2 + m * ((1 - 0) * (1 - 0)) := by linarith
  have hev := (hcont.eventually (lt_mem_nhds hlim)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨ε, hε, h0, h1⟩ := (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨hδ, hv⟩ := termLaw_fan_defect_and_rootCov_ge (a := ε) (b := 1 - ε) ⟨h0.le, h1.le⟩
    ⟨by linarith, by linarith⟩ m
  have hδ0 : 0 < (fan m).termLaw Sum.inl (Sum.elim (fun _ => 1 - ε) fun _ => ε) (alone 0) := by
    rw [hδ, sub_sub_cancel]
    positivity
  exact ⟨ε, ⟨h0, h1⟩, hδ0, (mul_lt_mul_of_pos_right hε hδ0).trans_le hv⟩

end Percolation.Network
