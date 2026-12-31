/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.ThreePoint.Laws.Series
public import Percolation.Tools.Analysis.NegMulLog

/-!
# The covariance gadget

Outline: `GUIDE.md` §7.6 and §7.8.

`covarianceGadget`: for every `Q < 1` and `M > 0` there is a law of a finite bond network with
`P(0 ∼ 1) ≥ Q` and `P(0 ∼ 2) ≥ Q` whose root covariance `v` is small, `v ≤ 1 / M`, but large
compared with the defect `δ`: `M δ ≤ v`. So the two connections of the root can be correlated at
almost no cost.

The network is a series of fair pairs of edges, whose covariance is known
(`rootCov_seriesPow_twoEdgeLaw`): `v / δ` grows linearly with their number, while `v → 0` by the
entropy bound (`rootCov_le_four_negMulLog`). At both ends a sure edge `{1, 2}` with an edge `{0, 2}`
of probability `Q` is attached in series, which makes the connections likely.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

/-- The covariance of `j + 1` fair pairs of edges in series is at least `(j + 1) / 3` times the
defect. -/
private theorem fair_seriesPow_ge (j : ℕ) :
    ((j : ℝ) + 1) / 3 * seriesPow (twoEdgeLaw (1 / 2) (1 / 2)) j (alone 0) ≤
      rootCov (seriesPow (twoEdgeLaw (1 / 2) (1 / 2)) j) 0 1 2 := by
  rw [rootCov_seriesPow_twoEdgeLaw (by norm_num), seriesPow_alone_zero, twoEdgeLaw_alone_zero,
    mul_comm]
  have h0 : (0 : ℝ) ≤ (1 / 2 * (1 - 1 / 2)) ^ (j + 1) := by positivity
  have h1 : ((1 : ℝ) / 2 * (1 - 1 / 2)) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine mul_le_mul_of_nonneg_left ?_ h0
  have h2 : (0 : ℝ) ≤ 1 / 2 * (1 / 2) ^ 2 * (1 - (1 / 2 * (1 - 1 / 2)) ^ (j + 1)) /
      (1 - 1 / 2 * (1 - 1 / 2)) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 h1)) (sq_nonneg _)
  linarith

/-- The algebraic core of the lower bound `M μ(0) ≤ rootCov μ`: with `d = F(0)`, `t ≥ 3 (M + 2)`
and `v ≥ t d / 3`, one gets `M d ≤ v + d Q' (2 - p - q)` when `Q' p ≤ 1` and `q Q' ≤ 1`. -/
private theorem gadget_lower_core {Q' M t d v p q : ℝ} (hQ' : 0 ≤ Q') (hd : 0 ≤ d)
    (ht : 3 * (M + 2) ≤ t) (hv : t / 3 * d ≤ v) (hp : Q' * p ≤ 1) (hq : q * Q' ≤ 1) :
    M * d ≤ v + d * Q' * (2 - p - q) := by
  have hc : M + 2 ≤ t / 3 := by linarith only [ht]
  have h1 : (M + 2) * d ≤ t / 3 * d := mul_le_mul_of_nonneg_right hc hd
  have h2 : d * (Q' * p) ≤ d * 1 := mul_le_mul_of_nonneg_left hp hd
  have h3 : d * (q * Q') ≤ d * 1 := mul_le_mul_of_nonneg_left hq hd
  have h4 : 0 ≤ d * Q' := mul_nonneg hd hQ'
  linarith only [h1, h2, h3, h4, hv]

/-- **Large covariance at a negligible defect.** For every `Q < 1` and every `M > 0` there is a law
of a finite bond network with `P(0 ∼ 1) ≥ Q`, `P(0 ∼ 2) ≥ Q`, positive defect `δ`, and
`M δ ≤ v ≤ 1 / M`. It is a fan with a sure edge `{1, 2}` and an edge `{0, 2}` of probability `Q`
attached in series at both ends. -/
theorem covarianceGadget {Q M : ℝ} (hQ : Q < 1) (hM : 0 < M) :
    ∃ μ ∈ bondLaws (Fin 3), Q ≤ connProb μ 0 1 ∧ Q ≤ connProb μ 0 2 ∧ 0 < μ (alone 0) ∧
      M * μ (alone 0) ≤ rootCov μ 0 1 2 ∧ rootCov μ 0 1 2 ≤ 1 / M := by
  obtain ⟨Q', hQ'⟩ : ∃ q : ℝ, q = max Q 0 := ⟨_, rfl⟩
  have hQQ : Q ≤ Q' := by rw [hQ']; exact le_max_left _ _
  have hQ'0 : 0 ≤ Q' := by rw [hQ']; exact le_max_right _ _
  have hQ'1 : Q' < 1 := by rw [hQ']; exact max_lt hQ zero_lt_one
  have ha0 : 0 < 1 - Q' := by linarith only [hQ'1]
  -- a power of `1/2` below `1 / (8 M)`, at an index beyond `3 (M + 2)`
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one
    (one_div_pos.2 (by linarith only [hM]) : (0 : ℝ) < 1 / (8 * M)) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (M + 2))
  obtain ⟨j, hjk, hjn⟩ : ∃ j : ℕ, k ≤ j ∧ n₀ ≤ j :=
    ⟨n₀ + k, Nat.le_add_left _ _, Nat.le_add_right _ _⟩
  have hjM : 3 * (M + 2) ≤ (j : ℝ) + 1 := by
    have hkj : (k : ℝ) ≤ j := by exact_mod_cast hjk
    linarith only [hk, hkj]
  have hsmall : (1 / 2 : ℝ) ^ (j + 1) < 1 / (8 * M) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hn₀
  obtain ⟨F, hFdef⟩ : ∃ F : Setoid (Fin 3) → ℝ,
      F = seriesPow (twoEdgeLaw (1 / 2) (1 / 2)) j := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : Setoid (Fin 3) → ℝ, X = lawSeries (twoEdgeLaw 1 Q') F :=
    ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ : Setoid (Fin 3) → ℝ, μ = lawSeries X (twoEdgeLaw 1 Q') :=
    ⟨_, rfl⟩
  have hspM : twoEdgeLaw 1 Q' ∈ bondLaws (Fin 3) :=
    twoEdgeLaw_mem_bondLaws ⟨by norm_num, by norm_num⟩ ⟨hQ'0, hQ'1.le⟩
  have hsp_sum : ∑ π, twoEdgeLaw 1 Q' π = 1 := sum_twoEdgeLaw 1 Q'
  have hsp_alone : twoEdgeLaw 1 Q' (alone 0) = 1 - Q' := by
    rw [twoEdgeLaw_alone_zero, one_mul]
  have hsp_p : connProb (twoEdgeLaw 1 Q') 0 1 = Q' := by
    rw [connProb_twoEdgeLaw_zero_one, one_mul]
  have hsp_q : connProb (twoEdgeLaw 1 Q') 0 2 = Q' := connProb_twoEdgeLaw_zero_two 1 Q'
  have hsp_v : rootCov (twoEdgeLaw 1 Q') 0 1 2 = Q' * (1 - Q') := by
    rw [rootCov_twoEdgeLaw, one_mul]
  have hU : twoEdgeLaw (1 / 2) (1 / 2) ∈ bondLaws (Fin 3) :=
    twoEdgeLaw_mem_bondLaws ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hF : F ∈ bondLaws (Fin 3) := by rw [hFdef]; exact seriesPow_mem_bondLaws hU j
  have hF_sum : ∑ π, F π = 1 := by rw [hFdef]; exact sum_seriesPow (sum_twoEdgeLaw _ _) j
  have hF_alone : F (alone 0) = (1 / 2) ^ (j + 1) * (1 / 2) ^ (j + 1) := by
    rw [hFdef, seriesPow_alone_zero, twoEdgeLaw_alone_zero, ← mul_pow]
    norm_num
  have hF_pos : 0 < F (alone 0) := by rw [hF_alone]; positivity
  have hvF : ((j : ℝ) + 1) / 3 * F (alone 0) ≤ rootCov F 0 1 2 := hFdef ▸ fair_seriesPow_ge j
  have hX_mem : X ∈ bondLaws (Fin 3) := by rw [hXdef]; exact lawSeries_mem_bondLaws hspM hF
  have hX_sum : ∑ π, X π = 1 := by rw [hXdef, sum_lawSeries, hsp_sum, hF_sum, one_mul]
  have hX_alone : X (alone 0) = (1 - Q') * F (alone 0) := by
    rw [hXdef, lawSeries_alone_zero, hsp_alone]
  have hX_nonneg : 0 ≤ X (alone 0) := by rw [hX_alone]; exact mul_nonneg ha0.le hF_pos.le
  have hXq := connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hX_mem) 0 2
  have hFp := connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hF) 0 1
  have hX_p : Q' ≤ connProb X 0 1 := by
    rw [hXdef, connProb_lawSeries_zero_one hF_sum, hsp_p, hsp_alone]
    linarith only [mul_nonneg ha0.le hFp.1]
  have hμ_mem : μ ∈ bondLaws (Fin 3) := by
    rw [hμdef]; exact lawSeries_mem_bondLaws hX_mem hspM
  have hμ_p : Q ≤ connProb μ 0 1 := by
    rw [hμdef, connProb_lawSeries_zero_one hsp_sum, hsp_p]
    linarith only [hX_p, hQQ, mul_nonneg hX_nonneg hQ'0]
  have hμ_q : Q ≤ connProb μ 0 2 := by
    rw [hμdef, connProb_lawSeries_zero_two hX_sum, hsp_q, hsp_alone]
    linarith only [hQQ, mul_nonneg ha0.le hXq.1]
  have hμ_alone : μ (alone 0) = (1 - Q') ^ 2 * F (alone 0) := by
    rw [hμdef, lawSeries_alone_zero, hX_alone, hsp_alone]
    ring
  have hvX : rootCov X 0 1 2 = Q' * (1 - Q') * F (alone 0) + rootCov F 0 1 2 * (1 - Q') -
      Q' * connProb F 0 1 * (1 - Q') * F (alone 0) := by
    rw [hXdef, rootCov_lawSeries hsp_sum hF_sum, hsp_v, hsp_alone, hsp_q]
  have hvμ : rootCov μ 0 1 2 = (1 - Q') ^ 2 * (rootCov F 0 1 2 +
      F (alone 0) * Q' * (2 - connProb F 0 1 - connProb X 0 2)) := by
    rw [hμdef, rootCov_lawSeries hX_sum hsp_sum, hsp_alone, hsp_v, hsp_p, hX_alone, hvX]
    ring
  have hpF1 : Q' * connProb F 0 1 ≤ 1 := (mul_le_of_le_one_left hFp.1 hQ'1.le).trans hFp.2
  have hqX1 : connProb X 0 2 * Q' ≤ 1 :=
    (mul_le_of_le_one_right hXq.1 hQ'1.le).trans hXq.2
  have hkey := gadget_lower_core hQ'0 hF_pos.le hjM hvF hpF1 hqX1
  have hμ_pos : 0 < μ (alone 0) := by
    rw [hμ_alone]; exact mul_pos (pow_pos ha0 2) hF_pos
  have hs0 : 0 < (1 / 2 : ℝ) ^ (j + 1) := by positivity
  have hδle : μ (alone 0) ≤ (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
    rw [hμ_alone, hF_alone]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha0.le (sub_le_self 1 hQ'0))
  -- `v ≤ 4 δ log (1 / δ) ≤ 8 √δ`
  have hv_up : rootCov μ 0 1 2 ≤ 8 * (1 / 2) ^ (j + 1) := by
    have h1 := rootCov_le_four_negMulLog (subset_closure hμ_mem) (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    have h2 := negMulLog_le_two_mul_sqrt hμ_pos.le
    have h3 := (Real.sqrt_le_left hs0.le).2 (hδle.trans_eq (sq _).symm)
    linarith only [h1, h2, h3]
  have hlow : M * μ (alone 0) ≤ rootCov μ 0 1 2 := by
    rw [hμ_alone, hvμ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
  have e8 : 8 * (1 / (8 * M)) = 1 / M := by field_simp [hM.ne']
  exact ⟨μ, hμ_mem, hμ_p, hμ_q, hμ_pos, hlow,
    hv_up.trans ((mul_le_mul_of_nonneg_left hsmall.le (by norm_num)).trans_eq e8)⟩

end Percolation
