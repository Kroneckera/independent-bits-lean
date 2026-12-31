/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.ThreePoint.Entropy.FanSharp
public import Percolation.ThreePoint.Laws.PathLaw

/-!
# Three-terminal entropy monitors

An entropy estimate bounds a positive response, while fans realize arbitrarily large
covariance-to-defect ratios. Root bonds preserve a lower bound for the ratio.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions

namespace Percolation

/-- **Entropy monitor threshold**: on `bondClosure (Fin 3)`, if `0 < t ≤ 1 / 4` and
`0 < t * rootCov μ 0 1 2 - μ (alone 0)`, then `0 < μ (alone 0)` and
`t * rootCov μ 0 1 2 - μ (alone 0) ≤ exp (-1 / (4 * t))`. -/
theorem entropy_monitor_bound {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4)
    (hpos : 0 < t * rootCov μ 0 1 2 - μ (alone 0)) :
    0 < μ (alone 0) ∧ t * rootCov μ 0 1 2 - μ (alone 0) ≤ Real.exp (-(1 / (4 * t))) := by
  have hD_nn : 0 ≤ μ (alone 0) :=
    (bondClosure_subset_simplex hμ).1 (alone 0)
  have hent := rootCov_le_four_negMulLog hμ (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hD_pos : 0 < μ (alone 0) := by
    rcases hD_nn.eq_or_lt with h0 | hpos'
    · rw [← h0, Real.negMulLog_zero, mul_zero] at hent
      have : t * rootCov μ 0 1 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hent
      linarith
    · exact hpos'
  refine ⟨hD_pos, ?_⟩
  set D := μ (alone 0)
  set x0 := Real.exp (-1 - 1 / (4 * t))
  have hx0_pos : 0 < x0 := Real.exp_pos _
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx0_pos hD_pos)
  rw [Real.log_div hx0_pos.ne' hD_pos.ne', Real.log_exp] at hlog
  -- `-log D ≤ 1 / (4 * t) + x0 / D`
  have hneglog : -Real.log D ≤ 1 / (4 * t) + x0 / D := by linarith
  have hmul : 4 * t * (D * (-Real.log D)) ≤ 4 * t * (D * (1 / (4 * t) + x0 / D)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hneglog hD_pos.le) (by positivity)
  have hrhs : 4 * t * (D * (1 / (4 * t) + x0 / D)) = D + 4 * t * x0 := by
    field_simp [ht0.ne', hD_pos.ne']
  have hnegMul : Real.negMulLog D = D * (-Real.log D) := by
    rw [Real.negMulLog]; ring
  have h1 : t * rootCov μ 0 1 2 - D ≤ 4 * t * x0 := by
    have hmul' := mul_le_mul_of_nonneg_left hent ht0.le
    rw [hnegMul] at hmul'
    linarith only [hmul', hmul, hrhs]
  have hx0_le : x0 ≤ Real.exp (-(1 / (4 * t))) :=
    Real.exp_le_exp.2 (by linarith)
  have h4t : 4 * t * x0 ≤ 1 * Real.exp (-(1 / (4 * t))) :=
    mul_le_mul (by linarith) hx0_le hx0_pos.le (by norm_num)
  linarith

/-- Masses of the join of a three-terminal law `μ` with the law of one hyperedge `{i, j}` of
probability `p`, where `k` is the third terminal: `alone i` and `alone j` are scaled by `1 - p`,
`alone k` gains `p μ ⊥`, and `⊤` gains `p (μ (alone i) + μ (alone j))`. -/
private theorem lawJoin_hyperedgeLaw_pair_masses {μ : Setoid (Fin 3) → ℝ} (hsum : ∑ π, μ π = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : ℝ) :
    lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) ⊤ =
        μ ⊤ + p * (μ (alone i) + μ (alone j)) ∧
      lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) (alone i) = (1 - p) * μ (alone i) ∧
      lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) (alone j) = (1 - p) * μ (alone j) ∧
      lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) (alone k) = μ (alone k) + p * μ ⊥ := by
  have hE : ∀ π : Setoid (Fin 3), hyperedgeLaw ({i, j} : Finset (Fin 3)) p π =
      p * (if alone k = π then 1 else 0) + (1 - p) * if ⊥ = π then 1 else 0 := fun π => by
    rw [hyperedgeLaw_apply, coe_pair, block_pair_fin_three hij hik hjk]
  have hki : alone k ≠ alone i := alone_fin_three_injective.ne hik.symm
  have hkj : alone k ≠ alone j := alone_fin_three_injective.ne hjk.symm
  have hb : hyperedgeLaw ({i, j} : Finset (Fin 3)) p ⊥ = 1 - p := by
    rw [hE, ite_eq_right (alone_fin_three_ne_bot k), ite_eq_left rfl]
    ring
  have hai : hyperedgeLaw ({i, j} : Finset (Fin 3)) p (alone i) = 0 := by
    rw [hE, ite_eq_right hki, ite_eq_right (alone_fin_three_ne_bot i).symm]
    ring
  have haj : hyperedgeLaw ({i, j} : Finset (Fin 3)) p (alone j) = 0 := by
    rw [hE, ite_eq_right hkj, ite_eq_right (alone_fin_three_ne_bot j).symm]
    ring
  have hak : hyperedgeLaw ({i, j} : Finset (Fin 3)) p (alone k) = p := by
    rw [hE, ite_eq_left rfl, ite_eq_right (alone_fin_three_ne_bot k).symm]
    ring
  have hi : lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) (alone i) =
      (1 - p) * μ (alone i) := by
    rw [lawJoin_fin_three_alone, hb, hai]
    ring
  have hj : lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) (alone j) =
      (1 - p) * μ (alone j) := by
    rw [lawJoin_fin_three_alone, hb, haj]
    ring
  have hk : lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) (alone k) =
      μ (alone k) + p * μ ⊥ := by
    rw [lawJoin_fin_three_alone, hb, hak]
    ring
  have hbot : lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) ⊥ = μ ⊥ * (1 - p) := by
    rw [lawJoin_apply_bot, hb]
  have htot : ∑ π, lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p) π = 1 := by
    rw [sum_lawJoin, hsum, sum_hyperedgeLaw, one_mul]
  have hμ : μ ⊤ + μ ⊥ + μ (alone i) + μ (alone j) + μ (alone k) = 1 :=
    (sum_setoid_fin_three_of_ne μ hij hik hjk).symm.trans hsum
  rw [sum_setoid_fin_three_of_ne (lawJoin μ (hyperedgeLaw ({i, j} : Finset (Fin 3)) p))
    hij hik hjk, hbot, hi, hj, hk] at htot
  exact ⟨by linear_combination htot - hμ, hi, hj, hk⟩

/-- Adding a root bond to one arm changes the covariance by an explicit correction. -/
theorem lawJoin_rootBond_rootCov {μ : Setoid (Fin 3) → ℝ} (hsum : ∑ π, μ π = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : ℝ) :
    let ν := lawJoin μ (hyperedgeLaw {i, j} p)
    ν (alone i) = (1 - p) * μ (alone i) ∧
    rootCov ν i j k = (1 - p) * (rootCov μ i j k + p * μ (alone i) * (1 - connProb μ i j)) := by
  dsimp only
  obtain ⟨hT, hi, hj, hk⟩ := lawJoin_hyperedgeLaw_pair_masses hsum hij hik hjk p
  have hμ := (sum_setoid_fin_three_of_ne μ hij hik hjk).symm.trans hsum
  refine ⟨hi, ?_⟩
  rw [rootCov_fin_three _ hij hik hjk, rootCov_fin_three μ hij hik hjk,
    connProb_fin_three μ hij hik hjk, hT, hj, hk]
  linear_combination (-p * (μ ⊤ + p * μ (alone i) + μ (alone j))) * hμ

/-- A fan with covariance-to-defect ratio greater than any prescribed real number. -/
theorem exists_bondLaw_fan_ratio_gt (C : ℝ) :
    ∃ ν ∈ bondLaws (Fin 3), 0 < ν (alone 0) ∧ C * ν (alone 0) < rootCov ν 0 1 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨ε, hε, hD, hcov⟩ := Network.exists_lt_rootCov_termLaw_fan m (by linarith)
  refine ⟨_, (Network.fan m).termLaw_mem_bondLaws (Network.isBond_fan m) Sum.inl
    (Sum.forall.2 ⟨fun _ =>
      by simp only [Sum.elim_inl]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩,
      fun _ => by simp only [Sum.elim_inr]; exact ⟨hε.1.le, hε.2.le⟩⟩), hD, hcov⟩

end Percolation
