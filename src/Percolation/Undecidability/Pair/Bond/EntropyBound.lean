/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Law.JoinTrace
public import Percolation.Law.TwoAnchor
public import Percolation.ThreePoint.Entropy.Basic

/-!
# Entropy bound for two anchors

Read a three-terminal defect and root covariance on the trace at `c, b, i`. A tangent bound
for the logarithm eliminates the defect from the two-anchor inequality. The resulting estimate
forces an exponentially small response whenever the pair monitor is positive.
See `GUIDE.md` §10, pair probabilities of bond laws.
-/

@[expose] public section

open Real
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {T : Type*} [Finite T]

/-- The defect on the trace at `c, b, i` is exactly the probability of hitting only `b`. -/
theorem alone_zero_lawComap (μ : Setoid T → ℝ) (b c i : T) :
    lawComap ![c, b, i] μ (alone 0) = twoAnchorDelta μ b c i := by
  rw [lawComap_apply_eq_lawProb, twoAnchorDelta_def]
  congr 1
  ext σ
  change σ.comap ![c, b, i] = alone 0 ↔ σ i b ∧ ¬σ b c
  rw [setoid_fin_three_eq_alone_iff (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  exact and_congr (σ.comm' (x := b) (y := i)) (not_congr (σ.comm' (x := c) (y := b)))

/-- The residual is the sum of root covariance and defect in three-terminal coordinates. -/
theorem twoAnchorX_eq_cov_add (μ : Setoid T → ℝ) (b c i : T) :
    twoAnchorX μ b c i = rootCov (lawComap ![c, b, i] μ) 0 1 2 + twoAnchorDelta μ b c i := by
  let ν := lawComap ![c, b, i] μ
  have h : connProb μ i b = ν ⊤ + ν (alone 0) := by
    have e := connProb_fin_three ν (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
    rw [show connProb ν 2 1 = connProb μ i b from connProb_lawComap _ _ 2 1] at e
    exact e
  rw [twoAnchorX_def, rootCov_def, connProb_lawComap, connProb_lawComap, h,
    ← alone_zero_lawComap, connProb_comm μ b c, connProb_comm μ i c]
  change ν ⊤ + ν (alone 0) - connProb μ c b * connProb μ c i =
    ν ⊤ - connProb μ c b * connProb μ c i + ν (alone 0)
  ring

/-- A positive residual can be compared to its defect by taking the tangent to `log` at
`x / 8`. This avoids inverting the entropy function. -/
private theorem residual_le_of_entropy {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ)
    (he : x - δ ≤ 4 * negMulLog δ) : x ≤ δ * (12 + 8 * log (1 / x)) := by
  obtain rfl | hδ := hδ.eq_or_lt
  · rw [negMulLog_zero, mul_zero, sub_zero] at he
    exact (hx.not_ge he).elim
  have h₈ : log 8 ≤ 9 / 4 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  have h := log_le_sub_one_of_pos (show 0 < x / 8 / δ by positivity)
  rw [log_div (by positivity) hδ.ne', log_div hx.ne' (by norm_num)] at h
  have ht := mul_le_mul_of_nonneg_right h hδ.le
  rw [sub_mul _ 1, div_mul_cancel₀ _ hδ.ne'] at ht
  rw [negMulLog] at he
  rw [one_div, log_inv]
  linarith only [ht, he, mul_le_mul_of_nonneg_right h₈ hδ.le]

/-- Each residual belongs to the unit interval on the bond closure. -/
theorem twoAnchorX_mem_Icc {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) (b c i : T) :
    twoAnchorX μ b c i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := connProb_mem_Icc_of_mem_bondClosure hμ
  exact ⟨twoAnchorX_nonneg (bondClosure_subset_closure_finiteImageLaws T hμ) b c i,
    (sub_le_self _ (mul_nonneg (h b c).1 (h i c).1)).trans (h i b).2⟩

private theorem defect_mul_residual_le {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) (b c i j : T) :
    twoAnchorDelta μ b c i * twoAnchorX μ b c j ≤
      (1 - connProb μ b c) * twoAnchorY μ c i j := by
  have hf := bondClosure_subset_closure_finiteImageLaws T hμ
  have hd := sub_nonneg.mpr (connProb_mem_Icc_of_mem_bondClosure hμ b c).2
  have hF := mul_nonneg hd (twoAnchorDiagBlock_nonneg hf b c i j)
  exact (le_max_left _ _).trans ((max_le_twoAnchor_rhs hf b c i j).trans
    ((le_add_of_nonneg_right hF).trans
      (twoAnchor_defect_ineq (closure_mono (bondLaws_subset_hyperLaws T) hμ) b c i j)))

/-- **Two-anchor entropy bound.** The product of the two residuals is controlled by the
pair excess times a logarithm of the first residual. Labels need not be distinct. -/
theorem twoAnchor_entropy_bound {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) {b c i j : T}
    (hx : 0 < twoAnchorX μ b c i) :
    twoAnchorX μ b c i * twoAnchorX μ b c j ≤
      (1 - connProb μ b c) * twoAnchorY μ c i j * (12 + 8 * log (1 / twoAnchorX μ b c i)) := by
  have hν := lawComap_mem_bondClosure (![c, b, i] : Fin 3 → T) hμ
  have he := rootCov_le_four_negMulLog hν (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  rw [alone_zero_lawComap] at he
  have hδ := twoAnchorDelta_nonneg (bondClosure_subset_closure_finiteImageLaws T hμ) b c i
  have hxδ := residual_le_of_entropy hx hδ (by rwa [twoAnchorX_eq_cov_add, add_sub_cancel_right])
  have hl := log_nonneg ((one_le_div hx).2 (twoAnchorX_mem_Icc hμ b c i).2)
  refine (mul_le_mul_of_nonneg_right hxδ (twoAnchorX_mem_Icc hμ b c j).1).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (defect_mul_residual_le hμ b c i j) (by positivity)

/-- A version depending only on the product `p` of the two residuals and the excess `y`.
The bound `p ≤ y (12 + 8 log (1 / p))` also applies when the two residuals are unequal. -/
theorem pairMonitor_entropy {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) {b c i j : T}
    (hp : 0 < twoAnchorX μ b c i * twoAnchorX μ b c j) :
    let p := twoAnchorX μ b c i * twoAnchorX μ b c j
    p ≤ twoAnchorY μ c i j * (12 + 8 * log (1 / p)) := by
  have hi := twoAnchorX_mem_Icc hμ b c i
  have hj := twoAnchorX_mem_Icc hμ b c j
  have hx := pos_of_mul_pos_left hp hj.1
  have hy := twoAnchorY_nonneg (bondClosure_subset_closure_finiteImageLaws T hμ) c i j
  have hl := log_nonneg ((one_le_div hx).2 hi.2)
  have hlog := log_le_log (one_div_pos.mpr hx)
    (one_div_le_one_div_of_le hp (mul_le_of_le_one_right hi.1 hj.2))
  have ht := sub_le_self 1 (connProb_mem_Icc_of_mem_bondClosure hμ b c).1
  exact (twoAnchor_entropy_bound hμ (j := j) hx).trans (mul_le_mul
    (mul_le_of_le_one_left hy ht) (by gcongr) (by positivity) hy)

private theorem lt_exp_of_residual {p y u : ℝ} (hp : 0 < p) (hu : 0 < u) (hu' : u ≤ 1 / 24)
    (hy : 0 ≤ y) (h : y < u * p) (he : p ≤ y * (12 + 8 * log (1 / p))) :
    p < exp (-(1 / (16 * u))) := by
  have hf := pos_of_mul_pos_right (hp.trans_le he) hy
  have hl : 1 < u * (12 + 8 * log (1 / p)) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_one, ← mul_assoc, mul_comm p u]
    exact he.trans_lt (mul_lt_mul_of_pos_right h hf)
  rw [one_div, log_inv] at hl
  rw [← log_lt_iff_lt_exp hp, lt_neg, div_lt_iff₀ (by positivity)]
  linarith only [hl, hu']

/-- **Pair-monitor threshold.** A positive response at scale `0 < u ≤ 1 / 24` is bounded
by the product of the residuals, itself strictly smaller than `exp (-1 / (16 u))`. -/
theorem pairMonitor_threshold {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ bondClosure (Fin 4))
    {u : ℝ} (hu0 : 0 < u) (hu24 : u ≤ 1 / 24)
    (hpos : 0 < u * (twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3) - twoAnchorY μ 0 2 3) :
    0 < twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 ∧
      u * (twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3) - twoAnchorY μ 0 2 3 ≤
        twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 ∧
      twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 < exp (-(1 / (16 * u))) := by
  have hy := twoAnchorY_nonneg (bondClosure_subset_closure_finiteImageLaws _ hμ) 0 2 3
  have h := sub_pos.mp hpos
  have hp := pos_of_mul_pos_right (hy.trans_lt h) hu0.le
  exact ⟨hp, (sub_le_self _ hy).trans (mul_le_of_le_one_left hp.le (hu24.trans (by norm_num))),
    lt_exp_of_residual hp hu0 hu24 hy h (pairMonitor_entropy hμ hp)⟩

end Percolation.BondPair
