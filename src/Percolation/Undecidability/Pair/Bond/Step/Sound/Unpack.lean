/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Chart

/-!
# Bounds from the strict chart comparison

Separate the fixed tests from the value of the input polynomial. The tolerance pays for
both rare old contacts and the loss in matrix inversion. See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open PosetLaws BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate

variable {G : StepGeom} {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw}

/-- The fixed part of a passing chart on a bond law. -/
structure Checks (T : StepTemplate G) (ε : ℚ) (μ : G.PreLaw) : Prop extends T.ChartDomain μ where
  /-- Law of the enlarged network. -/
  bond : μ ∈ bondLaws (Fin G.n₀)
  /-- Positive rational tolerance factor. -/
  pos : 0 < ε
  /-- Fixed comparisons fit within the budget. -/
  fixed : T.fixedSum ε μ < 1

private theorem rateSum_nonneg : 0 ≤ T.rateSum μ := by unfold rateSum; positivity

private theorem residual_nonneg :
    0 ≤ (T.pathError μ + ∑ w, T.calibration μ w ^ 2) / T.tolerance ε μ ^ 2 :=
  div_nonneg (add_nonneg (T.pathError_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    (sq_nonneg _)

private theorem sideSum_nonneg : 0 ≤ G.sideSum μ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => G.sideRatio_nonneg _ _ _

private theorem endSum_nonneg : 0 ≤ G.endSum μ := sum_nonneg fun _ _ => sq_nonneg _

private theorem fixedSum_nonneg : 0 ≤ T.fixedSum ε μ :=
  add_nonneg (add_nonneg (add_nonneg sideSum_nonneg endSum_nonneg) rateSum_nonneg) residual_nonneg

variable {D : ℕ} {P : PolyList (MargVar G.msIn)}

/-- Discarding the last comparison leaves the fixed tests. -/
theorem PassesChart.checks (h : T.PassesChart ε D P μ) (hε : 0 < ε)
    (hμ : μ ∈ bondLaws (Fin G.n₀)) : T.Checks ε μ :=
  ⟨h.toChartDomain, hμ, hε, lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h.budget⟩

private theorem lt_of_sq_lt_sq {a b : ℝ} (hs : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b :=
  (le_abs_self a).trans_lt (abs_lt_of_sq_lt_sq hs hb)

private theorem value_bound {v x : ℝ} (hv : 0 < v) (h : 4 * (v - x) ^ 2 / v ^ 2 < 1) :
    v / 2 < x := by
  have hs := (div_lt_one (sq_pos_of_pos hv)).mp h
  have hh : 2 * (v - x) < v :=
    lt_of_sq_lt_sq (by rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact hs) hv.le
  linarith only [hh]

/-- The normalized estimate exceeds half the positive value leaf. -/
theorem PassesChart.half_lt (h : T.PassesChart ε D P μ) :
    G.valLeaf μ / 2 < P.eval (T.evalMargHat μ) / (normScale D P : ℝ) :=
  value_bound h.val_pos (lt_of_le_of_lt (le_add_of_nonneg_left fixedSum_nonneg) h.budget)

namespace Checks

variable (h : T.Checks ε μ)
include h

/-- The scale is a probability. -/
theorem tau_mem : G.tau μ ∈ Set.Icc (0 : ℝ) 1 :=
  connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ h.bond) _ _

/-- The value leaf is at most one. -/
theorem val_le_one : G.valLeaf μ ≤ 1 :=
  (connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ h.bond) _ _).2

/-- The product of the old pair readings is at most one. -/
theorem prod_le_one : G.p0Val μ ≤ 1 := by
  have hp := connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ h.bond)
  exact prod_le_one₀ (fun _ _ => (hp _ _).1) fun _ _ => (hp _ _).2

/-- The tolerance is positive. -/
theorem tol_pos : 0 < T.tolerance ε μ := h.tolerance_pos h.pos

/-- Smallness relative to the cube of the scale. -/
theorem tol_le_cube : T.tolerance ε μ ≤ ε * G.tau μ ^ 3 := by
  have hε := Rat.cast_pos (K := ℝ) |>.mpr h.pos
  have hp := h.prod_pos
  have hv := h.val_pos
  have ht := h.tau_pos
  unfold tolerance
  dsimp only
  refine (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀
    (le_add_of_nonneg_left zero_le_one) (by positivity))).trans ?_
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) h.prod_le_one).trans
    (mul_le_of_le_one_right hε.le h.val_le_one)) (by positivity)

/-- The tolerance is at most the rational parameter. -/
theorem tol_le : T.tolerance ε μ ≤ (ε : ℝ) :=
  h.tol_le_cube.trans (mul_le_of_le_one_right (Rat.cast_pos.mpr h.pos).le
    (pow_le_one₀ h.tau_pos.le h.tau_mem.2))

/-- The scale that will remain after eliminating the two rare contacts. -/
noncomputable def loss (T : StepTemplate G) (ε : ℚ) (μ : G.PreLaw) :=
  (ε : ℝ) * G.valLeaf μ * |T.det (G.tau μ)|

/-- The remaining error scale is nonnegative. -/
theorem loss_nonneg : 0 ≤ loss T ε μ :=
  mul_nonneg (mul_nonneg (Rat.cast_pos.mpr h.pos).le h.val_pos.le) (abs_nonneg _)

omit h in
private theorem det_factor_le (d : ℝ) : d ^ 2 / (1 + d ^ 2) ≤ |d| := by
  rw [← sq_abs, div_le_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (|d| - 1)]) (abs_nonneg _)

/-- The tolerance contains one factor of both the pair product and the cubed scale. -/
theorem tol_le_loss_mul :
    T.tolerance ε μ ≤ loss T ε μ * G.p0Val μ * G.tau μ ^ 3 := by
  have hε : 0 < (ε : ℝ) := Rat.cast_pos.mpr h.pos
  have hp := h.prod_pos
  have hv := h.val_pos
  have ht := h.tau_pos
  unfold tolerance loss
  dsimp only
  exact (mul_le_mul_of_nonneg_left (det_factor_le _) (by positivity)).trans_eq (by ring)

/-- The tolerance pays for the loss of the pair product. -/
theorem tol_le_loss_prod : T.tolerance ε μ ≤ loss T ε μ * G.p0Val μ :=
  h.tol_le_loss_mul.trans (mul_le_of_le_one_right (mul_nonneg h.loss_nonneg h.prod_pos.le)
    (pow_le_one₀ h.tau_pos.le h.tau_mem.2))

/-- The tolerance pays for the loss of the cubed scale. -/
theorem tol_le_loss_cube : T.tolerance ε μ ≤ loss T ε μ * G.tau μ ^ 3 :=
  h.tol_le_loss_mul.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right h.loss_nonneg h.prod_le_one) (pow_nonneg h.tau_pos.le _))

/-- The tolerance is bounded by the scale left after either contact loss. -/
theorem tol_le_loss : T.tolerance ε μ ≤ loss T ε μ :=
  h.tol_le_loss_prod.trans (mul_le_of_le_one_right h.loss_nonneg h.prod_le_one)

private theorem fixed_left : G.sideSum μ + G.endSum μ + T.rateSum μ < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_right residual_nonneg) h.fixed

private theorem side_end : G.sideSum μ + G.endSum μ < 1 :=
  lt_of_le_of_lt (le_add_of_nonneg_right rateSum_nonneg) h.fixed_left

/-- Bound on the reading between the endpoints of any arm. -/
theorem end_lt (a : G.PPath) : connProb μ (G.quad a 0) (G.quad a 3) < 1 / 32 := by
  have hs : G.endSum μ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left sideSum_nonneg) h.side_end
  unfold StepGeom.endSum at hs
  have ht := (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ a)).trans_lt hs
  have hl := lt_of_sq_lt_sq (ht.trans_eq (one_pow 2).symm) zero_le_one
  linarith only [hl]

/-- Each side comparison has cost below one. -/
theorem side_lt (a : G.PPath) {k : G.KStruct} (hk : k ∈ G.others a) : G.sideRatio μ a k < 1 := by
  have hs : G.sideSum μ < 1 := lt_of_le_of_lt (le_add_of_nonneg_right endSum_nonneg) h.side_end
  exact (single_le_sum (fun j _ => G.sideRatio_nonneg μ a j) hk).trans_lt
    ((single_le_sum (fun b _ => sum_nonneg fun j _ => G.sideRatio_nonneg μ b j)
      (mem_univ a)).trans_lt hs)

/-- Every nominal star has total rate below a quarter of the old pair product. -/
theorem rate_lt (w : G.Center) : 4 * ∑ i, T.rate w (G.tau μ) i < G.p0Val μ := by
  have hr : T.rateSum μ < 1 := lt_of_le_of_lt
    (le_add_of_nonneg_left (add_nonneg sideSum_nonneg endSum_nonneg)) h.fixed_left
  have hs := (div_lt_one (sq_pos_of_pos h.prod_pos)).mp hr
  exact lt_of_sq_lt_sq ((single_le_sum (fun v _ => sq_nonneg (4 * ∑ i, T.rate v (G.tau μ) i))
    (mem_univ w)).trans_lt hs) h.prod_pos.le

private theorem residual_lt :
    T.pathError μ + ∑ w, T.calibration μ w ^ 2 < T.tolerance ε μ ^ 2 :=
  (div_lt_one (sq_pos_of_pos h.tol_pos)).mp (lt_of_le_of_lt (le_add_of_nonneg_left
    (add_nonneg (add_nonneg sideSum_nonneg endSum_nonneg) rateSum_nonneg)) h.fixed)

/-- The path residual norm fits inside the tolerance. -/
theorem sqrt_lt : Real.sqrt (T.pathError μ) < T.tolerance ε μ :=
  (Real.sqrt_lt (T.pathError_nonneg _) h.tol_pos.le).mpr
    (lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) h.residual_lt)

/-- The signed calibration discrepancy is bounded above by the tolerance. -/
theorem calibration_lt (w : G.Center) : T.calibration μ w < T.tolerance ε μ := by
  have hs := lt_of_le_of_lt (le_add_of_nonneg_left (T.pathError_nonneg μ)) h.residual_lt
  exact lt_of_sq_lt_sq ((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ w)).trans_lt hs)
    h.tol_pos.le

end Checks

end Percolation.BondPair.StepTemplate
