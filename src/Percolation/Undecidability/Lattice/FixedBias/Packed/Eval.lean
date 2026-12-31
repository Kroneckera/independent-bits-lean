/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.SecondDifference
public import Percolation.Undecidability.Lattice.FixedBias.Packed.AxialRatio
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Defs

/-!
# Evaluation and calibration of station tests

Evaluate the rational forms at a kernel placement. The mixed ratio fixes the common
scale along any sequence whose first two stations have the prescribed limiting directions.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- A pair of distinct labels reads the kernel of their displacement, in either order. -/
theorem eval_pairVar_of_ne (E : KernelExpansion d K) {x : ℕ → Site d} {u v : ℕ}
    (huv : u ≠ v) : (pairVar u v).eval (pairReadingK K x) = K (x v - x u) := by
  unfold pairVar
  rw [ite_eq_right fun h => absurd h huv, RatForm.eval_var, pairReadingK]
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, ← E.kernel_neg, neg_sub]

/-- Translation to the anchor and a signed permutation preserve all pair readings. -/
theorem pairReadingK_translate_signedPerm (E : KernelExpansion d K)
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (x : ℕ → Site d) :
    pairReadingK K (fun k => Lattice.signedPerm σ ε (x k - x 0)) = pairReadingK K x := by
  ext e
  simp only [pairReadingK, ← map_sub, sub_sub_sub_cancel_right, E.signedPerm]

/-- Evaluation commutes with subtracting a rational constant from a defined form. -/
theorem eval_sub_const {V : Type*} {μ : V → ℝ} {a : RatForm V}
    (ha : a.Defined μ) (c : ℚ) : (a - .const c).eval μ = a.eval μ - (c : ℝ) := by
  rw [RatForm.eval_sub ha (RatForm.defined_const c), RatForm.eval_const]

/-- Evaluation commutes with subtracting one from a defined form. -/
theorem eval_sub_one {V : Type*} {μ : V → ℝ} {a : RatForm V}
    (ha : a.Defined μ) : (a - 1).eval μ = a.eval μ - 1 := by
  rw [RatForm.eval_sub ha RatForm.defined_one, RatForm.eval_one]

/-- Evaluation commutes with taking the complement of a defined form. -/
theorem eval_one_sub {V : Type*} {μ : V → ℝ} {a : RatForm V}
    (ha : a.Defined μ) : (1 - a).eval μ = 1 - a.eval μ := by
  rw [RatForm.eval_sub RatForm.defined_one ha, RatForm.eval_one]

/-- Station weights have no denominator to check. -/
theorem defined_aForm (x : ℕ → Site d) (i : ℕ) :
    (aForm i).Defined (pairReadingK K x) :=
  defined_pairVar _ _ _

/-- The value of a station weight is the kernel at its displacement from the anchor. -/
theorem eval_aForm (E : KernelExpansion d K) (x : ℕ → Site d) (i : ℕ) :
    (aForm i).eval (pairReadingK K x) = K (x (yLabel i) - x 0) :=
  eval_pairVar_of_ne E (by unfold yLabel; omega)

/-- The step ratio is defined away from its base label. -/
theorem defined_qForm (E : KernelExpansion d K) (x : ℕ → Site d) {r i u : ℕ}
    (huy : u ≠ yLabel (basePerm r i)) :
    (qForm r i u).Defined (pairReadingK K x) := by
  simp only [qForm, RatForm.defined_sub, RatForm.defined_one, RatForm.defined_div,
    defined_pairVar, true_and]
  rw [eval_pairVar_of_ne E huy]; exact (E.pos _).ne'

/-- The step response at a mark is one minus the ratio of the two kernel values. -/
theorem eval_qForm (E : KernelExpansion d K) (x : ℕ → Site d) {r i u : ℕ}
    (huz : u ≠ zLabel r i) (huy : u ≠ yLabel (basePerm r i)) :
    (qForm r i u).eval (pairReadingK K x) =
      1 - K (x (zLabel r i) - x u) / K (x (yLabel (basePerm r i)) - x u) := by
  have hd : (pairVar u (zLabel r i) / pairVar u (yLabel (basePerm r i))).Defined
      (pairReadingK K x) := by
    simp only [RatForm.defined_div, defined_pairVar, true_and]
    rw [eval_pairVar_of_ne E huy]; exact (E.pos _).ne'
  rw [qForm, eval_one_sub hd, RatForm.eval_div, eval_pairVar_of_ne E huz,
    eval_pairVar_of_ne E huy]

/-- The extra step ratio is defined away from the first station. -/
theorem defined_qStarForm (E : KernelExpansion d K) (x : ℕ → Site d) {r u : ℕ}
    (huy : u ≠ yLabel 0) :
    (qStarForm r u).Defined (pairReadingK K x) := by
  simp only [qStarForm, RatForm.defined_sub, RatForm.defined_one, RatForm.defined_div,
    defined_pairVar, true_and]
  rw [eval_pairVar_of_ne E huy]; exact (E.pos _).ne'

/-- The extra step response compares the extra mark to the first station. -/
theorem eval_qStarForm (E : KernelExpansion d K) (x : ℕ → Site d) {r u : ℕ}
    (huz : u ≠ zStarLabel r) (huy : u ≠ yLabel 0) :
    (qStarForm r u).eval (pairReadingK K x) =
      1 - K (x (zStarLabel r) - x u) / K (x (yLabel 0) - x u) := by
  have hd : (pairVar u (zStarLabel r) / pairVar u (yLabel 0)).Defined
      (pairReadingK K x) := by
    simp only [RatForm.defined_div, defined_pairVar, true_and]
    rw [eval_pairVar_of_ne E huy]; exact (E.pos _).ne'
  rw [qStarForm, eval_one_sub hd, RatForm.eval_div, eval_pairVar_of_ne E huz,
    eval_pairVar_of_ne E huy]

/-- The two denominators of the mixed calibration are positive. -/
theorem defined_sForm (E : KernelExpansion d K) (x : ℕ → Site d) {r : ℕ} (hr : 2 ≤ r) :
    (sForm r).Defined (pairReadingK K x) := by
  have hy0z0 : yLabel 0 ≠ zLabel r 0 := by unfold yLabel zLabel; omega
  have hjy1 : jLabel r ≠ yLabel 1 := by unfold jLabel zStarLabel zLabel yLabel; split_ifs <;> omega
  simp only [sForm, RatForm.defined_sub, RatForm.defined_one, RatForm.defined_div,
    RatForm.defined_mul, defined_pairVar, true_and, and_true, RatForm.eval_mul]
  rw [eval_pairVar_of_ne E hy0z0, eval_pairVar_of_ne E hjy1]
  exact (mul_pos (E.pos _) (E.pos _)).ne'

/-- The calibration is the cross ratio of the four station weights minus one. -/
private lemma eval_sForm (E : KernelExpansion d K) (x : ℕ → Site d) {r : ℕ} (hr : 2 ≤ r) :
    (sForm r).eval (pairReadingK K x) =
      K (x (yLabel 1) - x (yLabel 0)) * K (x (zLabel r 0) - x (jLabel r)) /
        (K (x (zLabel r 0) - x (yLabel 0)) * K (x (yLabel 1) - x (jLabel r))) - 1 := by
  have hy01 : yLabel 0 ≠ yLabel 1 := by unfold yLabel; omega
  have hjz0 : jLabel r ≠ zLabel r 0 := by unfold jLabel zStarLabel zLabel; split_ifs <;> omega
  have hy0z0 : yLabel 0 ≠ zLabel r 0 := by unfold yLabel zLabel; omega
  have hjy1 : jLabel r ≠ yLabel 1 := by unfold jLabel zStarLabel zLabel yLabel; split_ifs <;> omega
  have hd : (pairVar (yLabel 0) (yLabel 1) * pairVar (jLabel r) (zLabel r 0) /
      (pairVar (yLabel 0) (zLabel r 0) * pairVar (jLabel r) (yLabel 1))).Defined
      (pairReadingK K x) := by
    simp only [RatForm.defined_div, RatForm.defined_mul, defined_pairVar, true_and, and_true,
      RatForm.eval_mul]
    rw [eval_pairVar_of_ne E hy0z0, eval_pairVar_of_ne E hjy1]
    exact (mul_pos (E.pos _) (E.pos _)).ne'
  rw [sForm, eval_sub_one hd, RatForm.eval_div, RatForm.eval_mul, RatForm.eval_mul,
    eval_pairVar_of_ne E hy01, eval_pairVar_of_ne E hjz0, eval_pairVar_of_ne E hy0z0,
    eval_pairVar_of_ne E hjy1]

/-- The cross response is defined for every station distinct from the step base. -/
theorem defined_wForm (E : KernelExpansion d K) (x : ℕ → Site d) {r i j : ℕ}
    (hjb : j ≠ basePerm r i) :
    (wForm r i j).Defined (pairReadingK K x) := by
  have hy_ne : yLabel (basePerm r i) ≠ yLabel j := by unfold yLabel; omega
  simp only [wForm, RatForm.defined_div, defined_pairVar, true_and]
  rw [eval_pairVar_of_ne E hy_ne]; exact (E.pos _).ne'

/-- Evaluate a cross response by the two displacements from its observation station. -/
theorem eval_wForm (E : KernelExpansion d K) (x : ℕ → Site d) {r i j : ℕ}
    (hj : j < r) (hjb : j ≠ basePerm r i) :
    (wForm r i j).eval (pairReadingK K x) =
      K (x (yLabel j) - x (zLabel r i)) / K (x (yLabel j) - x (yLabel (basePerm r i))) := by
  have hz_ne : zLabel r i ≠ yLabel j := by unfold zLabel yLabel; omega
  have hy_ne : yLabel (basePerm r i) ≠ yLabel j := by unfold yLabel; omega
  rw [wForm, RatForm.eval_div, eval_pairVar_of_ne E hz_ne, eval_pairVar_of_ne E hy_ne]

/-- The extra cross response is defined away from the first station. -/
theorem defined_wStarForm (E : KernelExpansion d K) (x : ℕ → Site d) {r j : ℕ}
    (hj0 : j ≠ 0) :
    (wStarForm r j).Defined (pairReadingK K x) := by
  have hy_ne : yLabel 0 ≠ yLabel j := by unfold yLabel; omega
  simp only [wStarForm, RatForm.defined_div, defined_pairVar, true_and]
  rw [eval_pairVar_of_ne E hy_ne]; exact (E.pos _).ne'

/-- Evaluate the extra cross response by its pair of kernel values. -/
theorem eval_wStarForm (E : KernelExpansion d K) (x : ℕ → Site d) {r j : ℕ}
    (hj : j < r) (hj0 : j ≠ 0) :
    (wStarForm r j).eval (pairReadingK K x) =
      K (x (yLabel j) - x (zStarLabel r)) / K (x (yLabel j) - x (yLabel 0)) := by
  have hz_ne : zStarLabel r ≠ yLabel j := by unfold zStarLabel yLabel; omega
  have hy_ne : yLabel 0 ≠ yLabel j := by unfold yLabel; omega
  rw [wStarForm, RatForm.eval_div, eval_pairVar_of_ne E hz_ne, eval_pairVar_of_ne E hy_ne]

/-- A nonzero reference response normalizes the shifted reading of a mark. -/
theorem eval_zForm (E : KernelExpansion d K) (x : ℕ → Site d) {r i u : ℕ}
    (huy : u ≠ yLabel (basePerm r i))
    (hq0 : (qForm r i 0).eval (pairReadingK K x) ≠ 0) :
    (zForm r i u).eval (pairReadingK K x) =
      (1 / 2 : ℝ) * (1 - (qForm r i u).eval (pairReadingK K x) /
        (qForm r i 0).eval (pairReadingK K x)) := by
  have h0y : (0 : ℕ) ≠ yLabel (basePerm r i) := by unfold yLabel; omega
  have hd : (qForm r i u / qForm r i 0).Defined (pairReadingK K x) := by
    simp only [RatForm.defined_div]
    exact ⟨defined_qForm E x huy, defined_qForm E x h0y, hq0⟩
  rw [zForm, RatForm.eval_mul, RatForm.eval_const, eval_one_sub hd, RatForm.eval_div]
  norm_num

/-- The geometric calibration reads the mixed curvature of the diagonal, both for exact
axial witnesses and for arbitrary sequences with the same limiting directions. -/
theorem tendsto_scaled_calibration (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ} (hr : 2 ≤ r)
    {x : ℕ → ℕ → Site d} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hy0 : Tendsto (fun n => (t n)⁻¹ • (fun j => (x n (yLabel 0) j : ℝ))) atTop
      (𝓝 (Pi.single (axis₀ hd) 1)))
    (hy1 : Tendsto (fun n => (t n)⁻¹ • (fun j => (x n (yLabel 1) j : ℝ))) atTop
      (𝓝 (Pi.single (axis₁ hd) 1)))
    (hz0 : ∀ n, x n (zLabel r 0) - x n (yLabel 1) = step (axis₀ hd))
    (hJ : ∀ n, x n (jLabel r) - x n (yLabel 0) = step (axis₁ hd)) :
    Tendsto (fun n => t n * (sForm r).eval (pairReadingK K (x n))) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])) := by
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  set c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (e0 - e1) ![e0, e1]
  have h01 := axis₀_ne_axis₁ hd
  have he_ne : e0 - e1 ≠ 0 := single_sub_single_ne_zero h01
  have he_norm : ‖e0 - e1‖ = 1 := norm_sub_axes h01
  let u : ℕ → Site d := fun n => x n (yLabel 0) - x n (yLabel 1)
  have hu_lim : Tendsto (fun n => (t n)⁻¹ • (fun j => (u n j : ℝ))) atTop (𝓝 (e0 - e1)) :=
    (hy0.sub hy1).congr fun n => by ext j; simp [u, mul_sub]
  obtain ⟨hsup_div, hsup_top⟩ := tendsto_supNorm_of_direction ht he_ne hu_lim
  rw [he_norm] at hsup_div
  have hs_id : ∀ n, 1 + (sForm r).eval (pairReadingK K (x n)) =
      K (u n) * K (u n + (-step (axis₀ hd)) + step (axis₁ hd)) /
        (K (u n + (-step (axis₀ hd))) * K (u n + step (axis₁ hd))) := fun n => by
    rw [eval_sForm E _ hr, add_sub_cancel]
    have hz0' : x n (zLabel r 0) = x n (yLabel 1) + step (axis₀ hd) := eq_add_of_sub_eq' (hz0 n)
    have hJ' : x n (jLabel r) = x n (yLabel 0) + step (axis₁ hd) := eq_add_of_sub_eq' (hJ n)
    rw [hz0', hJ']
    have h1 : x n (yLabel 1) - x n (yLabel 0) = -u n := by simp [u]
    have h2 : x n (yLabel 1) + step (axis₀ hd) - (x n (yLabel 0) + step (axis₁ hd)) =
        -(u n + (-step (axis₀ hd)) + step (axis₁ hd)) := by simp [u]; abel
    have h3 : x n (yLabel 1) + step (axis₀ hd) - x n (yLabel 0) =
        -(u n + (-step (axis₀ hd))) := by simp [u]; abel
    have h4 : x n (yLabel 1) - (x n (yLabel 0) + step (axis₁ hd)) =
        -(u n + step (axis₁ hd)) := by simp [u]; abel
    rw [h1, h2, h3, h4, E.kernel_neg, E.kernel_neg, E.kernel_neg, E.kernel_neg]
  have hpos : ∀ n, 0 < 1 + (sForm r).eval (pairReadingK K (x n)) := fun n => by
    rw [hs_id]
    exact div_pos (mul_pos (E.pos _) (E.pos _)) (mul_pos (E.pos _) (E.pos _))
  have hlog_lim : Tendsto (fun n => t n * Real.log (1 + (sForm r).eval (pairReadingK K (x n))))
      atTop (𝓝 c0) := by
    have hH_lim : Tendsto (fun n =>
        iteratedFDeriv ℝ 2 E.norm ((t n)⁻¹ • (fun j => (u n j : ℝ))) ![e0, e1]) atTop (𝓝 c0) := by
      exact (((E.norm_contDiffAt he_ne).continuousAt_iteratedFDeriv
        (k := 2) (by norm_num)).tendsto.comp hu_lim).eval_const ![e0, e1]
    have herr : Tendsto (fun n =>
        t n * Real.log (1 + (sForm r).eval (pairReadingK K (x n))) -
          iteratedFDeriv ℝ 2 E.norm ((t n)⁻¹ • (fun j => (u n j : ℝ))) ![e0, e1]) atTop (𝓝 0) := by
      have hbd0 : Tendsto (fun n => 2 * (d + 82 * E.scale) / (supNorm (u n) : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsup_top
      refine squeeze_zero_norm' ?_ hbd0
      filter_upwards [ht.eventually_gt_atTop 0,
        hsup_top.eventually_ge_atTop (max (2 * E.scale) 8),
        hsup_div.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n htp hsup hrat
      have hstep : ∀ i : Fin d, siteVec (step i) = Pi.single i 1 := fun i => by
        simpa using siteVec_nsmul_step 1 i
      have hb := E.abs_log_mixedDiff_add_hessian_le (a := -step (axis₀ hd))
        (b := step (axis₁ hd)) ((le_max_left _ _).trans hsup)
        (by rw [supNorm_neg, supNorm_step, supNorm_step, Nat.cast_one]
            linarith only [(le_max_right _ _).trans hsup])
      rw [supNorm_neg, supNorm_step, supNorm_step, Nat.cast_one, siteVec_neg, hstep, hstep,
        show 8 * E.scale + (d + 66 * E.scale) * 1 * 1 + 4 * E.scale * (1 + 1) * 1 * 1 =
          d + 82 * E.scale by ring] at hb
      have hhess : iteratedFDeriv ℝ 2 E.norm (siteVec (u n)) ![-e0, e1] =
          -(t n)⁻¹ * iteratedFDeriv ℝ 2 E.norm ((t n)⁻¹ • siteVec (u n)) ![e0, e1] := by
        rw [E.norm_hessian_smul (inv_pos.2 htp), smul_apply, smul_eq_mul, inv_inv,
          neg_mul, inv_mul_cancel_left₀ htp.ne']
        simpa using E.norm_hessian_smul_smul (siteVec (u n)) e0 e1 (-1) 1
      rw [hhess] at hb
      rw [Real.norm_eq_abs, hs_id, Real.log_div (mul_pos (E.pos _) (E.pos _)).ne'
        (mul_pos (E.pos _) (E.pos _)).ne', Real.log_mul (E.pos _).ne' (E.pos _).ne',
        Real.log_mul (E.pos _).ne' (E.pos _).ne']
      have hmul := mul_le_mul_of_nonneg_left hb htp.le
      rw [← abs_of_pos htp, ← abs_mul, abs_of_pos htp] at hmul
      refine le_trans (le_of_eq (congrArg abs ?_)) (hmul.trans ?_)
      · change _ - iteratedFDeriv ℝ 2 E.norm ((t n)⁻¹ • siteVec (u n)) ![e0, e1] = _
        field_simp
        ring
      have hsup_p : (0 : ℝ) < supNorm (u n) := by linarith [(le_max_right _ _).trans hsup]
      have ht_le : t n ≤ 2 * (supNorm (u n) : ℝ) := by
        have := (lt_div_iff₀ htp).1 hrat; linarith
      have hC_nn : 0 ≤ d + 82 * E.scale := by have := E.scale_pos; positivity
      calc t n * ((d + 82 * E.scale) / (supNorm (u n) : ℝ) ^ 2)
          ≤ (2 * (supNorm (u n) : ℝ)) * ((d + 82 * E.scale) / (supNorm (u n) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right ht_le (by positivity)
        _ = 2 * (d + 82 * E.scale) / (supNorm (u n) : ℝ) := by
            field_simp [hsup_p.ne']
    simpa only [zero_add, sub_add_cancel] using herr.add hH_lim
  simpa only [add_sub_cancel_left] using tendsto_scaled_sub_one ht hpos hlog_lim

end Percolation.Lattice.Packed
