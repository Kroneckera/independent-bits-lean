/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Extract

/-!
# Integer offsets of almost axial stations

Use the scaled transverse difference to force exact zero offsets at the step bases.
The remaining off-axis responses bound the other station coordinates.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- The distance from an integer to a half-integer controls its size. -/
private lemma four_mul_abs_int_add_half (m : ℤ) :
    1 + |(m : ℝ)| ≤ 4 * |(m : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 m with hm | hm
  · have hmr : (0 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonneg hmr, abs_of_nonneg (by linarith)]; linarith
  · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    rw [abs_of_neg (by linarith : (m : ℝ) < 0), abs_of_neg (by linarith : (m : ℝ) + 1 / 2 < 0)]
    linarith

/-- The tangent bounds on the logarithm control its quadratic remainder near one. -/
private theorem log_error_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h : 0 < 1 + u := by linarith only [(abs_le.1 hu).1]
  have h₁ := Real.log_le_sub_one_of_pos h
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv, le_sub_iff_add_le, ← one_div, le_div_iff₀ h] at h₂
  rw [abs_of_nonpos (by linarith only [h₁] : Real.log (1 + u) - u ≤ 0)]
  apply le_of_mul_le_mul_left _ h
  nlinarith only [h₂, mul_le_mul_of_nonneg_right (abs_le.1 hu).1 (sq_nonneg u)]

/-- A nonzero integer offset changes the response by at least one unit of curvature.
An error smaller than an eighth of that unit per lattice step cannot mask it. -/
private lemma offset_eq_zero {κ H A δ : ℝ} {m : ℤ} (hκ : 0 < κ) (hH : κ / 2 < H)
    (ha : |A - H / 2| < κ / 8) (hδ : δ < κ / 8)
    (h : |A - H * ((m : ℝ) + 1 / 2)| ≤ δ * (1 + |(m : ℝ)|)) : m = 0 := by
  have hH' := (half_pos hκ).trans hH
  have h₁ : H * |(m : ℝ)| ≤ |A - H / 2| + |A - H * ((m : ℝ) + 1 / 2)| := by
    rw [← abs_of_pos hH', ← abs_mul, abs_of_pos hH',
      show H * (m : ℝ) = (A - H / 2) - (A - H * ((m : ℝ) + 1 / 2)) by ring]
    exact abs_sub _ _
  have h₂ := mul_le_mul_of_nonneg_right hδ.le (by positivity : 0 ≤ 1 + |(m : ℝ)|)
  have h₃ := mul_le_mul_of_nonneg_right hH.le (abs_nonneg (m : ℝ))
  have h₄ : |(m : ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_left _ hκ.le
    linarith only [hκ, h₁, ha, h, h₂, h₃]
  exact Int.abs_lt_one_iff.mp (by exact_mod_cast h₄)

/-- Exact zero integer offset from `t_n * (1 - K(v_n + e_k) / K(v_n)) → κ / 2`. -/
private lemma eventually_coord_eq_zero_of_q_lim (E : KernelExpansion d K)
    {j k : Fin d} (hjk : j ≠ k) {v : ℕ → Site d} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => (t n)⁻¹ • (fun a => (v n a : ℝ))) atTop (𝓝 (Pi.single j 1)))
    (hq : Tendsto (fun n => t n * (1 - K (v n + step k) / K (v n))) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single j 1) ![Pi.single k 1, Pi.single k 1] / 2))) :
    ∀ᶠ n in atTop, v n k = 0 := by
  let ej : Fin d → ℝ := Pi.single j 1
  let ek : Fin d → ℝ := Pi.single k 1
  set κ : ℝ := iteratedFDeriv ℝ 2 E.norm ej ![ek, ek]
  have hκ_pos : 0 < κ := E.norm_hessian_single_pos hjk
  have hq0 : Tendsto (fun n => 1 - K (v n + step k) / K (v n)) atTop (𝓝 0) := by
    have h := hq.mul (tendsto_inv_atTop_zero.comp ht)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply]; field_simp [htp.ne']
  have hlog_lim : Tendsto (fun n => t n * (-Real.log (K (v n + step k) / K (v n)))) atTop
      (𝓝 (κ / 2)) := by
    have herr : Tendsto (fun n => t n * (-Real.log (K (v n + step k) / K (v n))) -
        t n * (1 - K (v n + step k) / K (v n))) atTop (𝓝 0) := by
      have hsq := ((hq.mul hq0).const_mul 2).abs
      rw [mul_zero, mul_zero, abs_zero] at hsq
      refine squeeze_zero_norm' ?_ hsq
      filter_upwards [ht.eventually_gt_atTop 0,
        hq0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with n htp hb
      rw [dist_zero_right, Real.norm_eq_abs] at hb
      set u := 1 - K (v n + step k) / K (v n)
      have h1u : 1 + (-u) = K (v n + step k) / K (v n) := by ring
      rw [Real.norm_eq_abs, ← h1u, ← mul_sub, abs_mul, abs_of_pos htp,
        show -Real.log (1 + -u) - u = -(Real.log (1 + -u) - (-u)) by ring, abs_neg]
      have hle := log_error_le (u := -u) (by rw [abs_neg]; exact hb.le)
      rw [neg_sq] at hle
      calc t n * |Real.log (1 + -u) - -u| ≤ t n * (2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hle htp.le
        _ = |2 * (t n * u * u)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
              abs_of_pos htp, mul_assoc, ← sq, sq_abs]
            ring
    simpa only [zero_add, sub_add_cancel] using herr.add hq
  obtain ⟨hH_lim, herr_small, h_ineq⟩ := transverse_step_seq_approx E (k := k) (w := ej)
    (by simp [ej, Pi.norm_single]) (Pi.single_eq_of_ne hjk.symm 1) ht hv
  have hdelta := herr_small.const_mul (10 * E.scale)
  rw [mul_zero] at hdelta
  have hdiff := hlog_lim.sub (hH_lim.div_const 2)
  rw [show κ / 2 - iteratedFDeriv ℝ 2 E.norm ej ![ek, ek] / 2 = 0 from sub_self _] at hdiff
  have hsmall : 0 < κ / 8 := by positivity
  filter_upwards [h_ineq, hH_lim.eventually (lt_mem_nhds (half_lt_self hκ_pos)),
    hdiff.eventually (Metric.ball_mem_nhds 0 hsmall), hdelta.eventually (gt_mem_nhds hsmall)]
    with n hi hh ha hδ
  rw [dist_zero_right, Real.norm_eq_abs] at ha
  exact offset_eq_zero hκ_pos hh ha hδ hi

/-- Pointwise algebraic bound for `eventually_off_coord_bounded`. -/
private lemma off_coord_step_bound {scale C c0 t s H ratio r_err : ℝ} (m : ℤ)
    (hsc : 0 < scale) (hC : 0 < C) (htp : 0 < t)
    (hw_close : |ratio - 1| < 1 / 4) (hwb : |ratio - 1| ≤ C * |s|)
    (hts : t * |s| < (5 / 4) * c0) (hH : scale⁻¹ / 2 < H)
    (hsm : r_err < 1 / (160 * scale ^ 2))
    (hineq : |t * (-Real.log ratio) - H * ((m : ℝ) + 1 / 2)| ≤
      10 * scale * r_err * (1 + |(m : ℝ)|)) :
    |(m : ℝ)| ≤ 40 * scale * C * c0 + 1 := by
  set u := ratio - 1
  have hlog_bd : |Real.log ratio| ≤ 2 * C * |s| := by
    have h1 := log_error_le (u := u) (by linarith only [hw_close])
    have h2 : 1 + u = ratio := by ring
    rw [h2] at h1
    have h3 : |Real.log ratio| ≤ |u| + 2 * u ^ 2 := by
      linarith only [h1, abs_sub_abs_le_abs_sub (Real.log ratio) u]
    have h4 : 2 * u ^ 2 ≤ |u| := by nlinarith only [hw_close, sq_abs u, abs_nonneg u]
    linarith only [h3, h4, hwb]
  have ht_log : |t * (-Real.log ratio)| ≤ (5 / 2) * C * c0 := by
    rw [abs_mul, abs_neg, abs_of_pos htp]
    calc t * |Real.log ratio|
        ≤ t * (2 * C * |s|) := mul_le_mul_of_nonneg_left hlog_bd htp.le
      _ = 2 * C * (t * |s|) := by ring
      _ ≤ 2 * C * ((5 / 4) * c0) := mul_le_mul_of_nonneg_left hts.le (by positivity)
      _ = (5 / 2) * C * c0 := by ring
  have hrem_bd : 10 * scale * r_err * (1 + |(m : ℝ)|) ≤ (1 / (16 * scale)) * (1 + |(m : ℝ)|) := by
    have h2 : 10 * scale * r_err ≤ 1 / (16 * scale) := by
      have := mul_le_mul_of_nonneg_left hsm.le (by positivity : (0 : ℝ) ≤ 10 * scale)
      exact this.trans_eq (by field_simp [hsc.ne']; ring)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hH_pos : 0 < H := by linarith only [hH, inv_pos.2 hsc]
  have hmain : (1 / (8 * scale)) * (1 + |(m : ℝ)|) ≤
      (5 / 2) * C * c0 + (1 / (16 * scale)) * (1 + |(m : ℝ)|) := by
    have habs_tri := abs_sub_abs_le_abs_sub (H * ((m : ℝ) + 1 / 2)) (t * (-Real.log ratio))
    rw [abs_mul, abs_of_pos hH_pos, abs_sub_comm] at habs_tri
    have hlo : (1 / (8 * scale)) * (1 + |(m : ℝ)|) ≤ H * |(m : ℝ) + 1 / 2| := by
      have h4 := four_mul_abs_int_add_half m
      have hhalf : scale⁻¹ / 2 = 1 / (2 * scale) := by field_simp [hsc.ne']
      rw [hhalf] at hH
      have h5 : (1 / (8 * scale)) * (1 + |(m : ℝ)|) =
          (1 / (2 * scale)) * ((1 + |(m : ℝ)|) / 4) := by ring
      rw [h5]
      exact mul_le_mul hH.le (by linarith only [h4]) (by positivity) hH_pos.le
    linarith only [habs_tri, hineq, ht_log, hrem_bd, hlo]
  have hsub : (1 / (16 * scale)) * (1 + |(m : ℝ)|) ≤ (5 / 2) * C * c0 := by
    have hdiff : (1 / (8 * scale)) * (1 + |(m : ℝ)|) - (1 / (16 * scale)) * (1 + |(m : ℝ)|) =
        (1 / (16 * scale)) * (1 + |(m : ℝ)|) := by ring
    linarith only [hmain, hdiff]
  have hmul16 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 16 * scale)
  rw [← mul_assoc, mul_one_div_cancel (by positivity : (16 * scale : ℝ) ≠ 0), one_mul] at hmul16
  linarith only [hmul16]

/-- Uniform bound `|(v n k : ℝ)| ≤ 40 * E.scale * C * c_0 + 1` from `|W - 1| ≤ C |s|`. -/
private lemma eventually_off_coord_bounded (hd : 2 ≤ d) (E : KernelExpansion d K)
    {a b k : Fin d} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    {v : ℕ → Site d} {t s : ℕ → ℝ} {C : ℕ} (hC : 1 ≤ C)
    (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => (t n)⁻¹ • (fun j => (v n j : ℝ))) atTop
      (𝓝 (Pi.single a 1 - Pi.single b 1)))
    (hs : Tendsto (fun n => t n * s n) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])))
    (hw1 : Tendsto (fun n => K (v n + step k) / K (v n)) atTop (𝓝 1))
    (hw_bd : ∀ᶠ n in atTop, |K (v n + step k) / K (v n) - 1| ≤ (C : ℝ) * |s n|) :
    ∀ᶠ n in atTop, |(v n k : ℝ)| ≤
      40 * E.scale * (C : ℝ) *
        iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1] + 1 := by
  let w : Fin d → ℝ := Pi.single a 1 - Pi.single b 1
  let ek : Fin d → ℝ := Pi.single k 1
  set c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
  have ⟨_, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  have hsc := E.scale_pos
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hw_ne : w ≠ 0 := single_sub_single_ne_zero hab
  have hw_norm : ‖w‖ = 1 := norm_sub_axes hab
  have hH_ge : E.scale⁻¹ ≤ iteratedFDeriv ℝ 2 E.norm w ![ek, ek] := by
    have hwk : w k = 0 := by simp [w, hak.symm, hbk.symm]
    simpa only [hw_norm, mul_one] using inv_mul_norm_le_hessian E hw_ne hwk
  obtain ⟨hH_lim, herr_small, h_ineq⟩ := transverse_step_seq_approx E (k := k) hw_norm
    (by simp [w, Pi.single_eq_of_ne hak.symm, Pi.single_eq_of_ne hbk.symm])
    ht hv
  filter_upwards [ht.eventually_gt_atTop 0, h_ineq,
    hw1.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4)),
    hw_bd,
    hs.abs.eventually (gt_mem_nhds (by
      rw [abs_of_pos hc0_pos]; linarith only [hc0_pos] : |c0| < (5 / 4) * c0)),
    hH_lim.eventually (lt_mem_nhds (by
      linarith only [hH_ge, inv_pos.2 hsc] :
        E.scale⁻¹ / 2 < iteratedFDeriv ℝ 2 E.norm w ![ek, ek])),
    herr_small.eventually (gt_mem_nhds (by positivity : 0 < 1 / (160 * E.scale ^ 2)))]
    with n htp hineq hw_close hwb hts hH hsm
  rw [Real.dist_eq] at hw_close
  rw [abs_mul, abs_of_pos htp] at hts
  exact off_coord_step_bound (v n k) hsc hC_pos htp hw_close hwb hts hH hsm hineq

/-- Extract exact zero offsets and uniform off-axis bounds along aligned stations. -/
theorem eventually_station_offsets (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) {C : ℕ} (hC : 1 ≤ C)
    {param : ℕ → PackedParam} {x' : ℕ → ℕ → Site d} {t : ℕ → ℝ}
    (hx'0 : ∀ n, x' n 0 = 0)
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hC_eq : ∀ n, (param n).crossScale = C)
    (hratio : Tendsto (fun n => ((param n).ratioApprox : ℝ)) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
        (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]))))
    (hacc' : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r)
      (pairReadingK K (x' n)))
    (hstep' : ∀ n (i : Fin r),
      x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) = step (i.castLE hrd))
    (hstepStar' : r = 3 → ∀ n, x' n (zStarLabel r) - x' n (yLabel 0) = step (axis₁ hd))
    (ht_top : Tendsto t atTop atTop)
    (hy_lim : ∀ i : Fin r, Tendsto (fun n => (t n)⁻¹ • (fun j => (x' n (yLabel i.val) j : ℝ)))
      atTop (𝓝 (Pi.single (i.castLE hrd) 1)))
    (hs_lim : Tendsto (fun n => t n * (sForm r).eval (pairReadingK K (x' n))) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]))) :
    let c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
      ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
    (∀ᶠ n in atTop, ∀ i : Fin r, x' n (yLabel (basePerm r i.val)) (i.castLE hrd) = 0) ∧
    (r = 3 → ∀ᶠ n in atTop, x' n (yLabel 0) (axis₁ hd) = 0) ∧
    (∀ᶠ n in atTop, ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
      |(x' n (yLabel j.val) (i.castLE hrd) : ℝ)| ≤ 40 * E.scale * (C : ℝ) * c0 + 1) := by
  let c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
  have ⟨_, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  have hg1 := fun n => accepts_group1_extract E hr (hacc' n).left
  have hg2 := fun n => accepts_group2_extract E hr (by rw [hC_eq n]; omega) (hacc' n).right
  have hzero_i : ∀ i : Fin r,
      ∀ᶠ n in atTop, x' n (yLabel (basePerm r i.val)) (i.castLE hrd) = 0 := by
    intro i
    let piI : Fin r := ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩
    have hq_div_s : Tendsto (fun n => (qForm r i.val 0).eval (pairReadingK K (x' n)) /
        (sForm r).eval (pairReadingK K (x' n))) atTop
        (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] / (2 * c0))) :=
      tendsto_of_prec_mul_lt_one hprec hratio
        (Eventually.of_forall fun n => ((hg1 n).2.2.1 i.val i.isLt).2)
    have hq_lim : Tendsto (fun n =>
        t n * (1 - K (x' n (yLabel piI.val) + step (i.castLE hrd)) / K (x' n (yLabel piI.val))))
        atTop (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (piI.castLE hrd) 1)
          ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1] / 2)) := by
      have hmul := hs_lim.mul hq_div_s
      have hval : c0 * (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] / (2 * c0)) =
          iteratedFDeriv ℝ 2 E.norm (Pi.single (piI.castLE hrd) 1)
            ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1] / 2 := by
        have hne_pi : ((piI.castLE hrd) : Fin d) ≠ (i.castLE hrd) :=
          fun h => basePerm_ne i.isLt (congrArg Fin.val h)
        rw [E.norm_hessian_single_eq
          (by simp [Fin.ext_iff] : (axis₁ hd) ≠ (axis₀ hd)) hne_pi]
        have hc0_ne : c0 ≠ 0 := hc0_pos.ne'
        field_simp [hc0_ne]
      rw [hval] at hmul
      refine hmul.congr fun n => ?_
      have hs_ne := ((hg1 n).2.2.1 i.val i.isLt).1
      rw [mul_assoc, mul_div_cancel₀ _ hs_ne,
        eval_qForm E _ (by unfold zLabel; omega) (by unfold yLabel; omega),
        hx'0 n, sub_zero, sub_zero, eq_add_of_sub_eq' (hstep' n i)]
    exact eventually_coord_eq_zero_of_q_lim E
      (fun h => basePerm_ne i.isLt (congrArg Fin.val h)) ht_top (hy_lim piI) hq_lim
  have hzero_all : ∀ᶠ n in atTop, ∀ i : Fin r,
      x' n (yLabel (basePerm r i.val)) (i.castLE hrd) = 0 :=
    (Set.finite_univ.eventually_all.2 fun i _ => hzero_i i).mono fun n hn i => hn i (Set.mem_univ i)
  have hzero_star : r = 3 → ∀ᶠ n in atTop, x' n (yLabel 0) (axis₁ hd) = 0 := fun h3 => by
    have hq_div_s : Tendsto (fun n => (qStarForm r 0).eval (pairReadingK K (x' n)) /
        (sForm r).eval (pairReadingK K (x' n))) atTop
        (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] / (2 * c0))) :=
      tendsto_of_prec_mul_lt_one hprec hratio
        (Eventually.of_forall fun n => ((hg1 n).2.2.2 h3).2.2)
    have hq_lim : Tendsto (fun n =>
        t n * (1 - K (x' n (yLabel 0) + step (axis₁ hd)) / K (x' n (yLabel 0)))) atTop
        (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1)
          ![Pi.single (axis₁ hd) 1, Pi.single (axis₁ hd) 1] / 2)) := by
      have hmul := hs_lim.mul hq_div_s
      have hval : c0 * (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] / (2 * c0)) =
          iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1)
            ![Pi.single (axis₁ hd) 1, Pi.single (axis₁ hd) 1] / 2 := by
        rw [E.norm_hessian_single_eq
          (by simp [Fin.ext_iff] : (axis₁ hd) ≠ (axis₀ hd))
          (by simp [Fin.ext_iff] : (axis₀ hd) ≠ (axis₁ hd))]
        have hc0_ne : c0 ≠ 0 := hc0_pos.ne'
        field_simp [hc0_ne]
      rw [hval] at hmul
      refine hmul.congr fun n => ?_
      have hs_ne := ((hg1 n).2.2.1 0 (by omega)).1
      rw [mul_assoc, mul_div_cancel₀ _ hs_ne,
        eval_qStarForm E _ (by unfold zStarLabel; omega) (by unfold yLabel; omega),
        hx'0 n, sub_zero, sub_zero, eq_add_of_sub_eq' (hstepStar' h3 n)]
    exact eventually_coord_eq_zero_of_q_lim E
      (by simp [Fin.ext_iff] : (axis₀ hd) ≠ (axis₁ hd)) ht_top
      (hy_lim (axis₀ hr)) hq_lim
  have hoff_pair : ∀ (p : Fin r × Fin r),
      ∀ᶠ n in atTop, p.2.val ≠ p.1.val → p.2.val ≠ basePerm r p.1.val →
        |(x' n (yLabel p.2.val) (p.1.castLE hrd) : ℝ)| ≤ 40 * E.scale * (C : ℝ) * c0 + 1 := by
    rintro ⟨i, j⟩
    by_cases hcond : j.val ≠ i.val ∧ j.val ≠ basePerm r i.val
    · obtain ⟨hji, hjb⟩ := hcond
      let piI : Fin r := ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩
      have hab : ((piI.castLE hrd) : Fin d) ≠ (j.castLE hrd) :=
        fun h => hjb (congrArg Fin.val h).symm
      have hak : ((piI.castLE hrd) : Fin d) ≠ (i.castLE hrd) :=
        fun h => basePerm_ne i.isLt (congrArg Fin.val h)
      have hbk : ((j.castLE hrd) : Fin d) ≠ (i.castLE hrd) :=
        fun h => hji (by simpa [Fin.ext_iff] using h)
      have hv_lim : Tendsto (fun n => (t n)⁻¹ •
          (fun a => ((x' n (yLabel piI.val) - x' n (yLabel j.val)) a : ℝ))) atTop
          (𝓝 (Pi.single (piI.castLE hrd) 1 - Pi.single (j.castLE hrd) 1)) :=
        ((hy_lim piI).sub (hy_lim j)).congr fun n => by ext a; simp [mul_sub]
      have hw_eq : ∀ n, K (x' n (yLabel piI.val) - x' n (yLabel j.val) + step (i.castLE hrd)) /
          K (x' n (yLabel piI.val) - x' n (yLabel j.val)) =
          (wForm r i.val j.val).eval (pairReadingK K (x' n)) := fun n => by
        rw [eval_wForm E _ j.isLt hjb, eq_add_of_sub_eq' (hstep' n i),
          show x' n (yLabel j.val) - (x' n (yLabel piI.val) + step (i.castLE hrd)) =
            -(x' n (yLabel piI.val) - x' n (yLabel j.val) + step (i.castLE hrd)) by abel,
          show x' n (yLabel j.val) - x' n (yLabel piI.val) =
            -(x' n (yLabel piI.val) - x' n (yLabel j.val)) by abel, E.kernel_neg, E.kernel_neg]
      have hw1 : Tendsto (fun n =>
          K (x' n (yLabel piI.val) - x' n (yLabel j.val) + step (i.castLE hrd)) /
            K (x' n (yLabel piI.val) - x' n (yLabel j.val))) atTop (𝓝 1) :=
        (tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
          (Eventually.of_forall fun n =>
            ((hg2 n).2.2.2.2.1 i.val i.isLt j.val j.isLt hjb hji).1)).congr fun n =>
          (hw_eq n).symm
      have hwb : ∀ᶠ n in atTop,
          |K (x' n (yLabel piI.val) - x' n (yLabel j.val) + step (i.castLE hrd)) /
            K (x' n (yLabel piI.val) - x' n (yLabel j.val)) - 1| ≤
            (C : ℝ) * |(sForm r).eval (pairReadingK K (x' n))| :=
        Eventually.of_forall fun n => by
          rw [hw_eq n, ← hC_eq n]
          exact ((hg2 n).2.2.2.2.1 i.val i.isLt j.val j.isLt hjb hji).2.le
      have hbd := eventually_off_coord_bounded hd E hab hak hbk hC ht_top hv_lim hs_lim hw1 hwb
      filter_upwards [hbd, hzero_i i] with n hbn hz _ _
      simp only [Pi.sub_apply, piI, hz, zero_sub, Int.cast_neg, abs_neg] at hbn
      exact hbn
    · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hcond
  have hoff_all : ∀ᶠ n in atTop, ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
      |(x' n (yLabel j.val) (i.castLE hrd) : ℝ)| ≤ 40 * E.scale * (C : ℝ) * c0 + 1 :=
    (Set.finite_univ.eventually_all.2 fun p _ => hoff_pair p).mono fun n hn i j h1 h2 =>
      hn (i, j) (Set.mem_univ _) h1 h2
  exact ⟨hzero_all, hzero_star, hoff_all⟩

end Percolation.Lattice.Packed
