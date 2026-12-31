/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Subsequence

/-!
# Identification of the coordinate frame

Rotate and reflect the stations onto the coordinate axes. For a deficient frame, strict
convexity and the exponent brackets identify the two limiting directions.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Identify `y' i = e_i` in the `r = 2 < d` case from strict
convexity of `E.norm` and the limiting diagonal norm `E.norm (y' 0 - y' 1) = E.norm (e_0 - e_1)`. -/
private lemma identify_rank_two_directions (hd : 2 ≤ d) (E : KernelExpansion d K)
    {k : Fin 2 → Fin d} {s : Fin 2 → ℤˣ} {σ : Equiv.Perm (Fin d)} {ε : Fin d → ℤˣ}
    {y : Fin 2 → Fin d → ℝ}
    (hσ : ∀ i : Fin 2, σ (k i) = (i.castLE hd))
    (hε : ∀ i : Fin 2, ε (i.castLE hd) = s i)
    (hy_norm : ∀ i : Fin 2, E.norm (y i) = E.norm (Pi.single (axis₀ hd) 1))
    (hy'_coord : ∀ i j : Fin 2,
      (j ≠ i → signedPermLIE σ ε (y j) (i.castLE hd) = 0) ∧
      0 < signedPermLIE σ ε (y i) (i.castLE hd))
    (hy_diag_fd : ∀ i : Fin 2, ((s i : ℤ) : ℝ) *
      fderiv ℝ E.norm (y i - y ⟨basePerm 2 i.val, basePerm_lt le_rfl i.isLt⟩) (Pi.single (k i) 1) =
        E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)
    (hrho_eq : E.norm (y 0 - y 1) =
      E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)) :
    ∀ i : Fin 2, signedPermLIE σ ε (y i) = Pi.single (i.castLE hd) 1 := by
  let y' : Fin 2 → Fin d → ℝ := fun i => signedPermLIE σ ε (y i)
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  have hρ_pos_val : 0 < E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) := by
    have ⟨_, hρ1, _, _, _⟩ := calibration_bounds hd E
    exact (lt_div_iff₀ hlam_pos).1 hρ1 |>.trans_le' (by linarith)
  have hy'_norm : ∀ i : Fin 2, E.norm (y' i) = lam := fun i => by
    rw [E.norm_signedPermLIE, hy_norm i]
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  have hL_e : ∀ i : Fin 2, signedPermLIE σ ε (((s i : ℤ) : ℝ) • Pi.single (k i) 1) =
      Pi.single (i.castLE hd) 1 := fun i => by
    ext a
    change ((ε a : ℤ) : ℝ) * (((s i : ℤ) : ℝ) * (Pi.single (k i) (1 : ℝ) : Fin d → ℝ)
      (σ.symm a)) = (Pi.single (i.castLE hd) (1 : ℝ) : Fin d → ℝ) a
    by_cases ha : a = (i.castLE hd)
    · subst ha
      have hsym : σ.symm (i.castLE hd) = k i := by rw [← hσ i, Equiv.symm_apply_apply]
      rw [hsym, hε i, Pi.single_eq_same, Pi.single_eq_same]
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
    · have hne : σ.symm a ≠ k i := fun h => ha (by rw [← hσ i, ← h, Equiv.apply_symm_apply])
      simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hne]
  have hfd0 : fderiv ℝ E.norm (y' 0 - y' 1) e0 =
      E.norm (e0 - e1) / 2 := by
    have h0 := hy_diag_fd 0
    have hbp0 : basePerm 2 0 = 1 := basePerm_zero 2
    simp only [Fin.val_zero, hbp0] at h0
    have hsym := E.fderiv_norm_signedPermLIE σ ε (y 0 - y 1)
      (((s 0 : ℤ) : ℝ) • Pi.single (k 0) 1)
    rw [map_sub, hL_e 0, map_smul, smul_eq_mul] at hsym
    exact hsym.trans h0
  have hfd1 : fderiv ℝ E.norm (y' 0 - y' 1) e1 =
      -(E.norm (e0 - e1) / 2) := by
    have h1 := hy_diag_fd 1
    have hbp1 : basePerm 2 1 = 0 := by unfold basePerm; simp
    simp only [Fin.val_one, hbp1] at h1
    have hsym := E.fderiv_norm_signedPermLIE σ ε (y 1 - y 0)
      (((s 1 : ℤ) : ℝ) • Pi.single (k 1) 1)
    rw [map_sub, hL_e 1, map_smul, smul_eq_mul] at hsym
    have hneg := congrArg (fun F => F e1) (E.fderiv_norm_neg (y' 0 - y' 1))
    rw [neg_sub] at hneg
    exact (neg_eq_iff_eq_neg.mp (hneg.symm.trans (hsym.trans h1)))
  have hfd_diff : fderiv ℝ E.norm (y' 0 - y' 1) (e0 - e1) =
      E.norm (e0 - e1) := by rw [map_sub, hfd0, hfd1]; ring
  have hnorm_diff : E.norm (y' 0 - y' 1) = E.norm (e0 - e1) := by
    rw [← map_sub, E.norm_signedPermLIE]; exact hrho_eq
  have hdiff_ne : y' 0 - y' 1 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hnorm_diff; linarith
  have hdiff_eq := E.eq_of_norm_eq_of_fderiv_eq hdiff_ne hnorm_diff hfd_diff
  have hy0_0 : y' 0 (axis₀ hd) = 1 := by
    have := congrFun hdiff_eq (axis₀ hd)
    have hz : y' 1 (axis₀ hd) = 0 :=
      (hy'_coord 0 1).1 (by simp)
    simp only [Pi.sub_apply, e0, e1, Pi.single_eq_same,
      Pi.single_eq_of_ne (axis₀_ne_axis₁ hd),
      sub_zero, hz] at this
    exact this
  have hy1_1 : y' 1 (axis₁ hd) = 1 := by
    have := congrFun hdiff_eq (axis₁ hd)
    have hz : y' 0 (axis₁ hd) = 0 :=
      (hy'_coord 1 0).1 (by simp)
    simp only [Pi.sub_apply, e0, e1, Pi.single_eq_same,
      Pi.single_eq_of_ne (axis₀_ne_axis₁ hd).symm,
      zero_sub, hz] at this
    linarith
  intro i
  fin_cases i
  · change y' 0 = Pi.single (axis₀ hd) 1
    exact (E.eq_of_norm_eq_of_fderiv_eq (by simp : (Pi.single (axis₀ hd) (1 : ℝ) : Fin d → ℝ) ≠ 0)
      (hy'_norm 0).symm
      (by rw [E.fderiv_norm_single_apply, hy0_0, mul_one, hy'_norm 0])).symm
  · change y' 1 = Pi.single (axis₁ hd) 1
    exact (E.eq_of_norm_eq_of_fderiv_eq (by simp : (Pi.single (axis₁ hd) (1 : ℝ) : Fin d → ℝ) ≠ 0)
      (by rw [E.norm_single_eq (axis₁ hd) (axis₀ hd), hy'_norm 1])
      (by rw [E.fderiv_norm_single_apply, hy1_1, mul_one,
        E.norm_single_eq (axis₁ hd) (axis₀ hd), hy'_norm 1])).symm

/-- Identify the extra step `Z_* - Y_0 = step 1` when `r = d = 3`. -/
private lemma identify_extra_step (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (h3 : r = 3) (hd3 : d = 3) {C : ℕ} (hC : 1 ≤ C)
    {param : ℕ → PackedParam} {x' : ℕ → ℕ → Site d} {ks' : Fin d} {ss' : ℤˣ}
    (hx'0 : ∀ n, x' n 0 = 0)
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hC_eq : ∀ n, (param n).crossScale = C)
    (hdiag : Tendsto (fun n => ((param n).diagWApprox : ℝ)) atTop
      (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))))
    (hacc' : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r)
      (pairReadingK K (x' n)))
    (hrot : ∀ n, x' n (zStarLabel r) - x' n (yLabel 0) = (ss' : ℤ) • step ks')
    (ht'_top : Tendsto (fun n => -Real.log (K (x' n (yLabel 0))) /
      E.norm (Pi.single (axis₀ hd) 1)) atTop atTop)
    (hy'_lim : ∀ i : Fin r, Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1))⁻¹ •
      (fun j => (x' n (yLabel i.val) j : ℝ))) atTop (𝓝 (Pi.single (i.castLE hrd) 1))) :
    ∀ n, x' n (zStarLabel r) - x' n (yLabel 0) = step (axis₁ hd) := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  have hρ_pos_val : 0 < E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) := by
    have ⟨_, hρ1, _, _, _⟩ := calibration_bounds hd E
    exact (lt_div_iff₀ hlam_pos).1 hρ1 |>.trans_le' (by linarith)
  have hf_vec : (fun j => (((ss' : ℤ) • step ks') j : ℝ)) =
      ((ss' : ℤ) : ℝ) • Pi.single ks' (1 : ℝ) :=
    siteVec_unit_smul_step ss' ks'
  have hqS0 : Tendsto (fun n => (qStarForm r 0).eval (pairReadingK K (x' n))) atTop (𝓝 0) :=
    tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
      (Eventually.of_forall fun n => by
        simpa only [sub_zero] using ((accepts_group1_extract E hr (hacc' n).left).2.2.2 h3).2.1)
  have hlog_qS : Tendsto (fun n => Real.log (K (x' n (yLabel 0) + (ss' : ℤ) • step ks') /
      K (x' n (yLabel 0)))) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hqS0)
    rw [Real.log_one] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [eval_qStarForm E _ (by unfold zStarLabel; omega) (by unfold yLabel; omega),
      sub_sub_cancel, hx'0 n, sub_zero, sub_zero, eq_add_of_sub_eq' (hrot n)]
  have hdir0 := tendsto_log_ratio_of_direction E (f := (ss' : ℤ) • step ks') ht'_top
    (by simp : (Pi.single (axis₀ hd) (1 : ℝ) : Fin d → ℝ) ≠ 0) (hy'_lim (axis₀ hr))
  have hfd0 := tendsto_nhds_unique hdir0 hlog_qS
  rw [hf_vec, map_smul, smul_eq_mul] at hfd0
  have hss_ne : ((ss' : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero ss')
  have hk_ne0 : ks' ≠ (axis₀ hd) := fun h0 => by
    have hzero := coord_eq_zero_of_deriv_eq_zero hd E ks'
      (mul_eq_zero.1 (by linarith : ((ss' : ℤ) : ℝ) *
        fderiv ℝ E.norm (Pi.single (axis₀ hd) 1) (Pi.single ks' 1) = 0) |>.resolve_left hss_ne)
    rw [h0, Pi.single_eq_same] at hzero; exact one_ne_zero hzero
  have hwS2 : Tendsto (fun n => (wStarForm r 2).eval (pairReadingK K (x' n))) atTop (𝓝 1) :=
    tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
      (Eventually.of_forall fun n =>
        ((accepts_group2_extract E hr (by rw [hC_eq n]; omega) (hacc' n).right).2.2.2.2.2 h3).2.1)
  have hlog_w2 : Tendsto (fun n => Real.log (K (x' n (yLabel 0) - x' n (yLabel 2) +
      (ss' : ℤ) • step ks') / K (x' n (yLabel 0) - x' n (yLabel 2)))) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hwS2
    rw [Real.log_one] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [eval_wStarForm E _ (by omega) (by omega), eq_add_of_sub_eq' (hrot n),
      show x' n (yLabel 2) - (x' n (yLabel 0) + (ss' : ℤ) • step ks') =
        -(x' n (yLabel 0) - x' n (yLabel 2) + (ss' : ℤ) • step ks') by abel,
      show x' n (yLabel 2) - x' n (yLabel 0) = -(x' n (yLabel 0) - x' n (yLabel 2)) by abel,
      E.kernel_neg, E.kernel_neg]
  have hdiff02 : Tendsto (fun n => (-Real.log (K (x' n (yLabel 0))) / lam)⁻¹ •
      (fun a => ((x' n (yLabel 0) - x' n (yLabel 2)) a : ℝ))) atTop
      (𝓝 (Pi.single (axis₀ hd) 1 - Pi.single ⟨2, by omega⟩ 1)) :=
    ((hy'_lim (axis₀ hr)).sub (hy'_lim ⟨2, by omega⟩)).congr fun n => by
      ext a; simp [Pi.smul_apply, smul_eq_mul, mul_sub, lam]
  have h02_ne : (Pi.single (axis₀ hd) (1 : ℝ) - Pi.single ⟨2, by omega⟩ 1 : Fin d → ℝ) ≠ 0 :=
    fun h0 => by have := congrFun h0 (axis₀ hd); simp [Pi.single_eq_of_ne] at this
  have hdir2 := tendsto_log_ratio_of_direction E (f := (ss' : ℤ) • step ks') ht'_top h02_ne hdiff02
  have hfd2 := tendsto_nhds_unique hdir2 hlog_w2
  rw [hf_vec, map_smul, smul_eq_mul] at hfd2
  have hk_ne2 : ks' ≠ ⟨2, by omega⟩ := fun h2 => by
    have hzero := coord_eq_zero_of_deriv_eq_zero hd E ks'
      (mul_eq_zero.1 (by linarith : ((ss' : ℤ) : ℝ) * fderiv ℝ E.norm
        (Pi.single (axis₀ hd) 1 - Pi.single ⟨2, by omega⟩ 1) (Pi.single ks' 1) = 0)
        |>.resolve_left hss_ne)
    rw [h2, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by simp [Fin.ext_iff] : (⟨2, by omega⟩ : Fin d) ≠ (axis₀ hd))]
      at hzero
    norm_num at hzero
  have hks1 : ks' = (axis₁ hd) := Fin.ext (by
    have hlt : ks'.val < 3 := hd3 ▸ ks'.isLt
    have h0 : ks'.val ≠ 0 := fun h => hk_ne0 (Fin.ext h)
    have h2 : ks'.val ≠ 2 := fun h => hk_ne2 (Fin.ext h)
    dsimp only; omega)
  have hwS1 : Tendsto (fun n => (wStarForm r 1).eval (pairReadingK K (x' n))) atTop
      (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))) :=
    tendsto_of_prec_mul_lt_one hprec hdiag
      (Eventually.of_forall fun n =>
        ((accepts_group2_extract E hr (by rw [hC_eq n]; omega) (hacc' n).right).2.2.2.2.2 h3).1)
  have hlog_w1 : Tendsto (fun n => Real.log (K (x' n (yLabel 0) - x' n (yLabel 1) +
      (ss' : ℤ) • step ks') / K (x' n (yLabel 0) - x' n (yLabel 1)))) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)) := by
    have h1 := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hwS1
    rw [Real.log_exp] at h1
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [eval_wStarForm E _ (by omega) (by omega), eq_add_of_sub_eq' (hrot n),
      show x' n (yLabel 1) - (x' n (yLabel 0) + (ss' : ℤ) • step ks') =
        -(x' n (yLabel 0) - x' n (yLabel 1) + (ss' : ℤ) • step ks') by abel,
      show x' n (yLabel 1) - x' n (yLabel 0) = -(x' n (yLabel 0) - x' n (yLabel 1)) by abel,
      E.kernel_neg, E.kernel_neg]
  have hdiff01 : Tendsto (fun n => (-Real.log (K (x' n (yLabel 0))) / lam)⁻¹ •
      (fun a => ((x' n (yLabel 0) - x' n (yLabel 1)) a : ℝ))) atTop
      (𝓝 (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)) :=
    ((hy'_lim (axis₀ hr)).sub (hy'_lim (axis₁ hr))).congr fun n => by
      ext a; simp [Pi.smul_apply, smul_eq_mul, mul_sub, lam]
  have h01_ne : (Pi.single (axis₀ hd) (1 : ℝ) - Pi.single (axis₁ hd) 1 : Fin d → ℝ) ≠ 0 :=
    fun h0 => by have := congrFun h0 (axis₀ hd); simp [Pi.single_eq_of_ne] at this
  have hdir1 := tendsto_log_ratio_of_direction E (f := (ss' : ℤ) • step ks') ht'_top h01_ne hdiff01
  have hfd1 := tendsto_nhds_unique hdir1 hlog_w1
  rw [hf_vec, hks1, map_smul, smul_eq_mul,
    E.fderiv_norm_sub_single_right (by simp [Fin.ext_iff] :
      (axis₀ hd) ≠ (axis₁ hd))] at hfd1
  have hss1 : ss' = 1 := by
    rcases Int.units_eq_one_or ss' with h1 | hm1
    · exact h1
    · rw [hm1] at hfd1; norm_num at hfd1; linarith
  intro n; rw [hrot n, hks1, hss1]; simp

/-- Rotate into canonical axes (`Z_i - Y_{π(i)} = e_i`,
`Y_i / t_n → e_i`, and `Z_* - Y_0 = e_1` when `r = 3`). -/
theorem exists_subseq_axial_directions (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) {C : ℕ} (hC : 1 ≤ C)
    {param : ℕ → PackedParam} {x : ℕ → ℕ → Site d}
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hC_eq : ∀ n, (param n).crossScale = C)
    (hρ_pos : ∀ n, 0 < (param n).rhoDen)
    (hρ_lo : r < d → Tendsto (fun n => ((param n).rhoNumLo : ℝ) / (param n).rhoDen) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
        E.norm (Pi.single (axis₀ hd) 1))))
    (hρ_hi : r < d → Tendsto (fun n => ((param n).rhoNumHi : ℝ) / (param n).rhoDen) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
        E.norm (Pi.single (axis₀ hd) 1))))
    (hunit : Tendsto (fun n => ((param n).unitApprox : ℝ)) atTop (𝓝 (K (step (axis₀ hd)))))
    (hdiag : Tendsto (fun n => ((param n).diagWApprox : ℝ)) atTop
      (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))))
    (hacc : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r ++
      (if r < d then (group3Tests (param n) d r).take 2 else [])) (pairReadingK K (x n))) :
    ∃ (φ : ℕ → ℕ) (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ),
      StrictMono φ ∧
      let x' : ℕ → ℕ → Site d := fun n u => Lattice.signedPerm σ ε (x (φ n) u - x (φ n) 0)
      let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1)
      (∀ n (i : Fin r), x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) =
        step (i.castLE hrd)) ∧
      (r = 3 → ∀ n, x' n (zStarLabel r) - x' n (yLabel 0) = step (axis₁ hd)) ∧
      Tendsto t atTop atTop ∧
      (∀ i : Fin r, Tendsto (fun n => (t n)⁻¹ • (fun j => (x' n (yLabel i.val) j : ℝ)))
        atTop (𝓝 (Pi.single (i.castLE hrd) 1))) := by
  obtain ⟨φ, k, s, kStar, sStar, y, hφ_mono, hstep, hstepStar, ht_top, hy_lim, hy_norm,
    hy_ne, hrho_eq⟩ :=
    exists_subseq_station_limits hd E hr hC hprec hC_eq hρ_pos hρ_lo hρ_hi hunit hacc
  let x0 : ℕ → ℕ → Site d := fun n u => x (φ n) u - x (φ n) 0
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  have hacc0 : ∀ n, Accepts (group1Tests (param (φ n)) r ++ group2Tests (param (φ n)) r)
      (pairReadingK K (x0 n)) := fun n => by
    have heq := pairReadingK_translate_signedPerm E (.refl _) 1 (x (φ n))
    have hx0_eq : (fun u => Lattice.signedPerm (.refl _) 1 (x (φ n) u - x (φ n) 0)) = x0 n := by
      ext u j; simp [x0, signedPerm_apply]
    rw [hx0_eq] at heq; rw [heq]; exact (hacc (φ n)).left
  obtain ⟨_, hy_diag_fd, hy_self_pos, hy_off_zero⟩ :=
    station_limit_coordinates hd E hr hC (param := param ∘ φ) (fun _ => sub_self _)
      (hprec.comp hφ_mono.tendsto_atTop) (fun n => hC_eq (φ n)) (hdiag.comp hφ_mono.tendsto_atTop)
      hacc0 hstep ht_top hy_lim hy_norm hy_ne
  have hk_inj : Function.Injective k := fun i j hij => by
    by_contra hne
    have h0 := hy_off_zero j i hne
    rw [← hij] at h0
    have hp := hy_self_pos i
    rw [h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  obtain ⟨σ, hσ⟩ := exists_perm_of_inj hrd k hk_inj
  let ε : Fin d → ℤˣ := fun a => if h : a.val < r then s ⟨a.val, h⟩ else 1
  let x' : ℕ → ℕ → Site d := fun n u => Lattice.signedPerm σ ε (x (φ n) u - x (φ n) 0)
  let y' : Fin r → Fin d → ℝ := fun i => signedPermLIE σ ε (y i)
  have hK0_eq : ∀ n, K (x' n (yLabel 0)) = K (x0 n (yLabel 0)) := fun n => E.signedPerm σ ε _
  have hstep' : ∀ n (i : Fin r),
      x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) = step (i.castLE hrd) := by
    intro n i
    have h1 := congrArg (Lattice.signedPerm σ ε) (hstep n i)
    rw [map_sub, map_zsmul, signedPerm_step, hσ i] at h1
    change x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) = _ at h1
    rw [h1, smul_smul, show ε (i.castLE hrd) = s i by simp [ε, i.isLt]]
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  have hy'_lim : ∀ i : Fin r, Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / lam)⁻¹ • (fun j => (x' n (yLabel i.val) j : ℝ)))
      atTop (𝓝 (y' i)) := fun i => by
    have h := (signedPermLIE σ ε).continuous.tendsto (y i) |>.comp (hy_lim i)
    refine h.congr fun n => ?_
    ext j
    simp only [Function.comp_apply, signedPermLIE_apply, Pi.smul_apply, smul_eq_mul, x',
      hK0_eq n, x0, signedPerm_apply, Int.cast_mul]
    ring
  have hy'_norm : ∀ i : Fin r, E.norm (y' i) = lam := fun i => by
    rw [E.norm_signedPermLIE, hy_norm i]
  have hy'_coord : ∀ i j : Fin r,
      (j ≠ i → y' j (i.castLE hrd) = 0) ∧ 0 < y' i (i.castLE hrd) := fun i j => by
    have hεi : ε (i.castLE hrd) = s i := by simp [ε, i.isLt]
    have hsym : σ.symm (i.castLE hrd) = k i := by rw [← hσ i, Equiv.symm_apply_apply]
    have hev : ∀ m : Fin r, y' m (i.castLE hrd) = ((s i : ℤ) : ℝ) * y m (k i) := fun m => by
      change ((ε (i.castLE hrd) : ℤ) : ℝ) * y m (σ.symm (i.castLE hrd)) = _
      rw [hεi, hsym]
    exact ⟨fun hne => by rw [hev j, hy_off_zero i j hne, mul_zero],
      by rw [hev i]; exact hy_self_pos i⟩
  have hy'_eq : ∀ i : Fin r, y' i = Pi.single (i.castLE hrd) 1 := by
    by_cases hreq : r = d
    · subst hreq; intro i
      have hcol : y' i = y' i i • Pi.single i (1 : ℝ) := by
        ext a; by_cases hai : a = i
        · subst hai; simp
        · have hz : y' i a = 0 := (hy'_coord a i).1 (Ne.symm hai)
          simp [Pi.single_eq_of_ne hai, hz]
      have hpos : 0 < y' i i := (hy'_coord i i).2
      have hsc : y' i i = 1 := by
        have hn := hy'_norm i
        rw [hcol, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hpos,
          E.norm_single_eq i (axis₀ hd)] at hn
        nlinarith
      rw [hcol, hsc, one_smul]; rfl
    · have hr2 : r = 2 := hcase.resolve_left hreq
      subst hr2
      exact identify_rank_two_directions hd E hσ
        (fun i => by
          change (if h : i.val < 2 then s ⟨i.val, h⟩ else 1) = s i
          rw [dite_eq_left i.isLt]) hy_norm hy'_coord hy_diag_fd
        (hrho_eq (by omega))
  have ht'_top : Tendsto (fun n => -Real.log (K (x' n (yLabel 0))) / lam) atTop atTop :=
    ht_top.congr fun n => by rw [← hK0_eq n]
  have hy'_lim_e : ∀ i : Fin r, Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / lam)⁻¹ • (fun j => (x' n (yLabel i.val) j : ℝ)))
      atTop (𝓝 (Pi.single (i.castLE hrd) 1)) := fun i => by
    rw [← hy'_eq i]; exact hy'_lim i
  have hstepStar' : r = 3 → ∀ n, x' n (zStarLabel r) - x' n (yLabel 0) = step (axis₁ hd) := by
    intro h3
    have hd3 : d = 3 := hcase.elim (fun h => by omega) (fun h => by omega)
    exact identify_extra_step hd E hr hrd h3 hd3 hC (param := param ∘ φ)
      (ks' := σ kStar) (ss' := sStar * ε (σ kStar)) (fun n => by simp [x'])
      (hprec.comp hφ_mono.tendsto_atTop) (fun n => hC_eq (φ n)) (hdiag.comp hφ_mono.tendsto_atTop)
      (fun n => by rw [pairReadingK_translate_signedPerm E σ ε (x (φ n))]; exact (hacc (φ n)).left)
      (fun n => by
        have h1 := congrArg (Lattice.signedPerm σ ε) (hstepStar h3 n)
        rw [map_sub, map_zsmul, signedPerm_step] at h1
        change x' n (zStarLabel r) - x' n (yLabel 0) = _ at h1
        rw [h1, smul_smul]; simp [mul_comm])
      ht'_top hy'_lim_e
  exact ⟨φ, σ, ε, hφ_mono, hstep', hstepStar', ht'_top, hy'_lim_e⟩

end Percolation.Lattice.Packed
