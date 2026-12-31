/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Arithmetic

/-!
# Geometry forced by small penalties

Outline: `GUIDE.md` §10.17. The unit gap identifies both short edges. The mixed difference
excludes distinct axes and controls the ruler length. Exponential decay then bounds all the
additional labels logarithmically in the distance to the probe.
-/

@[expose] public section

namespace Percolation.Lattice.MixedRuler

open Finset

variable {d : ℕ} {K : Site d → ℝ}

private theorem exists_unit_step_of_close {i : Fin d} (E : KernelExpansion d K)
    {x : Site d} {q M : ℝ} (hM : 2 / M ≤ E.unitGap) (hq : |q - K (step i)| < 1 / M)
    (hx : |K x - q| < 1 / M) : ∃ (k : Fin d) (ε : ℤˣ), x = ε • step k := by
  by_contra! h
  have hgap := E.unitGap_le i x fun j =>
    ⟨by simpa using h j 1, by simpa [Units.smul_def] using h j (-1)⟩
  apply hgap.not_gt
  calc |K x - K (step i)| ≤ |K x - q| + |q - K (step i)| := abs_sub_le _ _ _
    _ < 1 / M + 1 / M := add_lt_add hx hq
    _ = 2 / M := by ring
    _ ≤ E.unitGap := hM

private theorem prod_le_factor {b i : ℕ} (hi : i < b) {f : ℕ → ℝ}
    (hf : ∀ j < b, 0 ≤ f j ∧ f j ≤ 1) : ∏ j ∈ range b, f j ≤ f i := by
  rw [← mul_prod_erase _ _ (mem_range.2 hi)]
  exact mul_le_of_le_one_right (hf i hi).1 (prod_le_one₀
    (fun j hj => (hf j (mem_range.1 (mem_of_mem_erase hj))).1)
    (fun j hj => (hf j (mem_range.1 (mem_of_mem_erase hj))).2))

/-- Compare a power with a rational power by raising both sides to its denominator. -/
private theorem le_fractional_power {a b r : ℝ} {m n : ℕ} (hm : m ≠ 0) (hb : 0 ≤ b)
    (hr : r * m = n) (h : a ^ m ≤ b ^ n) : a ≤ b ^ r := by
  refine le_of_pow_le_pow_left₀ hm (Real.rpow_nonneg hb _) ?_
  rwa [← Real.rpow_natCast (b ^ r) m, ← Real.rpow_mul hb, hr, Real.rpow_natCast]

/-- Once the axes agree, the mixed difference has the sign of the product of the
orientations, up to the quadratic error in the single steps. -/
private theorem sound_hessian_from_parallel (E : KernelExpansion d K)
    {C₀ C₁ cW CW n h du η : ℝ} (hC₀_pos : 0 < C₀) (hC₁_nn : 0 ≤ C₁) (hcW_pos : 0 < cW)
    (hn_pos : 0 < n) {ke : Fin d} {ε δ : ℤˣ}
    {y : Site d}
    (hW_lo : cW ≤ n * iteratedFDeriv ℝ 2 E.norm (siteVec y)
      ![Pi.single ke 1, Pi.single ke 1])
    (hW_hi : n * iteratedFDeriv ℝ 2 E.norm (siteVec y)
      ![Pi.single ke 1, Pi.single ke 1] ≤ CW)
    (h2_diff : |h - iteratedFDeriv ℝ 2 E.norm (siteVec y)
      ![siteVec (ε • step ke), siteVec (δ • step ke)]| ≤ C₁ * η ^ 2)
    (hC₁η2_le : C₁ * η ^ 2 ≤ |h| / 2) (hη8_le : η ^ 8 ≤ |h| ^ 6) (hdu_le_η : |du| ≤ η)
    (h1step_y : (1 + |(y ke : ℝ)|) / (C₀ * n) ≤ |du|) :
    let σ : ℤ := (ε : ℤ) * (δ : ℤ)
    let W := n * iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single ke 1, Pi.single ke 1]
    cW ≤ W ∧ W ≤ CW ∧
    (2 * cW / 3) / n ≤ |h| ∧ |h| ≤ 2 * CW / n ∧
    |h - (σ : ℝ) * W / n| ≤ C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ) ∧
    |(y ke : ℝ)| ≤ C₀ * (2 * CW) ^ (3 / 4 : ℝ) * n ^ (1 / 4 : ℝ) := by
  intro σ W
  have hW_pos : 0 < W := hcW_pos.trans_le hW_lo
  have hCW : 0 < CW := hW_pos.trans_le hW_hi
  have hhess_eq : iteratedFDeriv ℝ 2 E.norm (siteVec y)
      ![siteVec (ε • step ke), siteVec (δ • step ke)] = (σ : ℝ) * W / n := by
    rw [siteVec_unit_smul_step, siteVec_unit_smul_step, E.norm_hessian_smul_smul]
    simp only [σ, W, Int.cast_mul]
    field_simp
  rw [hhess_eq] at h2_diff
  have habs_σW : |(σ : ℝ) * W / n| = W / n := by
    have hσabs : |(σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε * δ) with he | he <;>
        change |(((ε * δ : ℤˣ) : ℤ) : ℝ)| = 1 <;> simp [he]
    rw [abs_div, abs_mul, hσabs, one_mul, abs_of_pos hW_pos, abs_of_pos hn_pos]
  have hh_lo : (2 * cW / 3) / n ≤ |h| := by
    have h1 := abs_sub_abs_le_abs_sub ((σ : ℝ) * W / n) h
    rw [abs_sub_comm, habs_σW] at h1
    have h3 : cW / n ≤ W / n := div_le_div_of_nonneg_right hW_lo hn_pos.le
    have h4 : (2 * cW / 3) / n = (2 / 3) * (cW / n) := by ring
    linarith only [h1.trans (h2_diff.trans hC₁η2_le), h3, h4]
  have hh_hi : |h| ≤ 2 * CW / n := by
    have h1 := abs_sub_abs_le_abs_sub h ((σ : ℝ) * W / n)
    rw [habs_σW] at h1
    have h3 : W / n ≤ CW / n := div_le_div_of_nonneg_right hW_hi hn_pos.le
    have h4 : 2 * CW / n = 2 * (CW / n) := by ring
    linarith only [h1.trans (h2_diff.trans hC₁η2_le), h3, h4]
  have hh_approx : |h - (σ : ℝ) * W / n| ≤ C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ) := by
    have hη2_le : η ^ 2 ≤ |h| ^ (3 / 2 : ℝ) :=
      le_fractional_power (m := 4) (n := 6) (by decide) (abs_nonneg _) (by norm_num)
        (by rw [← pow_mul]; exact hη8_le)
    calc |h - (σ : ℝ) * W / n| ≤ C₁ * η ^ 2 := h2_diff
      _ ≤ C₁ * |h| ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hη2_le hC₁_nn
      _ ≤ C₁ * (2 * CW / n) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hh_hi (by norm_num)) hC₁_nn
      _ = C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ) := by
          rw [Real.div_rpow (by positivity) hn_pos.le _]; ring
  have hyke_le : |(y ke : ℝ)| ≤ C₀ * (2 * CW) ^ (3 / 4 : ℝ) * n ^ (1 / 4 : ℝ) := by
    have hdu_le : |du| ≤ (2 * CW) ^ (3 / 4 : ℝ) / n ^ (3 / 4 : ℝ) := by
      calc |du| ≤ η := hdu_le_η
        _ ≤ |h| ^ (3 / 4 : ℝ) :=
          le_fractional_power (by decide) (abs_nonneg _) (by norm_num) hη8_le
        _ ≤ (2 * CW / n) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hh_hi (by norm_num)
        _ = (2 * CW) ^ (3 / 4 : ℝ) / n ^ (3 / 4 : ℝ) := Real.div_rpow (by positivity) hn_pos.le _
    have hmul := (div_le_iff₀ (mul_pos hC₀_pos hn_pos)).1 (h1step_y.trans hdu_le)
    have hnsplit : n / n ^ (3 / 4 : ℝ) = n ^ (1 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num
    have h2 : |(y ke : ℝ)| ≤ C₀ * (2 * CW) ^ (3 / 4 : ℝ) * (n / n ^ (3 / 4 : ℝ)) := by
      have heq : (2 * CW) ^ (3 / 4 : ℝ) / n ^ (3 / 4 : ℝ) * (C₀ * n) =
          C₀ * (2 * CW) ^ (3 / 4 : ℝ) * (n / n ^ (3 / 4 : ℝ)) := by ring
      linarith only [hmul, heq]
    rwa [hnsplit] at h2
  exact ⟨hW_lo, hW_hi, hh_lo, hh_hi, hh_approx, hyke_le⟩

/-- The geometric penalties force parallel unit steps. Their mixed difference resolves
the transverse curvature and bounds the probe coordinate on the common axis. -/
theorem exists_parallel_steps_of_penalties (hd : 2 ≤ d) (E : KernelExpansion d K)
    {C₀ C₁ cW CW : ℝ} (hC₀2 : 2 ≤ C₀) (hC₁2 : 2 ≤ C₁) (hcW_pos : 0 < cW)
    (hscale : StepScale E C₀)
    (h2step : MixedBound E C₁ cW CW)
    {x : ℕ → Site d} (hx0 : x 0 = 0) {q M : ℝ}
    (hM_gap : 2 / M ≤ E.unitGap) (hq_err : |q - K (step ⟨0, Nat.lt_of_succ_lt hd⟩)| < 1 / M)
    (hM_Cstep : 8 * (max C₀ C₁) ^ 2 ≤ M) (hn_Cstep : max C₀ C₁ ≤ (supNorm (x 2) : ℝ))
    (hs : sPoly.eval (pairReadingK K x) ≠ 0)
    (hAB : |K (x 1) - q| < 1 / M) (hYZ : |K (x 3 - x 2) - q| < 1 / M)
    (hh_lt : |sPoly.eval (pairReadingK K x) / K (x 2)| < 2 / M)
    (hduv : (K (x 3) / K (x 2) - 1) ^ 8 + (K (x 2 - x 1) / K (x 2) - 1) ^ 8 <
      (sPoly.eval (pairReadingK K x) / K (x 2)) ^ 6) :
    ∃ (ke : Fin d) (ε δ : ℤˣ),
      x 1 = δ • step ke ∧ x 3 - x 2 = ε • step ke ∧
      let y := x 2
      let n : ℝ := (supNorm y : ℝ)
      let h : ℝ := sPoly.eval (pairReadingK K x) / K y
      let σ : ℤ := (ε : ℤ) * (δ : ℤ)
      let W := n * iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single ke 1, Pi.single ke 1]
      cW ≤ W ∧ W ≤ CW ∧
      (2 * cW / 3) / n ≤ |h| ∧ |h| ≤ 2 * CW / n ∧
      |h - (σ : ℝ) * W / n| ≤ C₁ * (2 * CW) ^ (3 / 2 : ℝ) / n ^ (3 / 2 : ℝ) ∧
      |(y ke : ℝ)| ≤ C₀ * (2 * CW) ^ (3 / 4 : ℝ) * n ^ (1 / 4 : ℝ) := by
  set y : Site d := x 2
  set n : ℝ := (supNorm y : ℝ)
  set μ := pairReadingK K x
  set h : ℝ := sPoly.eval μ / K y
  set Cst : ℝ := max C₀ C₁
  have hCst2 : 2 ≤ Cst := hC₀2.trans (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_Cstep
  have hn_C₀ : C₀ ≤ n := (le_max_left _ _).trans hn_Cstep
  have hn_C₁ : C₁ ≤ n := (le_max_right _ _).trans hn_Cstep
  have hn_pos : 0 < n := by linarith
  have hh_pos : 0 < |h| := abs_pos.2 (div_ne_zero hs (E.pos y).ne')
  obtain ⟨kf, δ, hfx⟩ := exists_unit_step_of_close E hM_gap hq_err hAB
  obtain ⟨ke, ε, hex⟩ := exists_unit_step_of_close E hM_gap hq_err hYZ
  have hx3 : x 3 = y + ε • step ke := by rw [← hex]; abel
  set du : ℝ := K (y + ε • step ke) / K y - 1
  set dv : ℝ := K (y - δ • step kf) / K y - 1
  set η : ℝ := max |du| |dv|
  have hη8_le : η ^ 8 ≤ |h| ^ 6 := by
    rw [Even.pow_abs (by decide : Even 6)]
    rw [hx3, hfx] at hduv
    rcases le_total |du| |dv| with hle | hle
    · rw [show η = |dv| from max_eq_right hle, Even.pow_abs (by decide : Even 8)]
      exact (le_add_of_nonneg_left (Even.pow_nonneg (by decide : Even 8) _)).trans hduv.le
    · rw [show η = |du| from max_eq_left hle, Even.pow_abs (by decide : Even 8)]
      exact (le_add_of_nonneg_right (Even.pow_nonneg (by decide : Even 8) _)).trans hduv.le
  have hh_le_inv : |h| ≤ 1 / (4 * Cst ^ 2) := by
    calc |h| ≤ 2 / M := hh_lt.le
      _ ≤ 2 / (8 * Cst ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_Cstep
      _ = 1 / (4 * Cst ^ 2) := by field_simp [(by linarith only [hCst2] : Cst ≠ 0)]; ring
  have hη_le_Cst : η ≤ 1 / Cst := by
    have h1 : |h| ≤ 1 / Cst ^ 2 := hh_le_inv.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [sq_nonneg Cst]))
    have h8 : η ^ 8 ≤ (1 / Cst) ^ 8 := by
      calc η ^ 8 ≤ |h| ^ 6 := hη8_le
        _ ≤ (1 / Cst ^ 2) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) h1 6
        _ = 1 / Cst ^ 12 := by rw [div_pow, one_pow, ← pow_mul]
        _ ≤ 1 / Cst ^ 8 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_right₀ (by linarith only [hCst2]) (by omega))
        _ = (1 / Cst) ^ 8 := by rw [div_pow, one_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) h8
  have hη_C₁ : η ≤ 1 / C₁ := hη_le_Cst.trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hC₁2]) (le_max_right _ _))
  have hh_eq_2 : h = (K y + K (y + ε • step ke - δ • step kf) -
      K (y + ε • step ke) - K (y - δ • step kf)) / K y := by
    simp only [h, eval_sPoly, μ, pairReadingK, hx0, sub_zero, hx3, hfx]; rfl
  obtain ⟨h2_diff, h2_perp, h2_par⟩ := h2step ke kf ε δ y hn_C₁ hη_C₁
  rw [← hh_eq_2] at h2_diff h2_perp
  have hC₁_nn : 0 ≤ C₁ := by linarith only [hC₁2]
  have hC₁η2_le : C₁ * η ^ 2 ≤ |h| / 2 := by
    have h4 : (C₁ * η ^ 2) ^ 4 ≤ (|h| / 2) ^ 4 := by
      have hch : C₁ ^ 2 * |h| ≤ 1 / 4 := by
        calc C₁ ^ 2 * |h| ≤ Cst ^ 2 * (1 / (4 * Cst ^ 2)) :=
              mul_le_mul (pow_le_pow_left₀ hC₁_nn (le_max_right _ _) 2) hh_le_inv (abs_nonneg _)
                (by positivity)
          _ = 1 / 4 := by field_simp [(by linarith only [hCst2] : Cst ≠ 0)]
      have hmul : C₁ ^ 4 * |h| ^ 2 ≤ (1 / 2 : ℝ) ^ 4 := by
        calc C₁ ^ 4 * |h| ^ 2 = (C₁ ^ 2 * |h|) ^ 2 := by ring
          _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hch 2
          _ = (1 / 2 : ℝ) ^ 4 := by norm_num
      calc (C₁ * η ^ 2) ^ 4 = C₁ ^ 4 * η ^ 8 := by ring
        _ ≤ C₁ ^ 4 * |h| ^ 6 := mul_le_mul_of_nonneg_left hη8_le (by positivity)
        _ = (C₁ ^ 4 * |h| ^ 2) * |h| ^ 4 := by ring
        _ ≤ (1 / 2 : ℝ) ^ 4 * |h| ^ 4 := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (|h| / 2) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
  have hkekf : ke = kf := by by_contra hne; linarith only [h2_perp hne, hC₁η2_le, hh_pos]
  subst hkekf
  obtain ⟨hW_lo, hW_hi⟩ := h2_par rfl
  refine ⟨ke, ε, δ, hfx, hex, ?_⟩
  have hlower := E.div_le_abs_div_sub_one hd ke ε (hscale.threshold.trans hn_C₀)
  refine sound_hessian_from_parallel E (by linarith only [hC₀2]) hC₁_nn hcW_pos hn_pos
    hW_lo hW_hi h2_diff hC₁η2_le hη8_le (le_max_left _ _) (le_trans ?_ hlower)
  have := E.scale_pos
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hscale.lower hn_pos.le)

/-- The height grows at most as the eighth root of the probe distance, whereas all
marks lie in a logarithmic box and perturb the probe ratio by an inverse square root. -/
theorem height_and_sites_le_of_penalties (hd : 0 < d) (E : KernelExpansion d K) {b : ℕ}
    {cW CW H h : ℝ} (hcW_pos : 0 < cW) (hcW_le : cW ≤ CW) (hH1 : 1 ≤ H)
    {ke : Fin d} {δ : ℤˣ} {y : Site d} {X : ℕ → Site d}
    (hn1 : 1 ≤ (supNorm y : ℝ)) (hh_lo : (2 * cW / 3) / (supNorm y : ℝ) ≤ |h|)
    (hh_hi : |h| ≤ 2 * CW / (supNorm y : ℝ))
    (hHQ : H ^ 16 * h ^ 2 < (∏ i ∈ Finset.range b, K (X i)) +
      (∏ i ∈ Finset.range b, K (X i - δ • step ke)))
    (hxsum : ∀ i < b, (K (X i - y) / K y - 1) ^ 4 < h ^ 2) :
    let n : ℝ := (supNorm y : ℝ)
    let lam : ℝ := E.norm (Pi.single ⟨0, hd⟩ 1)
    H ≤ max 1 ((9 / (2 * cW ^ 2)) ^ (1 / 16 : ℝ)) * n ^ (1 / 8 : ℝ) ∧
    (∀ i < b, (supNorm (X i) : ℝ) ≤
      ((|Real.log (2 * E.decayConst * Real.exp lam)| + |Real.log (4 * cW ^ 2 / 9)| + 2) / lam) *
        (1 + Real.log n)) ∧
    (∀ i < b, |K (y - X i) / K y - 1| ≤ (2 * CW) ^ (1 / 2 : ℝ) / n ^ (1 / 2 : ℝ)) := by
  intro n lam
  let i₀ : Fin d := ⟨0, hd⟩
  have hn_pos : 0 < n := by linarith
  have hlam : 0 < lam := E.norm_single_pos i₀
  have hCW : 0 < CW := hcW_pos.trans_le hcW_le
  have hP_le1 : ∏ i ∈ Finset.range b, K (X i) ≤ 1 :=
    prod_le_one₀ (fun _ _ => (E.pos _).le) (fun _ _ => E.le_one _)
  have hP'_le1 : ∏ i ∈ Finset.range b, K (X i - δ • step ke) ≤ 1 :=
    prod_le_one₀ (fun _ _ => (E.pos _).le) (fun _ _ => E.le_one _)
  have hh2_lo : (4 * cW ^ 2 / 9) / n ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs h]
    calc (4 * cW ^ 2 / 9) / n ^ 2 = ((2 * cW / 3) / n) ^ 2 := by ring
      _ ≤ |h| ^ 2 := pow_le_pow_left₀ (by positivity) hh_lo 2
  have hH_le : H ≤ max 1 ((9 / (2 * cW ^ 2)) ^ (1 / 16 : ℝ)) * n ^ (1 / 8 : ℝ) := by
    have hH16 : H ^ 16 ≤ (9 / (2 * cW ^ 2)) * n ^ 2 := by
      have h1 : H ^ 16 * ((4 * cW ^ 2 / 9) / n ^ 2) ≤ 2 := by
        calc H ^ 16 * ((4 * cW ^ 2 / 9) / n ^ 2) ≤ H ^ 16 * h ^ 2 :=
              mul_le_mul_of_nonneg_left hh2_lo (by positivity)
          _ ≤ _ := hHQ.le
          _ ≤ 2 := by linarith
      have h2 := (le_div_iff₀ (by positivity : 0 < (4 * cW ^ 2 / 9) / n ^ 2)).2 h1
      refine h2.trans_eq ?_; field_simp [hcW_pos.ne', hn_pos.ne']; ring
    have hH_raw := le_fractional_power (m := 16) (n := 1) (r := 1 / 16)
      (b := 9 / (2 * cW ^ 2) * n ^ 2) (by decide) (by positivity) (by norm_num)
      (by rw [pow_one]; exact hH16)
    rw [Real.mul_rpow (by positivity) (sq_nonneg n), ← Real.rpow_natCast n 2,
      ← Real.rpow_mul hn_pos.le, show (2 : ℕ) * (1 / 16 : ℝ) = (1 / 8 : ℝ) by norm_num] at hH_raw
    exact hH_raw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hn_pos.le _))
  have hX_le : ∀ i < b, (supNorm (X i) : ℝ) ≤
      ((|Real.log (2 * E.decayConst * Real.exp lam)| + |Real.log (4 * cW ^ 2 / 9)| + 2) / lam) *
        (1 + Real.log n) := fun i hi => by
    have hP_i : ∏ j ∈ Finset.range b, K (X j) ≤ K (X i) :=
      prod_le_factor hi fun _ _ => ⟨(E.pos _).le, E.le_one _⟩
    have hP'_i : ∏ j ∈ Finset.range b, K (X j - δ • step ke) ≤ K (X i - δ • step ke) :=
      prod_le_factor hi fun _ _ => ⟨(E.pos _).le, E.le_one _⟩
    have hsup_sub : (supNorm (X i) : ℝ) - 1 ≤ (supNorm (X i - δ • step ke) : ℝ) := by
      have htri := supNorm_add_le (X i - δ • step ke) (δ • step ke)
      rw [sub_add_cancel] at htri
      rw [supNorm_unit_smul_step] at htri
      exact sub_le_iff_le_add.2 (by exact_mod_cast htri)
    have hbound (u : Site d) (hu : (supNorm (X i) : ℝ) - 1 ≤ supNorm u) :
        K u ≤ E.decayConst * Real.exp lam * Real.exp (-lam * (supNorm (X i) : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      refine (kernel_le_decay_exp hd E u).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) E.decayConst_pos.le)
      exact (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hlam.le)).trans_eq (by ring)
    have hKi := hbound (X i) (sub_le_self _ zero_le_one)
    have hKi' := hbound _ hsup_sub
    have hQ_exp : (4 * cW ^ 2 / 9) / n ^ 2 <
        2 * E.decayConst * Real.exp lam * Real.exp (-lam * (supNorm (X i) : ℝ)) := by
      have hh2_lt : h ^ 2 < _ := lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg h)
        (one_le_pow₀ hH1)) hHQ
      linarith
    have hlog := Real.log_lt_log (by positivity) hQ_exp
    have h2E_pos : 0 < 2 * E.decayConst * Real.exp lam :=
      mul_pos (mul_pos two_pos E.decayConst_pos) (Real.exp_pos _)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul h2E_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hlam_bound : lam * (supNorm (X i) : ℝ) ≤
        (|Real.log (2 * E.decayConst * Real.exp lam)| + |Real.log (4 * cW ^ 2 / 9)| + 2) *
          (1 + Real.log n) := by
      have h1 : Real.log (2 * E.decayConst * Real.exp lam) ≤
          |Real.log (2 * E.decayConst * Real.exp lam)| := le_abs_self _
      have h2 : -Real.log (4 * cW ^ 2 / 9) ≤ |Real.log (4 * cW ^ 2 / 9)| := neg_le_abs _
      have h3 : 0 ≤ (|Real.log (2 * E.decayConst * Real.exp lam)| +
          |Real.log (4 * cW ^ 2 / 9)|) * Real.log n := by positivity
      push_cast at hlog; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_comm]; exact hlam_bound
  have hqi_le : ∀ i < b, |K (y - X i) / K y - 1| ≤ (2 * CW) ^ (1 / 2 : ℝ) / n ^ (1 / 2 : ℝ) :=
    fun i hi => by
      have h4 : |K (y - X i) / K y - 1| ^ 4 ≤ |h| ^ 2 := by
        have hneg : K (y - X i) = K (X i - y) := by rw [← E.kernel_neg (X i - y), neg_sub]
        rw [hneg, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, sq_abs]
        exact (hxsum i hi).le
      calc |K (y - X i) / K y - 1| ≤ |h| ^ (1 / 2 : ℝ) :=
            le_fractional_power (by decide) (abs_nonneg _) (by norm_num) h4
        _ ≤ (2 * CW / n) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hh_hi (by norm_num)
        _ = (2 * CW) ^ (1 / 2 : ℝ) / n ^ (1 / 2 : ℝ) := Real.div_rpow (by positivity) hn_pos.le _
  exact ⟨hH_le, hX_le, hqi_le⟩

end Percolation.Lattice.MixedRuler
