/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.MetricSpace.Sequences
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Extract

/-!
# Limiting station directions

Extract limiting directions at a common scale. The cross responses determine the signs
of the distinguished coordinates and force zero components in the other step directions.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Recover the diagonal norm from the exponent brackets when the rank is deficient. -/
private lemma diagonal_rate_of_brackets (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) (hlt : r < d) {param : ℕ → PackedParam} {x : ℕ → ℕ → Site d}
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {y : Fin r → Fin d → ℝ}
    (hρ_pos : ∀ n, 0 < (param n).rhoDen)
    (hρ_lo : Tendsto (fun n => ((param n).rhoNumLo : ℝ) / (param n).rhoDen) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
        E.norm (Pi.single (axis₀ hd) 1))))
    (hρ_hi : Tendsto (fun n => ((param n).rhoNumHi : ℝ) / (param n).rhoDen) atTop
      (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) /
        E.norm (Pi.single (axis₀ hd) 1))))
    (hacc : ∀ n, Accepts ((group3Tests (param n) d r).take 2) (pairReadingK K (x n)))
    (ht_top : Tendsto (fun n => -Real.log (K (x (φ n) (yLabel 0) - x (φ n) 0)) /
      E.norm (Pi.single (axis₀ hd) 1)) atTop atTop)
    (hy_lim : ∀ i : Fin r, Tendsto (fun n =>
      (-Real.log (K (x (φ n) (yLabel 0) - x (φ n) 0)) /
        E.norm (Pi.single (axis₀ hd) 1))⁻¹ •
      (fun j => ((x (φ n) (yLabel i.val) - x (φ n) 0) j : ℝ))) atTop (𝓝 (y i)))
    (hy_ne : y (axis₀ hr) ≠ y (axis₁ hr)) :
    E.norm (y (axis₀ hr) - y (axis₁ hr)) =
      E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  let x0 : ℕ → ℕ → Site d := fun n u => x (φ n) u - x (φ n) 0
  let t : ℕ → ℝ := fun n => -Real.log (K (x0 n (yLabel 0))) / lam
  have hdiff_lim : Tendsto (fun n =>
      (t n)⁻¹ • (fun a => ((x0 n (yLabel 0) - x0 n (yLabel 1)) a : ℝ)))
      atTop (𝓝 (y (axis₀ hr) - y (axis₁ hr))) :=
    ((hy_lim (axis₀ hr)).sub (hy_lim (axis₁ hr))).congr fun n => by
      ext a; simp [Pi.smul_apply, smul_eq_mul, mul_sub, t, x0, lam]
  have hlog_lim := tendsto_neg_log_kernel_of_direction hd E ht_top (sub_ne_zero.2 hy_ne) hdiff_lim
  have hbr : ∀ᶠ n in atTop,
      ((param (φ n)).rhoNumLo : ℝ) / (param (φ n)).rhoDen * lam ≤
        -Real.log (K (x0 n (yLabel 0) - x0 n (yLabel 1))) / t n ∧
      -Real.log (K (x0 n (yLabel 0) - x0 n (yLabel 1))) / t n ≤
        ((param (φ n)).rhoNumHi : ℝ) / (param (φ n)).rhoDen * lam := by
    filter_upwards [ht_top.eventually_gt_atTop 0] with n htp
    obtain ⟨h1, h2⟩ := accepts_group3_brackets_extract E hlt (hacc (φ n))
    have hq_pos : (0 : ℝ) < (param (φ n)).rhoDen := Nat.cast_pos.2 (hρ_pos (φ n))
    have h1' := Real.log_lt_log (pow_pos (E.pos _) _) h1
    have h2' := Real.log_lt_log (pow_pos (E.pos _) _) h2
    rw [Real.log_pow, Real.log_pow] at h1' h2'
    have hK_eq : K (x (φ n) (yLabel 1) - x (φ n) (yLabel 0)) =
        K (x0 n (yLabel 0) - x0 n (yLabel 1)) := by
      rw [← E.kernel_neg, neg_sub]; congr 1; simp [x0]
    rw [hK_eq] at h1' h2'
    have ht_eq : -Real.log (K (x (φ n) (yLabel 0) - x (φ n) 0)) = t n * lam :=
      (div_mul_cancel₀ _ hlam_pos.ne').symm
    have h1'' : ((param (φ n)).rhoNumLo : ℝ) * (t n * lam) <
        (param (φ n)).rhoDen * (-Real.log (K (x0 n (yLabel 0) - x0 n (yLabel 1)))) := by
      rw [← ht_eq]; linarith
    have h2'' : (param (φ n)).rhoDen * (-Real.log (K (x0 n (yLabel 0) - x0 n (yLabel 1)))) <
        ((param (φ n)).rhoNumHi : ℝ) * (t n * lam) := by
      rw [← ht_eq]; linarith
    constructor
    · rw [le_div_iff₀ htp]
      have : ((param (φ n)).rhoNumLo : ℝ) / (param (φ n)).rhoDen * lam * t n =
          ((param (φ n)).rhoNumLo : ℝ) * (t n * lam) / (param (φ n)).rhoDen := by ring
      rw [this, div_le_iff₀ hq_pos]; linarith
    · rw [div_le_iff₀ htp]
      have : ((param (φ n)).rhoNumHi : ℝ) / (param (φ n)).rhoDen * lam * t n =
          ((param (φ n)).rhoNumHi : ℝ) * (t n * lam) / (param (φ n)).rhoDen := by ring
      rw [this, le_div_iff₀ hq_pos]; linarith
  have hlo_lim : Tendsto (fun n => ((param (φ n)).rhoNumLo : ℝ) / (param (φ n)).rhoDen * lam)
      atTop (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1))) := by
    have h := (hρ_lo.comp hφ_mono.tendsto_atTop).mul_const lam
    rwa [div_mul_cancel₀ _ hlam_pos.ne'] at h
  have hhi_lim : Tendsto (fun n => ((param (φ n)).rhoNumHi : ℝ) / (param (φ n)).rhoDen * lam)
      atTop (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1))) := by
    have h := (hρ_hi.comp hφ_mono.tendsto_atTop).mul_const lam
    rwa [div_mul_cancel₀ _ hlam_pos.ne'] at h
  exact le_antisymm
    (le_of_tendsto_of_tendsto hlog_lim hhi_lim (hbr.mono fun _ h => h.2))
    (le_of_tendsto_of_tendsto hlo_lim hlog_lim (hbr.mono fun _ h => h.1))

/-- Extract a subsequence with constant unit steps `(k, s)` and
convergent rescaled station directions `Y_i / t_n → y_i`. -/
theorem exists_subseq_station_limits (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) {C : ℕ} (hC : 1 ≤ C)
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
    (hacc : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r ++
      (if r < d then (group3Tests (param n) d r).take 2 else [])) (pairReadingK K (x n))) :
    ∃ (φ : ℕ → ℕ) (k : Fin r → Fin d) (s : Fin r → ℤˣ) (kStar : Fin d) (sStar : ℤˣ)
      (y : Fin r → Fin d → ℝ),
      StrictMono φ ∧
      let x0 : ℕ → ℕ → Site d := fun n u => x (φ n) u - x (φ n) 0
      let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
      let t : ℕ → ℝ := fun n => -Real.log (K (x0 n (yLabel 0))) / lam
      (∀ n (i : Fin r), x0 n (zLabel r i.val) - x0 n (yLabel (basePerm r i.val)) =
        (s i : ℤ) • step (k i)) ∧
      (r = 3 → ∀ n, x0 n (zStarLabel r) - x0 n (yLabel 0) = (sStar : ℤ) • step kStar) ∧
      Tendsto t atTop atTop ∧
      (∀ i : Fin r, Tendsto (fun n => (t n)⁻¹ • (fun j => (x0 n (yLabel i.val) j : ℝ)))
        atTop (𝓝 (y i))) ∧
      (∀ i : Fin r, E.norm (y i) = lam) ∧
      (∀ i j : Fin r, i ≠ j → y i ≠ y j) ∧
      (r < d → E.norm (y (axis₀ hr) - y (axis₁ hr)) =
        E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)) := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  have hg2 := fun n => accepts_group2_extract E hr (by rw [hC_eq n]; omega) (hacc n).left.right
  obtain ⟨φ₁, ks, ksStar, hφ₁_mono, hstep1, hstepStar1, ha_lim, ht1_top, hnorm_div_t1⟩ :=
    exists_subseq_constant_steps hd E hr hC hprec hC_eq hunit hacc
  let x1 : ℕ → ℕ → Site d := fun n u => x (φ₁ n) u - x (φ₁ n) 0
  let t1 : ℕ → ℝ := fun n => -Real.log (K (x1 n (yLabel 0))) / lam
  have hbdd_ev : ∀ᶠ n in atTop,
      (fun i : Fin r => (t1 n)⁻¹ • (fun j => (x1 n (yLabel i.val) j : ℝ))) ∈
        Metric.closedBall (0 : Fin r → Fin d → ℝ) 2 := by
    have hall : ∀ᶠ n in atTop, ∀ i : Fin r,
        E.norm (fun j => (x1 n (yLabel i.val) j : ℝ)) / t1 n < 2 * lam :=
      (Set.finite_univ.eventually_all.2 fun i _ =>
        (hnorm_div_t1 i).eventually (gt_mem_nhds (by linarith))).mono fun n hn i =>
        hn i (Set.mem_univ i)
    filter_upwards [ht1_top.eventually_gt_atTop 0, hall] with n htp hlt
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htp)]
    have hmul := E.mul_norm_le_norm (axis₀ hd) (fun j => (x1 n (yLabel i.val) j : ℝ))
    have hi := hlt i
    rw [div_lt_iff₀ htp] at hi
    rw [inv_mul_le_iff₀ htp]
    nlinarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hbdd_ev
  obtain ⟨y, _, ψ₂, hψ₂_mono, hψ₂_lim⟩ :=
    (isCompact_closedBall (0 : Fin r → Fin d → ℝ) 2).tendsto_subseq
      (x := fun n => fun i : Fin r =>
        (t1 (n + N1))⁻¹ • (fun j => (x1 (n + N1) (yLabel i.val) j : ℝ)))
      fun n => hN1 (n + N1) (by omega)
  let φ₂ : ℕ → ℕ := fun n => ψ₂ n + N1
  have hφ₂_mono : StrictMono φ₂ := fun a b hab => Nat.add_lt_add_right (hψ₂_mono hab) N1
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have ht_top : Tendsto (t1 ∘ φ₂) atTop atTop := ht1_top.comp hφ₂_mono.tendsto_atTop
  have hy_lim : ∀ i : Fin r, Tendsto (fun n =>
      (t1 (φ₂ n))⁻¹ • (fun j => (x1 (φ₂ n) (yLabel i.val) j : ℝ))) atTop (𝓝 (y i)) := fun i =>
    (continuous_apply i).tendsto y |>.comp hψ₂_lim
  have hy_norm : ∀ i : Fin r, E.norm (y i) = lam := fun i => by
    have h1 := (hnorm_div_t1 i).comp hφ₂_mono.tendsto_atTop
    have h2 : Tendsto (fun n => E.norm (fun j => (x1 (φ₂ n) (yLabel i.val) j : ℝ)) / t1 (φ₂ n))
        atTop (𝓝 (E.norm (y i))) := by
      refine ((continuous_rate hd E).tendsto (y i) |>.comp (hy_lim i)).congr' ?_
      filter_upwards [ht_top.eventually_gt_atTop 0] with n htp
      dsimp only [Function.comp_apply] at htp ⊢
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htp), inv_mul_eq_div]
    exact tendsto_nhds_unique h2 h1
  have hy_ne : ∀ i j : Fin r, i ≠ j → y i ≠ y j := fun i j hij heq => by
    have hcij : Tendsto (fun n => K (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)) /
        K (x1 (φ₂ n) (yLabel 0))) atTop (𝓝 0) :=
      tendsto_of_prec_mul_lt_one (hprec.comp hφ_mono.tendsto_atTop) tendsto_const_nhds
        (Eventually.of_forall fun n => by
          dsimp only [Function.comp_apply, x1, φ]
          rw [sub_zero, sub_sub_sub_cancel_right]
          exact (hg2 (φ₁ (φ₂ n))).2.2.1 i.val i.isLt j.val j.isLt (fun h => hij (Fin.ext h)))
    have hlt_a0 : ∀ᶠ n in atTop,
        K (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)) < K (x1 (φ₂ n) (yLabel 0)) := by
      filter_upwards [hcij.eventually (gt_mem_nhds zero_lt_one)] with n hn
      exact (div_lt_one (E.pos _)).1 hn
    have hK_zero : Tendsto (fun n => K (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => (E.pos _).le)
        (hlt_a0.mono fun _ h => h.le) ((ha_lim (axis₀ hr)).comp hφ₂_mono.tendsto_atTop)
    have hsup_diff := tendsto_supNorm_of_kernel_tendsto_zero E hK_zero
    have hq_diff := tendsto_neg_log_kernel_div_norm hd E hsup_diff
    have hdiff_lim : Tendsto (fun n =>
        (t1 (φ₂ n))⁻¹ • (fun a => ((x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)) a : ℝ)))
        atTop (𝓝 0) := by
      have h := (hy_lim j).sub (hy_lim i)
      rw [heq, sub_self] at h
      exact h.congr fun n => by ext a; simp [mul_sub]
    have hξ0 : Tendsto (fun n =>
        E.norm (fun a => ((x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)) a : ℝ)) /
          t1 (φ₂ n)) atTop (𝓝 0) := by
      have h := (continuous_rate hd E).tendsto 0 |>.comp hdiff_lim
      rw [map_zero] at h
      refine h.congr' ?_
      filter_upwards [ht_top.eventually_gt_atTop 0] with n htp
      dsimp only [Function.comp_apply] at htp ⊢
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htp), inv_mul_eq_div]
    have hneg_ge : ∀ᶠ n in atTop, lam ≤
        -Real.log (K (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val))) / t1 (φ₂ n) := by
      filter_upwards [ht_top.eventually_gt_atTop 0, hlt_a0] with n htp hlt
      dsimp only [Function.comp_apply] at htp
      have hlog_le := Real.log_le_log (E.pos _) hlt.le
      rw [le_div_iff₀ htp]
      dsimp only [t1] at htp ⊢
      have : lam * (-Real.log (K (x1 (φ₂ n) (yLabel 0))) / lam) =
          -Real.log (K (x1 (φ₂ n) (yLabel 0))) := mul_div_cancel₀ _ hlam_pos.ne'
      linarith
    have hneg_zero : Tendsto (fun n =>
        -Real.log (K (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val))) / t1 (φ₂ n))
        atTop (𝓝 0) := by
      have hp := hq_diff.mul hξ0
      rw [one_mul] at hp
      refine hp.congr' ?_
      filter_upwards [ht_top.eventually_gt_atTop 0, hsup_diff.eventually_ge_atTop 1] with n htp hs1
      dsimp only [Function.comp_apply] at htp
      have hne : (fun a => ((x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)) a : ℝ)) ≠ 0 := by
        intro h0; have := norm_intCast (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val))
        rw [h0, norm_zero] at this
        have : (1 : ℝ) ≤ supNorm (x1 (φ₂ n) (yLabel j.val) - x1 (φ₂ n) (yLabel i.val)) := by
          exact_mod_cast hs1
        linarith
      exact div_mul_div_cancel₀ (E.norm_pos_of_ne_zero hne).ne'
    have hle0 : lam ≤ 0 := ge_of_tendsto hneg_zero hneg_ge
    linarith
  have hrho_eq : r < d → E.norm (y (axis₀ hr) - y (axis₁ hr)) =
      E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) := fun hlt =>
    diagonal_rate_of_brackets hd E hr hlt hφ_mono hρ_pos (hρ_lo hlt) (hρ_hi hlt)
      (fun n => by have hr3 := (hacc n).right; simp only [hlt, ↓reduceIte] at hr3; exact hr3)
      ht_top hy_lim (hy_ne (axis₀ hr) (axis₁ hr) (by simp [Fin.ext_iff]))
  refine ⟨φ, fun i => (ks i).1, fun i => (ks i).2, ksStar.1, ksStar.2, y, hφ_mono,
    fun n i => by
      dsimp only [φ, Function.comp_apply]; rw [sub_sub_sub_cancel_right]; exact hstep1 (φ₂ n) i,
    fun h3 n => by
      dsimp only [φ, Function.comp_apply]; rw [sub_sub_sub_cancel_right]
      exact hstepStar1 h3 (φ₂ n),
    ht_top, hy_lim, hy_norm, hy_ne, hrho_eq⟩

/-- A vanishing transverse derivative forces the corresponding coordinate to vanish. -/
theorem coord_eq_zero_of_deriv_eq_zero (hd : 2 ≤ d) (E : KernelExpansion d K)
    {v : Fin d → ℝ} (k : Fin d) (h : fderiv ℝ E.norm v (Pi.single k 1) = 0) : v k = 0 := by
  by_contra hk
  have hv : v ≠ 0 := fun hv => hk (by simp [hv])
  have hpos := div_pos (abs_pos.2 hk) (mul_pos (mul_pos two_pos E.scale_pos) (norm_pos_iff.2 hv))
  exact (ne_of_gt (hpos.trans_le (E.div_le_abs_fderiv_norm_single hd k))) (by rw [h, abs_zero])

/-- Coordinate orthogonality and strict sign of limiting directions
`y i` along the extracted step directions `(k i, s i)`. -/
theorem station_limit_coordinates (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r : ℕ} (hr : 2 ≤ r) {C : ℕ} (hC : 1 ≤ C) {param : ℕ → PackedParam}
    {x0 : ℕ → ℕ → Site d} {k : Fin r → Fin d} {s : Fin r → ℤˣ} {y : Fin r → Fin d → ℝ}
    (hx00 : ∀ n, x0 n 0 = 0)
    (hprec : Tendsto (fun n => ((param n).prec : ℝ)) atTop atTop)
    (hC_eq : ∀ n, (param n).crossScale = C)
    (hdiag : Tendsto (fun n => ((param n).diagWApprox : ℝ)) atTop
      (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))))
    (hacc0 : ∀ n, Accepts (group1Tests (param n) r ++ group2Tests (param n) r)
      (pairReadingK K (x0 n)))
    (hstep : ∀ n (i : Fin r), x0 n (zLabel r i.val) - x0 n (yLabel (basePerm r i.val)) =
      (s i : ℤ) • step (k i))
    (ht_top : Tendsto (fun n => -Real.log (K (x0 n (yLabel 0))) /
      E.norm (Pi.single (axis₀ hd) 1)) atTop atTop)
    (hy_lim : ∀ i : Fin r, Tendsto (fun n =>
      (-Real.log (K (x0 n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1))⁻¹ •
      (fun j => (x0 n (yLabel i.val) j : ℝ))) atTop (𝓝 (y i)))
    (hy_norm : ∀ i : Fin r, E.norm (y i) = E.norm (Pi.single (axis₀ hd) 1))
    (hy_ne : ∀ i j : Fin r, i ≠ j → y i ≠ y j) :
    (∀ i : Fin r, y ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩ (k i) = 0) ∧
    (∀ i : Fin r, ((s i : ℤ) : ℝ) *
      fderiv ℝ E.norm (y i - y ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩) (Pi.single (k i) 1) =
        E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2) ∧
    (∀ i : Fin r, 0 < ((s i : ℤ) : ℝ) * y i (k i)) ∧
    (∀ i j : Fin r, j ≠ i → y j (k i) = 0) := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  let t : ℕ → ℝ := fun n => -Real.log (K (x0 n (yLabel 0))) / lam
  have hlam_pos : 0 < lam := E.norm_single_pos (axis₀ hd)
  have hρ_pos_val : 0 < E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) := by
    have ⟨_, hρ1, _, _, _⟩ := calibration_bounds hd E
    exact (lt_div_iff₀ hlam_pos).1 hρ1 |>.trans_le' (by linarith)
  have hg1 := fun n => accepts_group1_extract E hr (hacc0 n).left
  have hg2 := fun n => accepts_group2_extract E hr (by rw [hC_eq n]; omega) (hacc0 n).right
  have hy_nonzero : ∀ i : Fin r, y i ≠ 0 := fun i h0 => by
    have := hy_norm i; rw [h0, map_zero] at this; linarith
  have hf_vec : ∀ (a : Fin d) (u : ℤˣ),
      (fun j => (((u : ℤ) • step a) j : ℝ)) = ((u : ℤ) : ℝ) • Pi.single a (1 : ℝ) := fun a u =>
    siteVec_unit_smul_step u a
  have hy_pi_zero : ∀ i : Fin r, y ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩ (k i) = 0 := by
    intro i
    let piI : Fin r := ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩
    have hq0 : Tendsto (fun n => (qForm r i.val 0).eval (pairReadingK K (x0 n))) atTop (𝓝 0) :=
      tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
        (Eventually.of_forall fun n => by simpa only [sub_zero] using (hg1 n).2.1 i.val i.isLt)
    have hlog0 : Tendsto (fun n => Real.log (K (x0 n (yLabel piI.val) + (s i : ℤ) • step (k i)) /
        K (x0 n (yLabel piI.val)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 1 - (qForm r i.val 0).eval (pairReadingK K (x0 n)))
          atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub hq0
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h2
      refine h2.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [eval_qForm E _ (by unfold zLabel; omega) (by unfold yLabel; omega), sub_sub_cancel,
        hx00 n, sub_zero, sub_zero, eq_add_of_sub_eq' (hstep n i)]
    have hdir := tendsto_log_ratio_of_direction E (f := (s i : ℤ) • step (k i)) ht_top
      (hy_nonzero piI)
      (hy_lim piI)
    have hfd0 : fderiv ℝ E.norm (y piI) (fun j => (((s i : ℤ) • step (k i)) j : ℝ)) = 0 := by
      have := tendsto_nhds_unique hdir hlog0; linarith
    rw [hf_vec, map_smul, smul_eq_mul] at hfd0
    have hs_ne : ((s i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero (s i))
    exact coord_eq_zero_of_deriv_eq_zero hd E (k i) (mul_eq_zero.1 hfd0 |>.resolve_left hs_ne)
  have hy_diag_fd : ∀ i : Fin r,
      ((s i : ℤ) : ℝ) * fderiv ℝ E.norm (y i - y ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩)
        (Pi.single (k i) 1) =
        E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2 := by
    intro i
    let piI : Fin r := ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩
    have hw_lim : Tendsto (fun n => (wForm r i.val i.val).eval (pairReadingK K (x0 n))) atTop
        (𝓝 (Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2))) :=
      tendsto_of_prec_mul_lt_one hprec hdiag
        (Eventually.of_forall fun n => (hg2 n).2.2.2.1 i.val i.isLt)
    have hlog_w : Tendsto (fun n => Real.log (K (x0 n (yLabel piI.val) - x0 n (yLabel i.val) +
        (s i : ℤ) • step (k i)) / K (x0 n (yLabel piI.val) - x0 n (yLabel i.val)))) atTop
        (𝓝 (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)) := by
      have h1 := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hw_lim
      rw [Real.log_exp] at h1
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [eval_wForm E _ i.isLt (basePerm_ne i.isLt).symm, eq_add_of_sub_eq' (hstep n i),
        show x0 n (yLabel i.val) - (x0 n (yLabel piI.val) + (s i : ℤ) • step (k i)) =
          -(x0 n (yLabel piI.val) - x0 n (yLabel i.val) + (s i : ℤ) • step (k i)) by abel,
        show x0 n (yLabel i.val) - x0 n (yLabel piI.val) =
          -(x0 n (yLabel piI.val) - x0 n (yLabel i.val)) by abel, E.kernel_neg, E.kernel_neg]
    have hdiff_lim : Tendsto (fun n => (t n)⁻¹ •
        (fun a => ((x0 n (yLabel piI.val) - x0 n (yLabel i.val)) a : ℝ))) atTop (𝓝 (y piI - y i)) :=
      ((hy_lim piI).sub (hy_lim i)).congr fun n => by
        ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, t, lam]; ring
    have hdiff_ne : y piI - y i ≠ 0 :=
      sub_ne_zero.2 (hy_ne piI i fun h => basePerm_ne i.isLt (congrArg Fin.val h))
    have hdir := tendsto_log_ratio_of_direction E (f := (s i : ℤ) • step (k i)) ht_top
      hdiff_ne hdiff_lim
    have heq := tendsto_nhds_unique hdir hlog_w
    rw [hf_vec, map_smul, smul_eq_mul, show y piI - y i = -(y i - y piI) by abel,
      E.fderiv_norm_neg] at heq
    change -(((s i : ℤ) : ℝ) * -fderiv ℝ E.norm (y i - y piI) (Pi.single (k i) 1)) = _ at heq
    linarith
  have hy_self_pos : ∀ i : Fin r, 0 < ((s i : ℤ) : ℝ) * y i (k i) := fun i => by
    let piI : Fin r := ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩
    have hfd := hy_diag_fd i
    have hpos : 0 < ((s i : ℤ) : ℝ) * fderiv ℝ E.norm (y i - y piI) (Pi.single (k i) 1) := by
      linarith
    have h_eq : y i (k i) = (y i - y piI) (k i) := by
      simp only [Pi.sub_apply, piI, hy_pi_zero i, sub_zero]
    rw [h_eq]
    rcases Int.units_eq_one_or (s i) with hs1 | hsm1
    · rw [hs1, Units.val_one, Int.cast_one, one_mul] at hpos ⊢
      exact (E.fderiv_norm_single_pos_iff hd (k := k i)).1 hpos
    · rw [hsm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hpos ⊢
      have hneg : 0 < fderiv ℝ E.norm (-(y i - y piI)) (Pi.single (k i) 1) := by
        rw [E.fderiv_norm_neg]; exact hpos
      simpa using (E.fderiv_norm_single_pos_iff hd (k := k i)).1 hneg
  have hy_off_zero : ∀ i j : Fin r, j ≠ i → y j (k i) = 0 := fun i j hji => by
    let piI : Fin r := ⟨basePerm r i.val, basePerm_lt hr i.isLt⟩
    by_cases hjb : j = piI
    · subst hjb; exact hy_pi_zero i
    · have hjb_v : j.val ≠ basePerm r i.val := fun h => hjb (Fin.ext h)
      have hji_v : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hw1 : Tendsto (fun n => (wForm r i.val j.val).eval (pairReadingK K (x0 n)))
          atTop (𝓝 1) :=
        tendsto_of_prec_mul_lt_one hprec tendsto_const_nhds
          (Eventually.of_forall fun n =>
            ((hg2 n).2.2.2.2.1 i.val i.isLt j.val j.isLt hjb_v hji_v).1)
      have hlog0 : Tendsto (fun n => Real.log (K (x0 n (yLabel piI.val) - x0 n (yLabel j.val) +
          (s i : ℤ) • step (k i)) / K (x0 n (yLabel piI.val) - x0 n (yLabel j.val))))
          atTop (𝓝 0) := by
        have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hw1
        rw [Real.log_one] at h1
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_apply]
        rw [eval_wForm E _ j.isLt hjb_v, eq_add_of_sub_eq' (hstep n i),
          show x0 n (yLabel j.val) - (x0 n (yLabel piI.val) + (s i : ℤ) • step (k i)) =
            -(x0 n (yLabel piI.val) - x0 n (yLabel j.val) + (s i : ℤ) • step (k i)) by abel,
          show x0 n (yLabel j.val) - x0 n (yLabel piI.val) =
            -(x0 n (yLabel piI.val) - x0 n (yLabel j.val)) by abel, E.kernel_neg, E.kernel_neg]
      have hdiff_lim : Tendsto (fun n => (t n)⁻¹ •
          (fun a => ((x0 n (yLabel piI.val) - x0 n (yLabel j.val)) a : ℝ))) atTop
          (𝓝 (y piI - y j)) :=
        ((hy_lim piI).sub (hy_lim j)).congr fun n => by
          ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, t, lam]; ring
      have hdir := tendsto_log_ratio_of_direction E (f := (s i : ℤ) • step (k i)) ht_top
        (sub_ne_zero.2 (hy_ne piI j (Ne.symm hjb)))
        hdiff_lim
      have hfd0 : fderiv ℝ E.norm (y piI - y j) (fun a => (((s i : ℤ) • step (k i)) a : ℝ)) = 0 :=
        by have := tendsto_nhds_unique hdir hlog0; linarith
      rw [hf_vec, map_smul, smul_eq_mul] at hfd0
      have hs_ne : ((s i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero (s i))
      have h0 := coord_eq_zero_of_deriv_eq_zero hd E (k i)
        (mul_eq_zero.1 hfd0 |>.resolve_left hs_ne)
      simp only [Pi.sub_apply, piI, hy_pi_zero i, zero_sub, neg_eq_zero] at h0
      exact h0
  exact ⟨hy_pi_zero, hy_diag_fd, hy_self_pos, hy_off_zero⟩

end Percolation.Lattice.Packed
