/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.SecondDifference
public import Percolation.Undecidability.Lattice.FixedBias.Packed.AxialRatio

/-!
# Diagonal and box readings

Compare powers of the axial and diagonal readings by their exponential rates. The two
second differences used in the box test have matching leading terms on axial rays.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- If the two rays have strictly ordered exponential costs after weighting by the
exponents, the quotient tends to zero. This covers both sides of the rational bracket. -/
private theorem tendsto_pow_div_of_rate (hd : 2 ≤ d) (E : KernelExpansion d K)
    {x y : ℕ → Site d} {u v : Fin d → ℝ} {a b : ℕ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • siteVec (x n)) atTop (𝓝 u))
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • siteVec (y n)) atTop (𝓝 v))
    (hgap : (b : ℝ) * E.norm v < (a : ℝ) * E.norm u) :
    Tendsto (fun n => K (x n) ^ a / K (y n) ^ b) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (tendsto_neg_log_kernel_of_direction hd E ht hu hx).const_mul (a : ℝ)
  have h2 := (tendsto_neg_log_kernel_of_direction hd E ht hv hy).const_mul (b : ℝ)
  have h := (h2.sub h1).neg_mul_atTop (sub_neg.mpr hgap) ht
  refine (Real.tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [← Real.exp_log (div_pos (pow_pos (E.pos (x n)) a) (pow_pos (E.pos (y n)) b)),
    Real.log_div (pow_pos (E.pos _) _).ne' (pow_pos (E.pos _) _).ne', Real.log_pow, Real.log_pow]
  congr 1
  field_simp
  ring

/-- The normalized axial stations converge to the corresponding coordinate vectors. -/
theorem tendsto_axis (i : Fin d) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • siteVec (n • step i)) atTop (𝓝 (Pi.single i 1)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [siteVec_nsmul_step, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

/-- The difference between two normalized stations converges to the diagonal. -/
theorem tendsto_diagonal (i j : Fin d) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • siteVec (n • step i - n • step j)) atTop
      (𝓝 (Pi.single i 1 - Pi.single j 1)) :=
  ((tendsto_axis i).sub (tendsto_axis j)).congr fun n => by rw [siteVec_sub, smul_sub]

/-- Lower exponent test. -/
theorem tendsto_pow_ratio_axial (hd : 2 ≤ d) (E : KernelExpansion d K)
    {i j : Fin d} (hij : i ≠ j) {a b : ℕ}
    (hgap : (b : ℝ) * E.norm (Pi.single i 1) < (a : ℝ) * E.norm (Pi.single i 1 - Pi.single j 1)) :
    Tendsto (fun n : ℕ => K (n • step i - n • step j) ^ a / K (n • step i) ^ b) atTop (𝓝 0) :=
  tendsto_pow_div_of_rate hd E (single_sub_single_ne_zero hij) (by simp)
    (tendsto_diagonal i j) (tendsto_axis i) hgap

/-- Upper exponent test. -/
theorem tendsto_pow_ratio_axial_rev (hd : 2 ≤ d) (E : KernelExpansion d K)
    {i j : Fin d} (hij : i ≠ j) {a b : ℕ}
    (hgap : (a : ℝ) * E.norm (Pi.single i 1 - Pi.single j 1) < (b : ℝ) * E.norm (Pi.single i 1)) :
    Tendsto (fun n : ℕ => K (n • step i) ^ b / K (n • step i - n • step j) ^ a) atTop (𝓝 0) :=
  tendsto_pow_div_of_rate hd E (by simp) (single_sub_single_ne_zero hij)
    (tendsto_axis i) (tendsto_diagonal i j) hgap

/-- Write the symmetric logarithmic difference as the log of the box-test ratio. -/
theorem box_log_ratio_bound (E : KernelExpansion d K) {Y B : Site d} {L : ℕ}
    (hB : supNorm B ≤ L) (hY : max (4 * E.scale) (8 * (L : ℝ) + 16) ≤ supNorm Y) :
    |Real.log (K (Y + B) * K (Y - B) / K Y ^ 2) +
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![siteVec B, siteVec B]| ≤
      (d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 / (supNorm Y : ℝ) ^ 2 := by
  rw [Real.log_div (mul_pos (E.pos _) (E.pos _)).ne' (sq_pos_of_pos (E.pos _)).ne',
    Real.log_mul (E.pos _).ne' (E.pos _).ne', Real.log_pow, Nat.cast_ofNat]
  have hs := E.scale_pos
  have hB' : (supNorm B : ℝ) ≤ L := by exact_mod_cast hB
  refine (E.abs_log_symmDiff_add_hessian_le (by linarith [(le_max_left _ _).trans hY])
    (by linarith [(le_max_right _ _).trans hY])).trans ?_
  gcongr

/-- Raise a transverse ratio at zero offset to the power dictated by the box size. -/
theorem transverse_pow_bound (E : KernelExpansion d K) (L : ℕ)
    {Y : Site d} {k : Fin d} (hyk : Y k = 0)
    (hsup : E.scale ≤ (supNorm Y : ℝ)) :
    |Real.log ((K (Y + step k) / K Y) ^ (2 * L ^ 2)) +
      (L : ℝ) ^ 2 * iteratedFDeriv ℝ 2 E.norm (fun a => (Y a : ℝ))
        ![Pi.single k 1, Pi.single k 1]| ≤
      10 * (L : ℝ) ^ 2 * E.scale / (supNorm Y : ℝ) ^ 2 := by
  have htr := E.abs_log_transverse_step_add_le (k := k) 1 hsup
    (by rw [hyk, Int.cast_zero, abs_zero]; exact E.scale_pos.trans_le hsup)
  simp only [one_smul, Units.val_one, Int.cast_one, one_mul] at htr
  rw [Function.update_eq_self_iff.2 (by simp [hyk]),
    hyk, Int.cast_zero, zero_add, abs_zero, add_zero, one_pow, mul_one] at htr
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hpos2L : (0 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by positivity
  set Hk := iteratedFDeriv ℝ 2 E.norm (fun a => (Y a : ℝ)) ![Pi.single k 1, Pi.single k 1]
  calc |2 * (L : ℝ) ^ 2 * Real.log (K (Y + step k) / K Y) + (L : ℝ) ^ 2 * Hk|
      = |2 * (L : ℝ) ^ 2 * (Real.log (K (Y + step k) / K Y) + Hk * (1 / 2))| := by
        congr 1; ring
    _ = (2 * (L : ℝ) ^ 2) * |Real.log (K (Y + step k) / K Y) + Hk * (1 / 2)| := by
        rw [abs_mul, abs_of_nonneg hpos2L]
    _ ≤ (2 * (L : ℝ) ^ 2) * (5 * E.scale / (supNorm Y : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left htr hpos2L
    _ = 10 * (L : ℝ) ^ 2 * E.scale / (supNorm Y : ℝ) ^ 2 := by ring

/-- A common first-order approximation to the logarithms bounds the difference of two ratios. -/
private lemma abs_sub_le_of_log_approx {A B c e1 e2 : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h1 : |Real.log A + c| ≤ e1) (h2 : |Real.log B + c| ≤ e2)
    (hc : |c| ≤ 1 / 2) (he1 : e1 ≤ 1 / 2) (he2 : e2 ≤ 1 / 2) :
    |A - B| ≤ 4 * (e1 + e2) := by
  have hlogA : Real.log A ≤ 1 := by linarith only [(abs_le.1 h1).2, (abs_le.1 hc).1, he1]
  have hlogB : Real.log B ≤ 1 := by linarith only [(abs_le.1 h2).2, (abs_le.1 hc).1, he2]
  have hdiff : |Real.log A - Real.log B| ≤ e1 + e2 := by
    rw [show Real.log A - Real.log B = (Real.log A + c) - (Real.log B + c) by ring]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have haux : ∀ x y : ℝ, 0 < x → 0 < y → Real.log x ≤ 1 →
      |Real.log x - Real.log y| ≤ e1 + e2 → x - y ≤ 4 * (e1 + e2) := by
    intro x y hx hy hlog hxy
    have hx4 : x ≤ 4 := by
      rw [← Real.exp_log hx]
      exact (Real.exp_le_exp.2 hlog).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
    calc x - y ≤ x * (Real.log x - Real.log y) := by linarith only [h]
      _ ≤ x * (e1 + e2) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hxy) hx.le
      _ ≤ 4 * (e1 + e2) := mul_le_mul_of_nonneg_right hx4 ((abs_nonneg _).trans hxy)
  exact abs_sub_le_iff.2 ⟨haux A B hA hB hlogA hdiff,
    haux B A hB hA hlogB (by rwa [abs_sub_comm])⟩

/-- The leading Hessian contributions of the two box readings cancel, leaving a
squared residual negligible after multiplication by the cube of the distance. -/
theorem tendsto_extraSq_axial (E : KernelExpansion d K)
    {i j : Fin d} (hij : i ≠ j) (L : ℕ) :
    let B : Site d := L • step i + L • step j
    Tendsto (fun n : ℕ =>
      (K (n • step i - B) * K (n • step i + B) / K (n • step i) ^ 2 -
        (K (n • step j + step i) / K (n • step j)) ^ (2 * L ^ 2)) ^ 2 * (n : ℝ) ^ 3)
      atTop (𝓝 0) := by
  intro B
  let ei : Fin d → ℝ := Pi.single i 1
  let ej : Fin d → ℝ := Pi.single j 1
  set κ : ℝ := iteratedFDeriv ℝ 2 E.norm ei ![ej, ej]
  have hκ_eq : iteratedFDeriv ℝ 2 E.norm ej ![ei, ei] = κ :=
    E.norm_hessian_single_eq hij.symm hij
  have hsc_pos := E.scale_pos
  set C1 : ℝ := (d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3
  set C2 : ℝ := 10 * (L : ℝ) ^ 2 * E.scale
  set C : ℝ := C1 + C2
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hC_nn : 0 ≤ C := add_nonneg hC1_nn hC2_nn
  have hzero : Tendsto (fun n : ℕ => (4 * C) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (max (max (4 * E.scale) (8 * (L : ℝ) + 16)) (max (2 * |κ| * (L : ℝ) ^ 2 + 1) (2 * C + 1)))]
    with n hn
  have hn1 : max (4 * E.scale) (8 * (L : ℝ) + 16) ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 * |κ| * (L : ℝ) ^ 2 + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : 2 * C + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < n := by linarith only [hn3, hC_nn]
  have hsupB : supNorm B ≤ L := supNorm_le_iff.2 fun k => by
    by_cases hki : k = i
    · subst hki; simp [B, step_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [B, step_of_ne hij.symm]
      · simp [B, step_of_ne hki, step_of_ne hkj]
  have hsup_i : supNorm (n • step i) = n := by rw [supNorm_nsmul, supNorm_step, mul_one]
  have hsup_j : supNorm (n • step j) = n := by rw [supNorm_nsmul, supNorm_step, mul_one]
  have hsym := box_log_ratio_bound E (Y := n • step i) hsupB (by rwa [hsup_i])
  have hvec : siteVec B = (L : ℝ) • (ei + ej) := by
    rw [show B = L • step i + L • step j from rfl, siteVec_add, siteVec_nsmul_step,
      siteVec_nsmul_step, smul_add]
  rw [hsup_i, hvec, siteVec_nsmul_step, E.norm_hessian_smul hn_pos, smul_apply, smul_eq_mul,
    E.norm_hessian_smul_smul, E.norm_hessian_single_add,
    mul_comm (K (n • step i + B)) (K (n • step i - B))] at hsym
  have hmul : (n : ℝ)⁻¹ * ((L : ℝ) * L * κ) = (L : ℝ) ^ 2 * κ / n := by ring
  rw [hmul] at hsym
  have htr := transverse_pow_bound E L (Y := n • step j) (k := i) (by simp [step_of_ne hij])
    (by rw [hsup_j]; linarith [(le_max_left _ _).trans hn1])
  change |Real.log _ + (L : ℝ) ^ 2 * iteratedFDeriv ℝ 2 E.norm (siteVec (n • step j)) _| ≤ _ at htr
  rw [hsup_j, siteVec_nsmul_step, E.norm_hessian_smul hn_pos, smul_apply, smul_eq_mul, hκ_eq,
    show (L : ℝ) ^ 2 * ((n : ℝ)⁻¹ * κ) = (L : ℝ) ^ 2 * κ / n by ring] at htr
  have h16_n : (16 : ℝ) ≤ n := by
    linarith only [(le_max_right (4 * E.scale) (8 * (L : ℝ) + 16)).trans hn1,
      Nat.cast_nonneg (α := ℝ) L]
  set A_val : ℝ := K (n • step i - B) * K (n • step i + B) / K (n • step i) ^ 2
  set B_val : ℝ := (K (n • step j + step i) / K (n • step j)) ^ (2 * L ^ 2)
  have hlogB : |Real.log B_val + (L : ℝ) ^ 2 * κ / n| ≤ C2 / (n : ℝ) ^ 2 := htr
  have hc_half : |(L : ℝ) ^ 2 * κ / n| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    linarith only [hn2, mul_comm |κ| ((L : ℝ) ^ 2)]
  have hC_half : C / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]; nlinarith only [hn3, hC_nn, h16_n]
  have hAB : |A_val - B_val| ≤ 4 * C / (n : ℝ) ^ 2 :=
    (abs_sub_le_of_log_approx
      (div_pos (mul_pos (E.pos _) (E.pos _)) (sq_pos_of_pos (E.pos _)))
      (pow_pos (div_pos (E.pos _) (E.pos _)) _)
      hsym hlogB hc_half
      ((div_le_div_of_nonneg_right (by linarith only [hC2_nn] : C1 ≤ C) (sq_nonneg _)).trans
        hC_half)
      ((div_le_div_of_nonneg_right (by linarith only [hC1_nn] : C2 ≤ C) (sq_nonneg _)).trans
        hC_half)).trans_eq (by dsimp only [C]; ring)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq : (A_val - B_val) ^ 2 ≤ (4 * C / (n : ℝ) ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAB 2
  exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq (by field_simp [hn_pos.ne'])

end Percolation.Lattice.Packed
