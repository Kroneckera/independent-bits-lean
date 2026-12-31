/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.AxialMixed

/-!
# Quantitative alignment of a deficient frame

The two squared box tests bound the radial Hessians. Transverse curvature turns these
bounds into a rate of convergence to the coordinate axes.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Bilinear expansion of `D^2 ξ(v)[B, B]` when `B = L(e_0 + e_1)` and
`v 0 = 0 ∨ v 1 = 0`. -/
private lemma hessian_box_eq_sum (hd : 2 ≤ d) (E : KernelExpansion d K) (L : ℕ)
    {v : Fin d → ℝ} (hv : v ≠ 0) (hzero : v (axis₁ hd) = 0 ∨ v (axis₀ hd) = 0) :
    let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
    let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
    let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
    iteratedFDeriv ℝ 2 E.norm v ![fun a => (B a : ℝ), fun a => (B a : ℝ)] =
      (L : ℝ) ^ 2 * (iteratedFDeriv ℝ 2 E.norm v ![e0, e0] +
        iteratedFDeriv ℝ 2 E.norm v ![e1, e1]) := by
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
  have h01 := axis₀_ne_axis₁ hd
  have hB_vec : (fun a => (B a : ℝ)) = (L : ℝ) • e0 + (L : ℝ) • e1 := by
    change siteVec B = _
    rw [show B = L • step (axis₀ hd) + L • step (axis₁ hd) from rfl, siteVec_add,
      siteVec_nsmul_step, siteVec_nsmul_step]
  set H := iteratedFDeriv ℝ 2 E.norm v
  have h01_z : H ![e0, e1] = 0 := by
    rcases hzero with hz1 | hz0
    · rw [E.norm_hessian_symm hv e0 e1]
      exact E.norm_hessian_single_eq_zero h01.symm hz1
    · exact E.norm_hessian_single_eq_zero h01 hz0
  have h10_z : H ![e1, e0] = 0 := (E.norm_hessian_symm hv e1 e0).trans h01_z
  have haddL : ∀ x y z : Fin d → ℝ, H ![x + y, z] = H ![x, z] + H ![y, z] := fun x y z => by
    have h1 := H.map_update_add ![x, z] 0 x y
    have ha : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by ext i k; fin_cases i <;> simp
    have hb : Function.update ![x, z] 0 x = ![x, z] := by ext i k; fin_cases i <;> simp
    have hc : Function.update ![x, z] 0 y = ![y, z] := by ext i k; fin_cases i <;> simp
    rw [ha, hb, hc] at h1; exact h1
  have haddR : ∀ x y z : Fin d → ℝ, H ![x, y + z] = H ![x, y] + H ![x, z] := fun x y z => by
    rw [E.norm_hessian_symm hv x (y + z), haddL, E.norm_hessian_symm hv y x,
      E.norm_hessian_symm hv z x]
  have hsmulL : ∀ (c : ℝ) (x z : Fin d → ℝ), H ![c • x, z] = c * H ![x, z] := fun c x z => by
    have h1 := H.map_update_smul ![x, z] 0 c x
    have ha : Function.update ![x, z] 0 (c • x) = ![c • x, z] := by ext i k; fin_cases i <;> simp
    have hb : Function.update ![x, z] 0 x = ![x, z] := by ext i k; fin_cases i <;> simp
    rw [ha, hb, smul_eq_mul] at h1; exact h1
  have hsmulR : ∀ (c : ℝ) (x z : Fin d → ℝ), H ![x, c • z] = c * H ![x, z] := fun c x z => by
    rw [E.norm_hessian_symm hv x (c • z), hsmulL, E.norm_hessian_symm hv z x]
  dsimp only
  rw [hB_vec, haddL, haddR, haddR, hsmulL, hsmulR, hsmulL, hsmulR, hsmulL, hsmulR, hsmulL,
    hsmulR, h01_z, h10_z]
  ring

/-- Combine the `O(t ^ (-3 / 2))` residual and `O(t ^ (-2))` log expansions into
`|H1 - H2| ≤ C1 * t ^ (-3 / 2)`. -/
private lemma abs_hessian_diff_le (E : KernelExpansion d K) (L : ℕ) {c0 t A D H1 H2 : ℝ}
    {supA supD : ℕ} (hc0 : 0 < c0) (ht64 : 64 ≤ t) (hAp : 0 < A) (hDp : 0 < D)
    (hT_half : 16 * E.scale * (L : ℝ) ^ 2 +
      2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9) ≤ t)
    (hA34 : (3 / 4) * t ≤ supA) (hD34 : (3 / 4) * t ≤ supD)
    (hAD : |A - D| ≤ (2 * c0) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
    (h1 : |Real.log A + H1| ≤ (d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 / (supA : ℝ) ^ 2)
    (h2 : |Real.log D + H2| ≤ 10 * (L : ℝ) ^ 2 * E.scale / (supD : ℝ) ^ 2)
    (hH1 : |H1| ≤ 4 * E.scale * (L : ℝ) ^ 2 / t)
    (hH2 : |H2| ≤ 4 * E.scale * (L : ℝ) ^ 2 / t) :
    |H1 - H2| ≤ (4 * (2 * c0) ^ (3 / 2 : ℝ) +
      2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9)) *
      t ^ (-(3 / 2 : ℝ)) := by
  have hsc := E.scale_pos
  have htp : 0 < t := by linarith only [ht64]
  have ht1 : 1 ≤ t := by linarith only [ht64]
  have ht_sq : 4 * t ≤ t ^ 2 := by nlinarith only [ht64]
  set M1 : ℝ := (d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3
  set M2 : ℝ := 10 * (L : ℝ) ^ 2 * E.scale
  set B0 : ℝ := 4 * E.scale * (L : ℝ) ^ 2
  have hM1 : 0 ≤ M1 := by positivity
  have hM2 : 0 ≤ M2 := by positivity
  have hB0 : 0 ≤ B0 := by positivity
  have hT' : 4 * B0 + 2 * (M1 + M2) * (16 / 9) ≤ t := by
    have heq : 4 * B0 = 16 * E.scale * (L : ℝ) ^ 2 := by dsimp only [B0]; ring
    linarith only [hT_half, heq]
  have hrem_of : ∀ {M : ℝ} {supX : ℕ}, 0 ≤ M → (3 / 4) * t ≤ supX →
      M / (supX : ℝ) ^ 2 ≤ M * (16 / 9) / t ^ 2 := fun {M} {supX} hM h34 => by
    have hsq : (9 / 16 : ℝ) * t ^ 2 ≤ (supX : ℝ) ^ 2 := by
      calc (9 / 16 : ℝ) * t ^ 2 = ((3 / 4) * t) ^ 2 := by ring
        _ ≤ (supX : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h34 2
    calc M / (supX : ℝ) ^ 2 ≤ M / ((9 / 16) * t ^ 2) :=
          div_le_div_of_nonneg_left hM (by positivity) hsq
      _ = M * (16 / 9) / t ^ 2 := by ring
  have hrem1 : M1 / (supA : ℝ) ^ 2 ≤ M1 * (16 / 9) / t ^ 2 := hrem_of hM1 hA34
  have hrem2 : M2 / (supD : ℝ) ^ 2 ≤ M2 * (16 / 9) / t ^ 2 := hrem_of hM2 hD34
  have hhalf_of : ∀ {X H M : ℝ}, 0 < X → 0 ≤ M → M ≤ M1 + M2 →
      |Real.log X + H| ≤ M * (16 / 9) / t ^ 2 → |H| ≤ B0 / t → 1 / 2 ≤ X :=
    fun {X H M} hXp hM hMle hlogX hHX => by
      have hH_le : |H| ≤ 1 / 4 := by
        refine hHX.trans ?_; rw [div_le_iff₀ htp]
        linarith only [hT', hM1, hM2]
      have hr_le : M * (16 / 9) / t ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos htp)]
        linarith only [hT', hB0, hMle, ht_sq, htp]
      have hlog_ge : -(1 / 2 : ℝ) ≤ Real.log X :=
        by linarith only [(abs_le.1 hlogX).1, (abs_le.1 hH_le).2, hr_le]
      rw [← Real.exp_log hXp]
      have hexp := Real.add_one_le_exp (-(1 / 2 : ℝ))
      exact (by linarith only [hexp] : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ))).trans
        (Real.exp_le_exp.2 hlog_ge)
  have hA_half : 1 / 2 ≤ A := hhalf_of hAp hM1 (by linarith only [hM2]) (h1.trans hrem1) hH1
  have hD_half : 1 / 2 ≤ D := hhalf_of hDp hM2 (by linarith only [hM1]) (h2.trans hrem2) hH2
  have hlog_diff : |Real.log A - Real.log D| ≤ 2 * (2 * c0) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
    have hle : ∀ x y : ℝ, 0 < x → 1 / 2 ≤ y → Real.log x - Real.log y ≤ 2 * |x - y| := by
      intro x y hx hy
      have hyp : 0 < y := by linarith
      have h := Real.log_le_sub_one_of_pos (div_pos hx hyp)
      rw [Real.log_div hx.ne' hyp.ne', div_sub_one hyp.ne'] at h
      apply h.trans
      rw [div_le_iff₀ hyp]
      linarith only [le_abs_self (x - y), mul_le_mul_of_nonneg_left hy (abs_nonneg (x - y))]
    have hl := abs_sub_le_iff.2 ⟨hle A D hAp hD_half,
      (abs_sub_comm A D ▸ hle D A hDp hA_half : Real.log D - Real.log A ≤ 2 * |A - D|)⟩
    linarith only [hl, hAD]
  have hsplit : H1 - H2 = (Real.log A + H1) - (Real.log D + H2) - (Real.log A - Real.log D) := by
    ring
  have htri : |H1 - H2| ≤ |Real.log A + H1| + |Real.log D + H2| + |Real.log A - Real.log D| := by
    rw [hsplit]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hinv_t2 : t⁻¹ ^ 2 ≤ t ^ (-(3 / 2 : ℝ)) := by
    have hpow : t⁻¹ ^ 2 = t ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg htp.le, inv_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hpow]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hdiv_le : (M1 + M2) * (16 / 9) / t ^ 2 ≤ (M1 + M2) * (16 / 9) * t ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hinv_t2 (by positivity)
  have hr12 : M1 * (16 / 9) / t ^ 2 + M2 * (16 / 9) / t ^ 2 = (M1 + M2) * (16 / 9) / t ^ 2 := by
    ring
  have hc0_nn : 0 ≤ (2 * c0) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by positivity
  have hC1_ge : 0 ≤ (M1 + M2) * (16 / 9) * t ^ (-(3 / 2 : ℝ)) := by positivity
  have hrhs_eq : (4 * (2 * c0) ^ (3 / 2 : ℝ) + 2 * (M1 + M2) * (16 / 9)) * t ^ (-(3 / 2 : ℝ)) =
      4 * ((2 * c0) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) +
      2 * ((M1 + M2) * (16 / 9) * t ^ (-(3 / 2 : ℝ))) := by ring
  linarith only [htri, h1, h2, hrem1, hrem2, hlog_diff, hr12, hdiv_le, hc0_nn, hC1_ge, hrhs_eq]

/-- Convert a small diagonal Hessian `D^2 ξ(Y)[e_i, e_i] = O(t ^ (-3 / 2))` into
`O(t ^ (-1 / 4))` axial alignment `‖(Y i)⁻¹ • Y - e_i‖ ≤ M * t ^ (-1 / 4)`. -/
private lemma alignment_of_radial_hessian (E : KernelExpansion d K) {Y : Site d} {i : Fin d}
    {t K0 : ℝ} (htp : 0 < t) (hK0 : 0 ≤ K0) (hYp : 0 < Y i) (hYs : Y i = (supNorm Y : ℤ))
    (hYhi : (Y i : ℝ) ≤ (5 / 4) * t)
    (hHle : iteratedFDeriv ℝ 2 E.norm (fun a => (Y a : ℝ)) ![Pi.single i 1, Pi.single i 1] ≤
      K0 * t ^ (-(3 / 2 : ℝ))) :
    ‖((Y i : ℝ))⁻¹ • (fun a => (Y a : ℝ)) - Pi.single i 1‖ ≤
      Real.sqrt (E.scale * (1 + d) * ((5 / 4) * K0)) * t ^ (-(1 / 4 : ℝ)) := by
  have hsc := E.scale_pos
  have hYpR : (0 : ℝ) < (Y i : ℝ) := by exact_mod_cast hYp
  let u : Fin d → ℝ := ((Y i : ℝ))⁻¹ • (fun a => (Y a : ℝ))
  have hui : u i = 1 := by simp [u, hYpR.ne']
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hYpR), norm_intCast,
      show (supNorm Y : ℝ) = (Y i : ℝ) by exact_mod_cast hYs.symm, inv_mul_cancel₀ hYpR.ne']
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hY_eq : (fun a => (Y a : ℝ)) = (Y i : ℝ) • u := by
    ext a; simp [u, mul_inv_cancel_left₀ hYpR.ne']
  have hH_nn :
      0 ≤ iteratedFDeriv ℝ 2 E.norm (fun a => (Y a : ℝ)) ![Pi.single i 1, Pi.single i 1] := by
    have hYne : (fun a => (Y a : ℝ)) ≠ 0 := by rw [hY_eq]; exact smul_ne_zero hYpR.ne' hu_ne
    exact E.norm_hessian_nonneg hYne _
  have hHu_le : iteratedFDeriv ℝ 2 E.norm u ![Pi.single i 1, Pi.single i 1] ≤
      ((5 / 4) * K0) * t ^ (-(1 / 2 : ℝ)) := by
    have hsm := congrArg (fun F => F ![Pi.single i 1, Pi.single i 1])
      (E.norm_hessian_smul hYpR u)
    rw [← hY_eq, smul_apply, smul_eq_mul] at hsm
    have h1 : iteratedFDeriv ℝ 2 E.norm u ![Pi.single i 1, Pi.single i 1] =
        (Y i : ℝ) * iteratedFDeriv ℝ 2 E.norm (fun a => (Y a : ℝ))
          ![Pi.single i 1, Pi.single i 1] := by rw [hsm, mul_inv_cancel_left₀ hYpR.ne']
    rw [h1]
    calc (Y i : ℝ) * iteratedFDeriv ℝ 2 E.norm (fun a => (Y a : ℝ))
            ![Pi.single i 1, Pi.single i 1]
        ≤ ((5 / 4) * t) * (K0 * t ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul hYhi hHle hH_nn (by positivity)
      _ = ((5 / 4) * K0) * (t * t ^ (-(3 / 2 : ℝ))) := by ring
      _ = ((5 / 4) * K0) * t ^ (-(1 / 2 : ℝ)) := by
          congr 1
          rw [← Real.rpow_one_add' htp.le (by norm_num : (1 : ℝ) + -(3 / 2) ≠ 0)]
          norm_num
  set S : ℝ := ∑ a ∈ Finset.univ.erase i, u a ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hsum_u : ∑ a : Fin d, u a ^ 2 = 1 + S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hui, one_pow]
  have hS_le_d : 1 + S ≤ 1 + d := by
    have h1 : S ≤ ∑ _a ∈ Finset.univ.erase i, (1 : ℝ) :=
      Finset.sum_le_sum fun a _ => by
        have ha : |u a| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u a).trans_eq hu_norm
        nlinarith [sq_abs (u a), abs_nonneg (u a)]
    have hcard : (Finset.univ.erase i).card ≤ d := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.erase_subset i Finset.univ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have : ((Finset.univ.erase i).card : ℝ) ≤ d := by exact_mod_cast hcard
    linarith
  have hgeo := E.norm_hessian_ge hu_ne (Pi.single i 1)
  have hsum_e : ∑ a : Fin d, (Pi.single i (1 : ℝ) : Fin d → ℝ) a ^ 2 = 1 := by
    simp [Pi.single_apply]
  have hsum_ue : ∑ a : Fin d, u a * (Pi.single i (1 : ℝ) : Fin d → ℝ) a = 1 := by
    simp [Pi.single_apply, hui]
  rw [hu_norm, mul_one, hsum_e, hsum_ue, one_pow, hsum_u] at hgeo
  have hS_ge : E.scale⁻¹ * (S / (1 + d)) ≤ iteratedFDeriv ℝ 2 E.norm u
      ![Pi.single i 1, Pi.single i 1] := by
    have h1 : 1 - 1 / (1 + S) = S / (1 + S) := by
      have hne : (1 : ℝ) + S ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [h1] at hgeo
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hS_nn (by linarith) hS_le_d)
      (inv_nonneg.2 hsc.le)).trans hgeo
  have hnorm_sq : ‖u - Pi.single i 1‖ ^ 2 ≤ S := by
    have hbd : ‖u - Pi.single i 1‖ ≤ Real.sqrt S := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2 fun a => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hai : a = i
      · subst hai; simp [hui, Real.sqrt_nonneg]
      · rw [Pi.single_eq_of_ne hai, sub_zero, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg (u b))
          (Finset.mem_erase.2 ⟨hai, Finset.mem_univ a⟩))
    calc ‖u - Pi.single i 1‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      _ = S := Real.sq_sqrt hS_nn
  have hS_ub : S ≤ E.scale * (1 + d) * ((5 / 4) * K0) * t ^ (-(1 / 2 : ℝ)) := by
    have h1 : S / (1 + d) ≤ E.scale * (((5 / 4) * K0) * t ^ (-(1 / 2 : ℝ))) := by
      have := mul_le_mul_of_nonneg_left (hS_ge.trans hHu_le) hsc.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsc.ne', one_mul] at this
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + d)).1 h1
    linarith
  have hsq_ub : ‖u - Pi.single i 1‖ ^ 2 ≤
      (Real.sqrt (E.scale * (1 + d) * ((5 / 4) * K0)) * t ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (t ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul htp.le]
    norm_num
    exact hnorm_sq.trans hS_ub
  have hsqrt := Real.sqrt_le_sqrt hsq_ub
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg htp.le _))] at hsqrt

/-- Operator-norm upper bound on `D^2 ξ(v)[B, B]` when `‖B‖ ≤ L` and `‖v‖ ≥ (3 / 4) t`. -/
private lemma norm_hess_vec_le (E : KernelExpansion d K) {v w : Fin d → ℝ} {L t : ℝ}
    (htp : 0 < t) (hw : ‖w‖ ≤ L) (hv : (3 / 4) * t ≤ ‖v‖) :
    |iteratedFDeriv ℝ 2 E.norm v ![w, w]| ≤ 4 * E.scale * L ^ 2 / t := by
  have hsc := E.scale_pos
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; linarith
  have h1 := norm_iteratedFDeriv_two_apply_le (E.norm_hessian_le hv_ne) w w
  rw [Real.norm_eq_abs, mul_assoc, ← sq] at h1
  have h2 : E.scale / ‖v‖ ≤ 4 * E.scale / t := by
    calc E.scale / ‖v‖ ≤ E.scale / ((3 / 4) * t) :=
          div_le_div_of_nonneg_left hsc.le (by positivity) hv
      _ = (4 / 3) * E.scale / t := by ring
      _ ≤ 4 * E.scale / t := div_le_div_of_nonneg_right (by linarith) htp.le
  calc _ ≤ (E.scale / ‖v‖) * L ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
          (by positivity))
    _ ≤ (4 * E.scale / t) * L ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = 4 * E.scale * L ^ 2 / t := by ring

/-- Convert `|(A - D) ^ 2 / s ^ 3| < 1` with `|t * s - c0| < c0 / 2` into an `O(t ^ (-3 / 2))`
difference bound. -/
private lemma abs_sub_le_of_square_test {c0 t s A D : ℝ} (hc0 : 0 < c0) (htp : 0 < t)
    (hsn : |t * s - c0| < c0 / 2) (hlt : |(A - D) ^ 2 / s ^ 3| < 1) :
    |A - D| ≤ (2 * c0) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
  have hsn_pos : 0 < s := by
    have h1 : c0 / 2 < t * s := by linarith only [(abs_lt.1 hsn).1]
    exact pos_of_mul_pos_right (by linarith only [h1, hc0]) htp.le
  have hsn_hi : s ≤ 2 * c0 / t := by
    have h1 : t * s ≤ 2 * c0 := by linarith only [(abs_lt.1 hsn).2, hc0]
    exact (le_div_iff₀ htp).2 (by linarith only [h1])
  rw [abs_div, abs_of_pos (pow_pos hsn_pos 3), abs_of_nonneg (sq_nonneg _),
    div_lt_one (pow_pos hsn_pos 3)] at hlt
  have hsq : |A - D| ^ 2 ≤ (s ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [sq_abs, ← Real.rpow_natCast (s ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hsn_pos.le]
    norm_num; exact hlt.le
  have hab : |A - D| ≤ s ^ (3 / 2 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hsn_pos.le _)] at h1
  refine hab.trans ?_
  calc s ^ (3 / 2 : ℝ) ≤ (2 * c0 / t) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow hsn_pos.le hsn_hi (by norm_num)
    _ = (2 * c0) ^ (3 / 2 : ℝ) / t ^ (3 / 2 : ℝ) := Real.div_rpow (by positivity) htp.le _
    _ = (2 * c0) ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg htp.le, div_eq_mul_inv]

/-- Single-step axial alignment from the `r = 2 < d` extra squared tests. -/
private lemma alignment_of_box_residuals (hd : 2 ≤ d) (E : KernelExpansion d K) {L : ℕ} (hL : 1 ≤ L)
    {Y0 Y1 : Site d} {c0 t s : ℝ} (hc0_pos : 0 < c0)
    (hY0p : 0 < Y0 (axis₀ hd)) (hY0s : Y0 (axis₀ hd) = (supNorm Y0 : ℤ))
    (hY0lo : (3 / 4) * t ≤ (Y0 (axis₀ hd) : ℝ))
    (hY0hi : (Y0 (axis₀ hd) : ℝ) ≤ (5 / 4) * t)
    (hY1p : 0 < Y1 (axis₁ hd)) (hY1s : Y1 (axis₁ hd) = (supNorm Y1 : ℤ))
    (hY1lo : (3 / 4) * t ≤ (Y1 (axis₁ hd) : ℝ))
    (hY1hi : (Y1 (axis₁ hd) : ℝ) ≤ (5 / 4) * t)
    (hy01 : Y0 (axis₁ hd) = 0) (hy10 : Y1 (axis₀ hd) = 0)
    (hsq0n :
      let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
      |(K (Y0 + B) * K (Y0 - B) / K Y0 ^ 2 -
        (K (Y1 + step (axis₀ hd)) / K Y1) ^ (2 * L ^ 2)) ^ 2 / s ^ 3| < 1)
    (hsq1n :
      let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
      |(K (Y1 + B) * K (Y1 - B) / K Y1 ^ 2 -
        (K (Y0 + step (axis₁ hd)) / K Y0) ^ (2 * L ^ 2)) ^ 2 / s ^ 3| < 1)
    (ht64 : 64 ≤ t) (ht1 : 16 * E.scale + 16 * (L : ℝ) + 64 ≤ t)
    (hT_half : 16 * E.scale * (L : ℝ) ^ 2 +
      2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9) ≤ t)
    (hsn : |t * s - c0| < c0 / 2) :
    let C1 : ℝ := 4 * (2 * c0) ^ (3 / 2 : ℝ) +
      2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9)
    let K0 : ℝ := 2 * C1 / (L : ℝ) ^ 2
    let M : ℝ := Real.sqrt (E.scale * (1 + d) * ((5 / 4) * K0))
    ‖((Y0 (axis₀ hd) : ℝ))⁻¹ • (fun a => (Y0 a : ℝ)) - Pi.single (axis₀ hd) 1‖ ≤
      M * t ^ (-(1 / 4 : ℝ)) ∧
    ‖((Y1 (axis₁ hd) : ℝ))⁻¹ • (fun a => (Y1 a : ℝ)) - Pi.single (axis₁ hd) 1‖ ≤
      M * t ^ (-(1 / 4 : ℝ)) := by
  dsimp only
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
  have hsc : 0 < E.scale := E.scale_pos
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have h01 := axis₀_ne_axis₁ hd
  have htp : 0 < t := by linarith only [ht64]
  have hsupB : supNorm B ≤ L := supNorm_le_iff.2 fun a => by
    by_cases h0 : a = (axis₀ hd)
    · subst h0; simp [B, step_of_ne h01]
    · by_cases h1 : a = (axis₁ hd)
      · subst h1; simp [B, step_of_ne h01.symm]
      · simp [B, step_of_ne h0, step_of_ne h1]
  have hsup0_eq : (supNorm Y0 : ℝ) = (Y0 (axis₀ hd) : ℝ) := by exact_mod_cast hY0s.symm
  have hsup1_eq : (supNorm Y1 : ℝ) = (Y1 (axis₁ hd) : ℝ) := by exact_mod_cast hY1s.symm
  have hsup0_ge : max (4 * E.scale) (8 * (L : ℝ) + 16) ≤ (supNorm Y0 : ℝ) := by
    rw [hsup0_eq]
    exact max_le (by linarith only [hY0lo, ht1, hL_pos, hsc])
      (by linarith only [hY0lo, ht1, hL_pos, hsc])
  have hsup1_ge : max (4 * E.scale) (8 * (L : ℝ) + 16) ≤ (supNorm Y1 : ℝ) := by
    rw [hsup1_eq]
    exact max_le (by linarith only [hY1lo, ht1, hL_pos, hsc])
      (by linarith only [hY1lo, ht1, hL_pos, hsc])
  have hsym0 := box_log_ratio_bound E hsupB hsup0_ge
  have hsym1 := box_log_ratio_bound E hsupB hsup1_ge
  unfold siteVec at hsym0 hsym1
  have htr0 := transverse_pow_bound E L hy10
    (by linarith only [(le_max_left _ _).trans hsup1_ge, hsc])
  have htr1 := transverse_pow_bound E L hy01
    (by linarith only [(le_max_left _ _).trans hsup0_ge, hsc])
  have hY0_ne : (fun a => (Y0 a : ℝ)) ≠ 0 := fun h0 => by
    have h0' := congrFun h0 (axis₀ hd); simp only [Pi.zero_apply] at h0'
    linarith only [h0', hY0lo, htp]
  have hY1_ne : (fun a => (Y1 a : ℝ)) ≠ 0 := fun h0 => by
    have h1' := congrFun h0 (axis₁ hd); simp only [Pi.zero_apply] at h1'
    linarith only [h1', hY1lo, htp]
  have hBn : ‖fun a => (B a : ℝ)‖ ≤ L := by rw [norm_intCast]; exact_mod_cast hsupB
  have hHe_bd : ∀ {v : Fin d → ℝ} {k : Fin d}, (3 / 4) * t ≤ ‖v‖ →
      |(L : ℝ) ^ 2 * iteratedFDeriv ℝ 2 E.norm v ![Pi.single k 1, Pi.single k 1]| ≤
        4 * E.scale * (L : ℝ) ^ 2 / t := fun {v} {k} hv => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 := norm_hess_vec_le E (L := 1) (w := Pi.single k 1) htp
      (by simp [Pi.norm_single]) hv
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg (L : ℝ))).trans_eq (by ring)
  have hdiff0 := abs_hessian_diff_le E L hc0_pos ht64
    (div_pos (mul_pos (E.pos _) (E.pos _)) (sq_pos_of_pos (E.pos _)))
    (pow_pos (div_pos (E.pos _) (E.pos _)) _) hT_half
    (by rw [hsup0_eq]; exact hY0lo) (by rw [hsup1_eq]; exact hY1lo)
    (abs_sub_le_of_square_test hc0_pos htp hsn hsq0n) hsym0 htr0
    (norm_hess_vec_le E htp hBn (by rw [norm_intCast, hsup0_eq]; exact hY0lo))
    (hHe_bd (by rw [norm_intCast, hsup1_eq]; exact hY1lo))
  have hdiff1 := abs_hessian_diff_le E L hc0_pos ht64
    (div_pos (mul_pos (E.pos _) (E.pos _)) (sq_pos_of_pos (E.pos _)))
    (pow_pos (div_pos (E.pos _) (E.pos _)) _) hT_half
    (by rw [hsup1_eq]; exact hY1lo) (by rw [hsup0_eq]; exact hY0lo)
    (abs_sub_le_of_square_test hc0_pos htp hsn hsq1n) hsym1 htr1
    (norm_hess_vec_le E htp hBn (by rw [norm_intCast, hsup1_eq]; exact hY1lo))
    (hHe_bd (by rw [norm_intCast, hsup0_eq]; exact hY0lo))
  rw [hessian_box_eq_sum hd E L hY0_ne (Or.inl (by simp [hy01]))] at hdiff0
  rw [hessian_box_eq_sum hd E L hY1_ne (Or.inr (by simp [hy10]))] at hdiff1
  set C1 : ℝ := 4 * (2 * c0) ^ (3 / 2 : ℝ) +
    2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9)
  set K0 : ℝ := 2 * C1 / (L : ℝ) ^ 2
  have hK0_nn : 0 ≤ K0 := by dsimp only [K0, C1]; positivity
  set H00 : ℝ := iteratedFDeriv ℝ 2 E.norm (fun a => (Y0 a : ℝ)) ![e0, e0]
  set H01 : ℝ := iteratedFDeriv ℝ 2 E.norm (fun a => (Y0 a : ℝ)) ![e1, e1]
  set H10 : ℝ := iteratedFDeriv ℝ 2 E.norm (fun a => (Y1 a : ℝ)) ![e0, e0]
  set H11 : ℝ := iteratedFDeriv ℝ 2 E.norm (fun a => (Y1 a : ℝ)) ![e1, e1]
  change |(L : ℝ) ^ 2 * (H00 + H01) - (L : ℝ) ^ 2 * H10| ≤ C1 * t ^ (-(3 / 2 : ℝ)) at hdiff0
  change |(L : ℝ) ^ 2 * (H10 + H11) - (L : ℝ) ^ 2 * H01| ≤ C1 * t ^ (-(3 / 2 : ℝ)) at hdiff1
  have hsum_le : (L : ℝ) ^ 2 * (H00 + H11) ≤ 2 * C1 * t ^ (-(3 / 2 : ℝ)) := by
    linarith only [(abs_le.1 hdiff0).2, (abs_le.1 hdiff1).2]
  have hY0_H : H00 ≤ K0 * t ^ (-(3 / 2 : ℝ)) := by
    have hnn : 0 ≤ H11 := E.norm_hessian_nonneg hY1_ne _
    have h1 : (L : ℝ) ^ 2 * H00 ≤ (L : ℝ) ^ 2 * (H00 + H11) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnn]) (sq_nonneg _)
    dsimp only [K0]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hL_pos), mul_comm]
    exact h1.trans hsum_le
  have hY1_H : H11 ≤ K0 * t ^ (-(3 / 2 : ℝ)) := by
    have hnn : 0 ≤ H00 := E.norm_hessian_nonneg hY0_ne _
    have h1 : (L : ℝ) ^ 2 * H11 ≤ (L : ℝ) ^ 2 * (H00 + H11) :=
      mul_le_mul_of_nonneg_left (by linarith only [hnn]) (sq_nonneg _)
    dsimp only [K0]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hL_pos), mul_comm]
    exact h1.trans hsum_le
  exact ⟨alignment_of_radial_hessian E htp hK0_nn hY0p hY0s hY0hi hY0_H,
    alignment_of_radial_hessian E htp hK0_nn hY1p hY1s hY1hi hY1_H⟩

/-- `r = 2 < d` extra squared test forces `O(t ^ (-1 / 4))` axial alignment
of `Y_0` and `Y_1`. -/
theorem eventually_rank_two_alignment (hd : 2 ≤ d) (E : KernelExpansion d K) {L : ℕ} (hL : 1 ≤ L)
    {Y0 Y1 : ℕ → Site d} {t s : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hY0 : Tendsto (fun n => (t n)⁻¹ • (fun a => (Y0 n a : ℝ))) atTop
      (𝓝 (Pi.single (axis₀ hd) 1)))
    (hY1 : Tendsto (fun n => (t n)⁻¹ • (fun a => (Y1 n a : ℝ))) atTop
      (𝓝 (Pi.single (axis₁ hd) 1)))
    (hs : Tendsto (fun n => t n * s n) atTop
      (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])))
    (hY0_1 : ∀ᶠ n in atTop, Y0 n (axis₁ hd) = 0)
    (hY1_0 : ∀ᶠ n in atTop, Y1 n (axis₀ hd) = 0)
    (hsq0 : ∀ᶠ n in atTop,
      let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
      |(K (Y0 n + B) * K (Y0 n - B) / K (Y0 n) ^ 2 -
        (K (Y1 n + step (axis₀ hd)) / K (Y1 n)) ^ (2 * L ^ 2)) ^ 2 / s n ^ 3| < 1)
    (hsq1 : ∀ᶠ n in atTop,
      let B : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
      |(K (Y1 n + B) * K (Y1 n - B) / K (Y1 n) ^ 2 -
        (K (Y0 n + step (axis₁ hd)) / K (Y0 n)) ^ (2 * L ^ 2)) ^ 2 / s n ^ 3| < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      0 < Y0 n (axis₀ hd) ∧ 0 < Y1 n (axis₁ hd) ∧
      ‖((Y0 n (axis₀ hd) : ℝ))⁻¹ • (fun a => (Y0 n a : ℝ)) - Pi.single (axis₀ hd) 1‖ ≤
        M * (t n) ^ (-(1 / 4 : ℝ)) ∧
      ‖((Y1 n (axis₁ hd) : ℝ))⁻¹ • (fun a => (Y1 n a : ℝ)) - Pi.single (axis₁ hd) 1‖ ≤
        M * (t n) ^ (-(1 / 4 : ℝ)) := by
  let e0 : Fin d → ℝ := Pi.single (axis₀ hd) 1
  let e1 : Fin d → ℝ := Pi.single (axis₁ hd) 1
  set c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (e0 - e1) ![e0, e1]
  have ⟨_, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  have hdom : ∀ {Y : ℕ → Site d} {i : Fin d},
      Tendsto (fun n => (t n)⁻¹ • (fun a => (Y n a : ℝ))) atTop (𝓝 (Pi.single i 1)) →
      ∀ᶠ n in atTop, 0 < Y n i ∧ Y n i = (supNorm (Y n) : ℤ) ∧
        (3 / 4) * t n ≤ (Y n i : ℝ) ∧ (Y n i : ℝ) ≤ (5 / 4) * t n := by
    intro Y i hY
    filter_upwards [ht.eventually_gt_atTop 0,
      hY.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))] with n htp hb
    rw [dist_eq_norm] at hb
    have hcoord : ∀ a : Fin d, |(t n)⁻¹ * (Y n a : ℝ) - (Pi.single i (1 : ℝ) : Fin d → ℝ) a| <
        1 / 4 := fun a => by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using
        (norm_le_pi_norm _ a).trans_lt hb
    have hi_c := hcoord i; rw [Pi.single_eq_same] at hi_c
    have hlo : (3 / 4) * t n < (Y n i : ℝ) := by
      have := mul_lt_mul_of_pos_left (abs_lt.1 hi_c).1 htp
      rw [mul_sub, mul_inv_cancel_left₀ htp.ne'] at this; linarith
    have hhi : (Y n i : ℝ) < (5 / 4) * t n := by
      have := mul_lt_mul_of_pos_left (abs_lt.1 hi_c).2 htp
      rw [mul_sub, mul_inv_cancel_left₀ htp.ne'] at this; linarith
    have hpos : 0 < Y n i := by exact_mod_cast (by linarith : (0 : ℝ) < (Y n i : ℝ))
    have hsup : supNorm (Y n) = (Y n i).natAbs := by
      refine le_antisymm (supNorm_le_iff.2 fun a => ?_) (natAbs_le_supNorm (Y n) i)
      by_cases hai : a = i
      · subst hai; exact le_rfl
      · have ha := hcoord a; rw [Pi.single_eq_of_ne hai, sub_zero, abs_mul,
          abs_of_pos (inv_pos.2 htp)] at ha
        have h1 : |(Y n a : ℝ)| < (1 / 4) * t n := by
          have := mul_lt_mul_of_pos_left ha htp
          rw [← mul_assoc, mul_inv_cancel₀ htp.ne', one_mul] at this; linarith
        have h3 : ((Y n a).natAbs : ℝ) ≤ ((Y n i).natAbs : ℝ) := by
          rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
            abs_of_pos (by linarith : (0 : ℝ) < Y n i)]; linarith
        exact_mod_cast h3
    refine ⟨hpos, ?_, hlo.le, hhi.le⟩
    rw [hsup, Int.natAbs_of_nonneg hpos.le]
  set C1 : ℝ := 4 * (2 * c0) ^ (3 / 2 : ℝ) +
    2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9)
  set K0 : ℝ := 2 * C1 / (L : ℝ) ^ 2
  set M : ℝ := Real.sqrt (E.scale * (1 + d) * ((5 / 4) * K0))
  refine ⟨M, Real.sqrt_nonneg _, ?_⟩
  set T0 : ℝ := max (max (16 * E.scale + 16 * (L : ℝ) + 64) 64)
    (16 * E.scale * (L : ℝ) ^ 2 +
      2 * ((d + 40 * E.scale) * (1 + (L : ℝ)) ^ 3 + 10 * (L : ℝ) ^ 2 * E.scale) * (16 / 9))
  filter_upwards [hdom hY0, hdom hY1, hY0_1, hY1_0, hsq0, hsq1,
    ht.eventually_ge_atTop (max T0 64),
    hs.eventually (Metric.ball_mem_nhds c0 (by linarith : 0 < c0 / 2))]
    with n ⟨hY0p, hY0s, hY0lo, hY0hi⟩ ⟨hY1p, hY1s, hY1lo, hY1hi⟩ hy01 hy10 hsq0n hsq1n htn hsn
  rw [Real.dist_eq] at hsn
  have hT0 : T0 ≤ t n := (le_max_left _ _).trans htn
  have hstep := alignment_of_box_residuals hd E hL hc0_pos hY0p hY0s hY0lo hY0hi
    hY1p hY1s hY1lo hY1hi
    hy01 hy10 hsq0n hsq1n ((le_max_right _ _).trans htn)
    (((le_max_left _ _).trans (le_max_left _ _)).trans hT0) ((le_max_right _ _).trans hT0) hsn
  exact ⟨hY0p, hY1p, hstep.1, hstep.2⟩

end Percolation.Lattice.Packed
