/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Percolation.Lattice.Subcritical.Expansion.Patch.Amplitudes
public import Percolation.Lattice.Subcritical.Expansion.Patch.ContourShift
public import Percolation.Tools.Analysis.Gaussian.Expansion

/-!
# The logarithmic expansion on a local patch

Outline: `GUIDE.md` §12.14a. The relative error in the Gaussian expansion stays small beyond
the patch scale. Taking the logarithm gives a uniform second-order remainder.
-/

@[expose] public section

open Finset MeasureTheory Metric Set

namespace Percolation.Expansion

open Percolation.Lattice

variable {m : ℕ} {p : unitInterval} {s₀ : Fin m → ℝ}

private lemma abs_log_one_add_sub_self_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := (u : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hpos : 0 < 1 + u := by linarith [neg_abs_le u]
  have e : Complex.log (1 + u) - u = ((Real.log (1 + u) - u : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_log hpos.le]; rfl
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have hi : (1 - |u|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  exact h.trans (by nlinarith [sq_nonneg u])

private lemma exp_tail_le_inv_sq (hm : 1 ≤ m) (hl : 0 < invCorrLength (m + 1) p) {n : ℕ}
    (hn : 1 ≤ n) :
    let E₀ := cutLength (m + 1) p
    (n : ℝ) ^ ((m : ℝ) / 2) * E₀ ^ 115 * Real.exp (-((n : ℝ) / E₀ ^ 115)) ≤
      E₀ ^ (116 * m + 347) / (n : ℝ) ^ 2 := by
  intro E₀
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_le : (n : ℝ) ^ ((m : ℝ) / 2) ≤ (n : ℝ) ^ m := by
    rw [← Real.rpow_natCast (n : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [show (0 : ℝ) ≤ m by positivity])
  have hfac_exp := Real.pow_div_factorial_le_exp (x := (n : ℝ) / E₀ ^ 115) (by positivity) (m + 2)
  have hfac_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos (m + 2))
  have hpow_exp : (n : ℝ) ^ (m + 2) * Real.exp (-((n : ℝ) / E₀ ^ 115)) ≤
      ((m + 2).factorial : ℝ) * (E₀ ^ 115) ^ (m + 2) := by
    rw [div_pow, div_le_iff₀ hfac_pos, div_le_iff₀ (pow_pos (pow_pos hE0 115) (m + 2))] at hfac_exp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ E₀ := by
    have h1 : (m + 2 : ℕ) ≤ (m + 1) ^ 6 := by
      have h2 : 2 ≤ m + 1 := by omega
      have h3 : (m + 1) * 2 ≤ (m + 1) ^ 2 := by
        calc (m + 1) * 2 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ h2
          _ = (m + 1) ^ 2 := (sq _).symm
      have h4 : (m + 1) ^ 2 ≤ (m + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact (Nat.cast_le.2 h1).trans (by simpa using dim_pow_six_le_cutLength (m := m) hl)
  have hfac_le : ((m + 2).factorial : ℝ) ≤ E₀ ^ (m + 2) := by
    have hnat : (m + 2).factorial ≤ (m + 2) ^ (m + 2) := Nat.factorial_le_pow (m + 2)
    calc ((m + 2).factorial : ℝ) ≤ (((m + 2) ^ (m + 2) : ℕ) : ℝ) := Nat.cast_le.2 hnat
      _ = ((m + 2 : ℕ) : ℝ) ^ (m + 2) := by push_cast; rfl
      _ ≤ E₀ ^ (m + 2) := pow_le_pow_left₀ (by positivity) hm2_le _
  rw [le_div_iff₀ (pow_pos hn_pos 2)]
  calc (n : ℝ) ^ ((m : ℝ) / 2) * E₀ ^ 115 * Real.exp (-((n : ℝ) / E₀ ^ 115)) * (n : ℝ) ^ 2
      = E₀ ^ 115 * ((n : ℝ) ^ ((m : ℝ) / 2) * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) / E₀ ^ 115))) := by
        ring
    _ ≤ E₀ ^ 115 * ((n : ℝ) ^ m * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) / E₀ ^ 115))) := by gcongr
    _ = E₀ ^ 115 * ((n : ℝ) ^ (m + 2) * Real.exp (-((n : ℝ) / E₀ ^ 115))) := by
        rw [← pow_add]
    _ ≤ E₀ ^ 115 * (((m + 2).factorial : ℝ) * (E₀ ^ 115) ^ (m + 2)) := by gcongr
    _ ≤ E₀ ^ 115 * (E₀ ^ (m + 2) * (E₀ ^ 115) ^ (m + 2)) := by gcongr
    _ = E₀ ^ (116 * m + 347) := by
        rw [← pow_mul, ← pow_add, ← pow_add,
          show 115 + (m + 2 + 115 * (m + 2)) = 116 * m + 347 by ring]

private lemma gaussian_expansion_scale_bound (T : TiltSurfaceData m p s₀) :
    let E₀ := cutLength (m + 1) p
    let D := T.toGaussianData
    ∀ sr : Fin m → ℝ, sr ∈ ball s₀ ((E₀ ^ 130)⁻¹) → ∀ n : ℕ, 1 ≤ n →
      ‖(((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
            ∫ θ in {θ : Fin m → ℝ | euclidSq θ ≤ ((E₀ ^ 52)⁻¹) ^ 2},
              T.A (ofRealVec sr, ofRealVec θ) *
                Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ)))) -
          (gaussianLead D.A D.Q (ofRealVec sr) +
            gaussianSublead D.A D.φ D.Q (ofRealVec sr) / (n : ℂ))‖ ≤
        E₀ ^ (104 * m + 1248) / (n : ℝ) ^ 2 := by
  have hl := T.rate_pos
  intro E₀ D sr hsr n hn
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith
  obtain ⟨C, _, hC_le, hgauss⟩ := D.gaussian_integral_expansion
  have hC_pow : C ≤ E₀ ^ (104 * m + 1248) := by
    have hdim1 : ((m : ℝ) + 1) ≤ E₀ := by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have h2 := (le_self_pow₀ h1 (by norm_num : 6 ≠ 0)).trans
        (dim_pow_six_le_cutLength (m := m) hl)
      simpa [Nat.cast_add, Nat.cast_one] using h2
    have hsum : 1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1 ≤ E₀ ^ 53 := by
      change 1 / (E₀ ^ 7)⁻¹ + 1 / (E₀ ^ 8)⁻¹ + 1 / (E₀ ^ 52)⁻¹ + 1 / (E₀ ^ 30)⁻¹ + 1 ≤ E₀ ^ 53
      simp only [div_inv_eq_mul, one_mul]
      have h7 : E₀ ^ 7 ≤ E₀ ^ 52 := pow_le_pow_right₀ hE1 (by omega)
      have h8 : E₀ ^ 8 ≤ E₀ ^ 52 := pow_le_pow_right₀ hE1 (by omega)
      have h30 : E₀ ^ 30 ≤ E₀ ^ 52 := pow_le_pow_right₀ hE1 (by omega)
      have h1 : (1 : ℝ) ≤ E₀ ^ 52 := one_le_pow₀ hE1
      calc E₀ ^ 7 + E₀ ^ 8 + E₀ ^ 52 + E₀ ^ 30 + 1 ≤ 5 * E₀ ^ 52 := by linarith
        _ ≤ E₀ * E₀ ^ 52 := by gcongr; linarith
        _ = E₀ ^ 53 := by ring
    have hsum_nn : 0 ≤ 1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1 := by
      have := D.hcQ; have := D.hcφ; have := D.hδ; positivity
    have hbase_nn : 0 ≤ 16 * ((m : ℝ) + 1) * D.mA * D.mφ *
        (1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1) := by
      have := D.hMA; have := D.hMφ; positivity
    have hbase : 16 * ((m : ℝ) + 1) * D.mA * D.mφ *
        (1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1) ≤ E₀ ^ 104 := by
      calc 16 * ((m : ℝ) + 1) * D.mA * D.mφ *
            (1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1)
          ≤ E₀ * E₀ * E₀ ^ 6 * E₀ ^ 43 * E₀ ^ 53 := by
            change 16 * ((m : ℝ) + 1) * E₀ ^ 6 * E₀ ^ 43 * _ ≤ _
            gcongr
            linarith
        _ = E₀ ^ 104 := by ring
    refine hC_le.trans ?_
    calc (16 * ((m : ℝ) + 1) * D.mA * D.mφ *
            (1 / D.cQ + 1 / D.cφ + 1 / D.δ + 1 / (E₀ ^ 30)⁻¹ + 1)) ^ (m + 12)
        ≤ (E₀ ^ 104) ^ (m + 12) := pow_le_pow_left₀ hbase_nn hbase _
      _ = E₀ ^ (104 * m + 1248) := by
          rw [← pow_mul, show 104 * (m + 12) = 104 * m + 1248 by ring]
  have hg := hgauss sr (ofRealVec_mem_ball_iff.mpr hsr) n hn
  refine hg.trans ?_
  gcongr

private lemma abs_rescaled_twoPoint_sub_lead_sublead_le (T : TiltSurfaceData m p s₀)
    {n : ℕ} (hn : 1 ≤ n) {k : Fin m → ℤ}
    (hsr : (fun j => (k j : ℝ) / n) ∈ ball s₀ ((cutLength (m + 1) p ^ 130)⁻¹)) :
    let E₀ := cutLength (m + 1) p
    let D := T.toGaussianData
    let sr : Fin m → ℝ := fun j => (k j : ℝ) / n
    let x : Site (m + 1) := Fin.cons (n : ℤ) k
    |(n : ℝ) ^ ((m : ℝ) / 2) * (Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x) -
      ((gaussianLead D.A D.Q (ofRealVec sr)).re +
        (gaussianSublead D.A D.φ D.Q (ofRealVec sr)).re / (n : ℝ))| ≤
      E₀ ^ (116 * m + 1249) / (n : ℝ) ^ 2 := by
  have hm := T.isSlopeTilt.one_le
  have hl := T.rate_pos
  intro E₀ D sr x
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith only [hE100]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨-, -, -, hreal⟩ := lead_sublead_scale_bounds T
  obtain ⟨hA₀_im, hA₁_im, -⟩ := hreal sr hsr
  set A₀r : ℝ := (gaussianLead D.A D.Q (ofRealVec sr)).re
  set A₁r : ℝ := (gaussianSublead D.A D.φ D.Q (ofRealVec sr)).re
  set Y : ℝ := (n : ℝ) ^ ((m : ℝ) / 2) *
    (Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x)
  let I_g : ℂ := ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
    ∫ θ' in {θ' : Fin m → ℝ | euclidSq θ' ≤ ((E₀ ^ 52)⁻¹) ^ 2},
      T.A (ofRealVec sr, ofRealVec θ') *
        Complex.exp (-((n : ℂ) * T.φ (ofRealVec sr, ofRealVec θ')))
  have hcs := contour_shift_to_gaussian T hsr hn (k := k) rfl
  have htail := exp_tail_le_inv_sq hm hl hn
  have hstep1 : ‖(Y : ℂ) - (((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * I_g‖ ≤
      E₀ ^ (116 * m + 347) / (n : ℝ) ^ 2 := by
    have heq : (Y : ℂ) - (((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * I_g =
        (((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
          (((Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x : ℝ) : ℂ) - I_g) := by
      simp only [Y, Complex.ofReal_mul]
      ring
    rw [heq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    calc (n : ℝ) ^ ((m : ℝ) / 2) *
          ‖((Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x : ℝ) : ℂ) - I_g‖
        ≤ (n : ℝ) ^ ((m : ℝ) / 2) * (E₀ ^ 115 * Real.exp (-((n : ℝ) / E₀ ^ 115))) := by gcongr
      _ = (n : ℝ) ^ ((m : ℝ) / 2) * E₀ ^ 115 * Real.exp (-((n : ℝ) / E₀ ^ 115)) := by ring
      _ ≤ E₀ ^ (116 * m + 347) / (n : ℝ) ^ 2 := htail
  have hstep2 := gaussian_expansion_scale_bound T sr hsr n hn
  have hA_eq : gaussianLead D.A D.Q (ofRealVec sr) +
      gaussianSublead D.A D.φ D.Q (ofRealVec sr) / (n : ℂ) =
      ((A₀r + A₁r / (n : ℝ) : ℝ) : ℂ) := by
    have h0 : gaussianLead D.A D.Q (ofRealVec sr) = (A₀r : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hA₀_im)
    have h1 : gaussianSublead D.A D.φ D.Q (ofRealVec sr) = (A₁r : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact hA₁_im)
    rw [h0, h1]
    push_cast
    rfl
  have hnorm_eq : |Y - (A₀r + A₁r / (n : ℝ))| =
      ‖(Y : ℂ) - (gaussianLead D.A D.Q (ofRealVec sr) +
        gaussianSublead D.A D.φ D.Q (ofRealVec sr) / (n : ℂ))‖ := by
    rw [hA_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have htri := norm_sub_le_norm_sub_add_norm_sub (Y : ℂ)
    ((((n : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * I_g)
    (gaussianLead D.A D.Q (ofRealVec sr) +
      gaussianSublead D.A D.φ D.Q (ofRealVec sr) / (n : ℂ))
  have hcomb : E₀ ^ (116 * m + 347) + E₀ ^ (104 * m + 1248) ≤ E₀ ^ (116 * m + 1249) := by
    have h1 : E₀ ^ (116 * m + 347) ≤ E₀ ^ (116 * m + 1248) := pow_le_pow_right₀ hE1 (by omega)
    have h2 : E₀ ^ (104 * m + 1248) ≤ E₀ ^ (116 * m + 1248) := pow_le_pow_right₀ hE1 (by omega)
    calc E₀ ^ (116 * m + 347) + E₀ ^ (104 * m + 1248)
        ≤ 2 * E₀ ^ (116 * m + 1248) := by linarith only [h1, h2]
      _ ≤ E₀ * E₀ ^ (116 * m + 1248) := by gcongr; linarith only [hE100]
      _ = E₀ ^ (116 * m + 1249) := by rw [← pow_succ']
  calc ‖(Y : ℂ) - (gaussianLead D.A D.Q (ofRealVec sr) +
          gaussianSublead D.A D.φ D.Q (ofRealVec sr) / (n : ℂ))‖
      ≤ E₀ ^ (116 * m + 347) / (n : ℝ) ^ 2 + E₀ ^ (104 * m + 1248) / (n : ℝ) ^ 2 := by
        linarith only [htri, hstep1, hstep2]
    _ = (E₀ ^ (116 * m + 347) + E₀ ^ (104 * m + 1248)) / (n : ℝ) ^ 2 := (add_div _ _ _).symm
    _ ≤ E₀ ^ (116 * m + 1249) / (n : ℝ) ^ 2 := by gcongr

/-- Taking the logarithm of the `O(n ^ (-2))` asymptotic expansion for `n ≥ patchScale m p`
and `k / n ∈ ball s₀ ((E₀ ^ 130)⁻¹ / 2)`. -/
private theorem log_expansion_of_asymptotic (T : TiltSurfaceData m p s₀) :
    let E₀ := cutLength (m + 1) p
    let D := T.toGaussianData
    let b₀Loc : (Fin m → ℝ) → ℝ := fun s' => Real.log (gaussianLead D.A D.Q (ofRealVec s')).re
    let b₁Loc : (Fin m → ℝ) → ℝ := fun s' =>
      (gaussianSublead D.A D.φ D.Q (ofRealVec s')).re /
        (gaussianLead D.A D.Q (ofRealVec s')).re
    ∀ (n : ℕ), patchScale m p ≤ (n : ℝ) →
      ∀ k : Fin m → ℤ, (fun j => (k j : ℝ) / n) ∈ ball s₀ ((E₀ ^ 130)⁻¹ / 2) →
        |Real.log (twoPoint p 0 (Fin.cons (n : ℤ) k)) +
          ∑ i : Fin (m + 1), T.tLoc (fun j => (k j : ℝ) / n) i *
            (((Fin.cons (n : ℤ) k : Site (m + 1)) i : ℤ) : ℝ) +
          ((m : ℝ) / 2) * Real.log n -
          b₀Loc (fun j => (k j : ℝ) / n) - b₁Loc (fun j => (k j : ℝ) / n) / n| ≤
          patchScale m p / (n : ℝ) ^ 2 := by
  have hl := T.rate_pos
  intro E₀ D b₀Loc b₁Loc n hn_ge k hsr_half
  have hE0 : 0 < E₀ := cutLength_pos (m + 1) p
  have hE100 : (100 : ℝ) ≤ E₀ := one_hundred_le_cutLength hl
  have hE1 : (1 : ℝ) ≤ E₀ := by linarith only [hE100]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (one_le_patchScale m p).trans hn_ge
  have hn : 1 ≤ n := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  set sr : Fin m → ℝ := fun j => (k j : ℝ) / n
  set x : Site (m + 1) := Fin.cons (n : ℤ) k
  have hsr : sr ∈ ball s₀ ((E₀ ^ 130)⁻¹) :=
    ball_subset_ball (half_le_self (by positivity)) hsr_half
  obtain ⟨-, -, hbd, hreal⟩ := lead_sublead_scale_bounds T
  have hA₀_ge := (hreal sr hsr).2.2
  set A₀r : ℝ := (gaussianLead D.A D.Q (ofRealVec sr)).re
  set A₁r : ℝ := (gaussianSublead D.A D.φ D.Q (ofRealVec sr)).re
  have hA₀_pos : 0 < A₀r := (inv_pos.2 (pow_pos hE0 _)).trans_le hA₀_ge
  have hA₀_inv : A₀r⁻¹ ≤ E₀ ^ (13 * m + 6) := by
    rw [← inv_inv (E₀ ^ (13 * m + 6))]
    exact inv_anti₀ (inv_pos.2 (pow_pos hE0 _)) hA₀_ge
  have hA₁_abs : |A₁r| ≤ E₀ ^ (102 * m + 816) :=
    (Complex.abs_re_le_norm _).trans (hbd _ (ofRealVec_mem_ball_iff.mpr hsr)).2
  set Y : ℝ := (n : ℝ) ^ ((m : ℝ) / 2) *
    (Real.exp (∑ i, T.tLoc sr i * (x i : ℝ)) * twoPoint p 0 x)
  have hY_pos : 0 < Y := mul_pos (Real.rpow_pos_of_pos hn_pos _)
    (mul_pos (Real.exp_pos _) (twoPoint_pos (pos_of_invCorrLength_pos hl) 0 x))
  have hY_approx : |Y - (A₀r + A₁r / (n : ℝ))| ≤ E₀ ^ (116 * m + 1249) / (n : ℝ) ^ 2 :=
    abs_rescaled_twoPoint_sub_lead_sublead_le T hn hsr
  set u : ℝ := Y / A₀r - 1
  set v : ℝ := A₁r / A₀r / (n : ℝ)
  have huv : |u - v| ≤ E₀ ^ (129 * m + 1255) / (n : ℝ) ^ 2 := by
    have hdiff : u - v = (Y - (A₀r + A₁r / (n : ℝ))) / A₀r := by
      simp only [u, v]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hA₀_pos, div_eq_mul_inv]
    calc |Y - (A₀r + A₁r / (n : ℝ))| * A₀r⁻¹
        ≤ (E₀ ^ (116 * m + 1249) / (n : ℝ) ^ 2) * E₀ ^ (13 * m + 6) := by gcongr
      _ = E₀ ^ (129 * m + 1255) / (n : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div, ← pow_add,
            show 116 * m + 1249 + (13 * m + 6) = 129 * m + 1255 by ring]
  have hv_le : |v| ≤ E₀ ^ (115 * m + 822) / (n : ℝ) := by
    simp only [v, abs_div, abs_of_pos hA₀_pos, abs_of_pos hn_pos]
    rw [div_eq_mul_inv (|A₁r|)]
    calc |A₁r| * A₀r⁻¹ / (n : ℝ)
        ≤ (E₀ ^ (102 * m + 816) * E₀ ^ (13 * m + 6)) / (n : ℝ) := by gcongr
      _ = E₀ ^ (115 * m + 822) / (n : ℝ) := by
          rw [← pow_add, show 102 * m + 816 + (13 * m + 6) = 115 * m + 822 by ring]
  have hu_le_n : |u| ≤ E₀ ^ (129 * m + 1256) / (n : ℝ) := by
    have htri : |u| ≤ |u - v| + |v| := by
      have := abs_add_le (u - v) v
      simpa using this
    have hsq_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
    have huv1 : E₀ ^ (129 * m + 1255) / (n : ℝ) ^ 2 ≤ E₀ ^ (129 * m + 1255) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos hsq_le
    have hv1 : E₀ ^ (115 * m + 822) / (n : ℝ) ≤ E₀ ^ (129 * m + 1255) / (n : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hE1 (by omega)) hn_pos.le
    calc |u| ≤ E₀ ^ (129 * m + 1255) / (n : ℝ) + E₀ ^ (129 * m + 1255) / (n : ℝ) := by
          linarith only [htri, huv, huv1, hv_le, hv1]
      _ = 2 * E₀ ^ (129 * m + 1255) / (n : ℝ) := by ring
      _ ≤ E₀ * E₀ ^ (129 * m + 1255) / (n : ℝ) := by gcongr; linarith only [hE100]
      _ = E₀ ^ (129 * m + 1256) / (n : ℝ) := by rw [← pow_succ']
  have hu_half : |u| ≤ 1 / 2 := by
    have hpow_le : E₀ ^ (129 * m + 1257) ≤ patchScale m p := by
      rw [patchScale]
      exact pow_le_pow_right₀ hE1 (le_patchExponent (by omega))
    calc |u| ≤ E₀ ^ (129 * m + 1256) / (n : ℝ) := hu_le_n
      _ ≤ E₀ ^ (129 * m + 1256) / E₀ ^ (129 * m + 1257) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow_le.trans hn_ge)
      _ = E₀⁻¹ := by
          have hden : E₀ ^ (129 * m + 1257) = E₀ ^ (129 * m + 1256) * E₀ := by
            rw [show 129 * m + 1257 = (129 * m + 1256) + 1 by ring, pow_succ]
          rw [hden, div_mul_eq_div_div, div_self (pow_pos hE0 _).ne', one_div]
      _ ≤ 1 / 2 := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hE100])
  have hlog_id : Real.log (twoPoint p 0 x) +
      ∑ i : Fin (m + 1), T.tLoc sr i * (x i : ℝ) +
      ((m : ℝ) / 2) * Real.log n - b₀Loc sr - b₁Loc sr / n =
      Real.log (1 + u) - v := by
    have h1u : 1 + u = Y / A₀r := by simp [u]
    rw [h1u, Real.log_div hY_pos.ne' hA₀_pos.ne']
    have hlogY : Real.log Y = ((m : ℝ) / 2) * Real.log n +
        (∑ i, T.tLoc sr i * (x i : ℝ)) + Real.log (twoPoint p 0 x) := by
      simp only [Y]
      rw [Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne'
          (mul_pos (Real.exp_pos _) (twoPoint_pos (pos_of_invCorrLength_pos hl) 0 x)).ne',
        Real.log_mul (Real.exp_pos _).ne' (twoPoint_pos (pos_of_invCorrLength_pos hl) 0 x).ne',
        Real.log_rpow hn_pos, Real.log_exp]
      ring
    rw [hlogY]
    change Real.log (twoPoint p 0 x) + ∑ i, T.tLoc sr i * (x i : ℝ) +
      ((m : ℝ) / 2) * Real.log n - Real.log A₀r - A₁r / A₀r / n = _
    simp only [v]
    ring
  rw [hlog_id]
  have hlog_est := abs_log_one_add_sub_self_le hu_half
  have htri : |Real.log (1 + u) - v| ≤ |Real.log (1 + u) - u| + |u - v| := by
    have := abs_add_le (Real.log (1 + u) - u) (u - v)
    simpa [sub_add_sub_cancel] using this
  have hu_sq : 2 * u ^ 2 ≤ 2 * E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 := by
    have h1 : u ^ 2 ≤ (E₀ ^ (129 * m + 1256) / (n : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_le_n 2
    rw [div_pow, ← pow_mul] at h1
    have hexp : (129 * m + 1256) * 2 = 258 * m + 2512 := by ring
    rw [hexp] at h1
    calc 2 * u ^ 2 ≤ 2 * (E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 * E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 := by ring
  have huv_le2 : E₀ ^ (129 * m + 1255) / (n : ℝ) ^ 2 ≤ E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hE1 (by omega)) (sq_nonneg _)
  calc |Real.log (1 + u) - v| ≤ 2 * u ^ 2 + |u - v| := by linarith only [htri, hlog_est]
    _ ≤ 2 * E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 + E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 := by
        linarith only [hu_sq, huv, huv_le2]
    _ = 3 * E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 := by ring
    _ ≤ E₀ * E₀ ^ (258 * m + 2512) / (n : ℝ) ^ 2 := by gcongr; linarith only [hE100]
    _ = E₀ ^ (258 * m + 2513) / (n : ℝ) ^ 2 := by rw [← pow_succ']
    _ ≤ patchScale m p / (n : ℝ) ^ 2 := by
        gcongr
        rw [patchScale]
        exact pow_le_pow_right₀ hE1 (le_patchExponent (by omega))

/-- **Extract a `LocalPatch m p s₀` from `TiltSurfaceData m p s₀`.** -/
theorem TiltSurfaceData.exists_localPatch
    (T : TiltSurfaceData m p s₀) : Nonempty (LocalPatch m p s₀) := by
  let E₀ := cutLength (m + 1) p
  let D := T.toGaussianData
  have hr_half : (E₀ ^ 130)⁻¹ / 2 ≤ (E₀ ^ 130)⁻¹ :=
    half_le_self (inv_nonneg.2 (pow_nonneg (cutLength_pos (m + 1) p).le 130))
  have hsub : ball s₀ ((E₀ ^ 130)⁻¹ / 2) ⊆ ball s₀ ((E₀ ^ 130)⁻¹) :=
    Metric.ball_subset_ball hr_half
  obtain ⟨hb₀_cd, hb₁_cd, hderiv⟩ := amplitude_log_bounds T
  exact ⟨{
    r := (E₀ ^ 130)⁻¹ / 2
    tLoc := T.tLoc
    b₀Loc := fun s' => Real.log (gaussianLead D.A D.Q (ofRealVec s')).re
    b₁Loc := fun s' =>
      (gaussianSublead D.A D.φ D.Q (ofRealVec s')).re /
        (gaussianLead D.A D.Q (ofRealVec s')).re
    hr := half_pos (inv_pos.2 (pow_pos (cutLength_pos (m + 1) p) 130))
    tLoc_smooth := T.tLoc_smooth.mono hsub
    b₀Loc_smooth := hb₀_cd
    b₁Loc_smooth := hb₁_cd
    fderiv_rate := fun s' hs' h => T.fderiv_rate s' (hsub hs') h
    rate_iteratedFDeriv_le := fun s' hs' k hk => T.rate_iteratedFDeriv_le s' (hsub hs') k hk
    rate_hessian_ge := fun s' hs' h => T.rate_hessian_ge s' (hsub hs') h
    b₀Loc_iteratedFDeriv_le := fun s' hs' k hk => (hderiv s' hs' k hk).1
    b₁Loc_iteratedFDeriv_le := fun s' hs' k hk => (hderiv s' hs' k hk).2
    log_expansion := log_expansion_of_asymptotic T }⟩

end Percolation.Expansion
