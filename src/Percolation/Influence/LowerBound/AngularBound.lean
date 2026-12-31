/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.BranchBounds

/-!
# Growth of the normalized exterior test

We separate a symmetric test from its mean-zero part and combine their lower bounds.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open RecTree

/-- Under a symmetric row vector `y` (with `y ∘ rot4 = y`), the copies of one orbit agree. -/
private theorem f6_symm_transfer {H G : Fin 4 → Fin 4 → ℝ} (hG : ∀ u v, G (rot4 u) v = H u v)
    {y : Fin 4 → ℝ} (hy : (fun i => y (rot4 i)) = y) : mulMat y G = mulMat y H := by
  rw [mulMat_rot hG y, hy]

/-- A symmetric segment endpoint is invariant under `rot4`. -/
private theorem f6_symEnd_rot4 (i : Fin 2) : (fun k => symEnd i (rot4 k)) = symEnd i := by
  funext k
  fin_cases k <;> fin_cases i <;> norm_num [symEnd, symEndQ, rot4]

/-- A symmetric endpoint sees every copy as its role representative. -/
private theorem f6_sym_eq {a b : ℝ} (j : Fin 10) (i : Fin 2) :
    mulMat (symEnd i) (tenCopyMat a b j) =
      mulMat (symEnd i) (tenCopyMat a b (roleIndex (copyRole j))) := by
  have hs := f6_symEnd_rot4 i
  fin_cases j
  · rfl
  · rfl
  · exact f6_symm_transfer (tenCopyMat_rot_2 a b) hs
  · exact (f6_symm_transfer (tenCopyMat_rot_3 a b) hs).trans
      (f6_symm_transfer (tenCopyMat_rot_2 a b) hs)
  · rfl
  · exact f6_symm_transfer (tenCopyMat_rot_5 a b) hs
  · exact (f6_symm_transfer (tenCopyMat_rot_6 a b) hs).trans
      (f6_symm_transfer (tenCopyMat_rot_5 a b) hs)
  · rfl
  · exact f6_symm_transfer (tenCopyMat_rot_8 a b) hs
  · exact (f6_symm_transfer (tenCopyMat_rot_9 a b) hs).trans
      (f6_symm_transfer (tenCopyMat_rot_8 a b) hs)

/-- The symmetric endpoints of every copy are bounded by the role constant `BQ`. -/
private theorem f6_sym_bound {a b : ℝ} (hab : FixedBox a b) (j : Fin 10) (i : Fin 2) :
    hNorm (mulMat (symEnd i) (tenCopyMat a b j)) ≤ (BQ (copyRole j) : ℝ) := by
  rw [f6_sym_eq j i]
  exact (fixedBox_role_bounds hab (copyRole j)).2.1 i

/-- Constants of Table (7), as real numbers, are positive. -/
private theorem f6_pos (r : Fin 4) : 0 < (BQ r : ℝ) ∧ 0 < (AQ r : ℝ) := by
  fin_cases r <;> norm_num [BQ, AQ]

/-- The Table (7) inequality `(2 B + A) / 3 ≤ R`. -/
private theorem f6_R (r : Fin 4) : (2 * (BQ r : ℝ) + (AQ r : ℝ)) / 3 ≤ (RQ r : ℝ) := by
  fin_cases r <;> norm_num [BQ, AQ, RQ]

/-- `AQ` is at most `545/1000`. -/
theorem AQ_le (r : Fin 4) : (AQ r : ℝ) ≤ 545 / 1000 := by
  fin_cases r <;> norm_num [AQ]

/-- Real `q`-power form of the dispersion constant `E_r ≤ (q - 1) D_r R_r^{q - 2}`. -/
private theorem f6_ratio {E c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (h : E ^ 33 * R ^ 16 ≤ c ^ 33) : E ≤ c * R ^ (expQ0 - 2) := by
  have he : expQ0 - 2 = -(16 / 33 : ℝ) := by unfold expQ0; norm_num
  rw [he]
  have hg : 0 < R ^ (16 / 33 : ℝ) := Real.rpow_pos_of_pos hR _
  have hg33 : (R ^ (16 / 33 : ℝ)) ^ 33 = R ^ 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have hprod : (E * R ^ (16 / 33 : ℝ)) ^ 33 ≤ c ^ 33 := by
    rw [mul_pow, hg33]
    exact h
  have h1 : E * R ^ (16 / 33 : ℝ) ≤ c := le_of_pow_le_pow_left₀ (by norm_num) hc hprod
  rw [Real.rpow_neg hR.le]
  calc E = (E * R ^ (16 / 33 : ℝ)) * (R ^ (16 / 33 : ℝ))⁻¹ := by field_simp
    _ ≤ c * (R ^ (16 / 33 : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hg.le)

/-- The dispersion constants: `E_r ≤ (q - 1) D_r R_r^{q - 2}` for every role. -/
private theorem f6_E_role (r : Fin 4) :
    (EQ r : ℝ) ≤ (expQ0 - 1) * (DQ r : ℝ) * (RQ r : ℝ) ^ (expQ0 - 2) := by
  have hc : (0 : ℝ) ≤ (expQ0 - 1) * (DQ r : ℝ) := by
    have : (0 : ℝ) ≤ DQ r := by fin_cases r <;> norm_num [DQ]
    have h1 : (0 : ℝ) ≤ expQ0 - 1 := by unfold expQ0; norm_num
    exact mul_nonneg h1 this
  have hR : (0 : ℝ) < (RQ r : ℝ) := by fin_cases r <;> norm_num [RQ]
  have h33 : (EQ r : ℝ) ^ 33 * (RQ r : ℝ) ^ 16 ≤ ((expQ0 - 1) * (DQ r : ℝ)) ^ 33 := by
    fin_cases r <;> norm_num [expQ0, EQ, RQ, DQ]
  have := f6_ratio hc hR h33
  linarith [this]

/-- `mulMat` is linear in the row argument under scalar multiplication. -/
theorem mulMat_smul (c : ℝ) (y : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) :
    mulMat (c • y) H = c • mulMat y H := by
  funext v
  simp only [mulMat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- `mulMat` is affine in the row argument. -/
private theorem f6_mulMat_combo (a b : Fin 4 → ℝ) (c d : ℝ) (H : Fin 4 → Fin 4 → ℝ) :
    mulMat (c • a + d • b) H = c • mulMat a H + d • mulMat b H := by
  funext v
  simp only [mulMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- The two symmetric endpoints lie in the cone. -/
private theorem f6_symEnd_cone (i : Fin 2) : InCone (symEnd i) := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k <;> fin_cases i <;> norm_num [symEnd, symEndQ]
  · fin_cases i <;> norm_num [symEnd, symEndQ]
  · fin_cases i <;> norm_num [symEnd, symEndQ]

/-- A normalized cone vector lies on the symmetric segment between the two endpoints. -/
private theorem f6_decomp {h : Fin 4 → ℝ} (hh : InCone h) (hL : LForm h = 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      (![mean3 h, mean3 h, mean3 h, h 3] : Fin 4 → ℝ) =
        (1 - lam) • symEnd 0 + lam • symEnd 1 := by
  have c0 : 0 ≤ h 0 ∧ h 0 ≤ h 3 := hh.1 0
  have c1 : 0 ≤ h 1 ∧ h 1 ≤ h 3 := hh.1 1
  have c2 : 0 ≤ h 2 ∧ h 2 ≤ h 3 := hh.1 2
  have hS1 : h 3 ≤ h 0 + h 1 + h 2 := hh.2.1
  have hS2 : h 0 + h 1 + h 2 ≤ 2 * h 3 := hh.2.2
  have hLh : h 3 + (h 0 + h 1 + h 2) / 15 = 1 := by
    have e : LForm h = h 3 + (h 0 + h 1 + h 2) / 15 := by
      unfold LForm mean3
      ring
    rw [← e]
    exact hL
  have hu : h 3 ≤ 15 / 16 := by linarith
  have hl : 15 / 17 ≤ h 3 := by linarith
  refine ⟨(15 / 16 - h 3) * (272 / 15), by linarith, by linarith, ?_⟩
  funext i
  fin_cases i <;> norm_num [symEnd, symEndQ, mean3] <;> linarith

/-- The endpoint tangent bound at a point of the symmetric segment. -/
private theorem f6_s_lower {H : Fin 4 → Fin 4 → ℝ} {r : Fin 4} {s : Fin 4 → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : s = (1 - lam) • symEnd 0 + lam • symEnd 1)
    (hw : 0 < GForm (wVec r))
    (hu1 : (u1Q r : ℝ) ≤ GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
      (expQ0 * hInner (wVec r) (mulMat (symEnd 0) H) - (expQ0 - 1) * GForm (wVec r)))
    (hu2 : (u2Q r : ℝ) ≤ GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
      (expQ0 * hInner (wVec r) (mulMat (symEnd 1) H) - (expQ0 - 1) * GForm (wVec r))) :
    (1 - lam) * (u1Q r : ℝ) + lam * (u2Q r : ℝ) ≤ hNorm (mulMat s H) ^ expQ0 := by
  have hT := tangent_hNorm_rpow_le (w := wVec r) (z := mulMat s H) hw
  have hlin : mulMat s H = (1 - lam) • mulMat (symEnd 0) H + lam • mulMat (symEnd 1) H := by
    rw [hs, f6_mulMat_combo]
  have e : GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
      (expQ0 * hInner (wVec r) (mulMat s H) - (expQ0 - 1) * GForm (wVec r)) =
      (1 - lam) * (GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
        (expQ0 * hInner (wVec r) (mulMat (symEnd 0) H) - (expQ0 - 1) * GForm (wVec r))) +
      lam * (GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
        (expQ0 * hInner (wVec r) (mulMat (symEnd 1) H) - (expQ0 - 1) * GForm (wVec r))) := by
    rw [hlin, hInner_add_right, hInner_smul_right, hInner_smul_right]
    ring
  have m1 := mul_le_mul_of_nonneg_left hu1 (by linarith : (0 : ℝ) ≤ 1 - lam)
  have m2 := mul_le_mul_of_nonneg_left hu2 hlam0
  linarith [hT, e, m1, m2]

/-- The second-order bound for one copy `j`, on the segment of a normalized cone vector. -/
private theorem f6_quad {a b : ℝ} (hab : FixedBox a b) (j : Fin 10) {s d h : Fin 4 → ℝ}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : s = (1 - lam) • symEnd 0 + lam • symEnd 1)
    (hsd : s + d = h) (hh : InCone h) (hL : LForm h = 1) (hLd : LForm d = 0)
    (hcone : ∀ t ∈ Set.Icc (0 : ℝ) 1, InCone (s + t • d)) :
    hNorm (mulMat s (tenCopyMat a b j)) ^ expQ0 +
      expQ0 * GForm (mulMat s (tenCopyMat a b j)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b j)) (mulMat d (tenCopyMat a b j)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ (copyRole j) : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b j)) ≤
      hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0 := by
  have hcop := branch_bounds hab j
  have hLs : LForm s = 1 := by
    have e : LForm h = LForm s + LForm d := by
      rw [← hsd, LForm_add]
    linarith
  have hLpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < LForm (mulMat (s + t • d) (tenCopyMat a b j)) := by
    intro t ht
    have h1 := (hcop (s + t • d) (hcone t ht)).1
    have hLt : LForm (s + t • d) = 1 := by
      rw [LForm_add, LForm_smul, hLd, hLs]
      ring
    rw [hLt] at h1
    linarith
  have hB : hNorm (mulMat s (tenCopyMat a b j)) ≤ (BQ (copyRole j) : ℝ) := by
    rw [hs, f6_mulMat_combo]
    refine le_trans (hNorm_add_le _ _) ?_
    rw [hNorm_smul, hNorm_smul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam),
      abs_of_nonneg hlam0]
    have b0 := f6_sym_bound hab j 0
    have b1 := f6_sym_bound hab j 1
    nlinarith [mul_le_mul_of_nonneg_left b0 (by linarith : (0 : ℝ) ≤ 1 - lam),
      mul_le_mul_of_nonneg_left b1 hlam0]
  have hA : hNorm (mulMat (s + d) (tenCopyMat a b j)) ≤ (AQ (copyRole j) : ℝ) := by
    rw [hsd]
    have h2 := (hcop h hh).2
    rw [hL, mul_one] at h2
    exact h2
  have key := hNorm_rpow_second_order_ge hLpos hB hA (f6_pos (copyRole j)).1
    (f6_pos (copyRole j)).2 (f6_R (copyRole j))
  rw [hsd] at key
  exact key

/-- The role inequality `E_r ≤ (q - 1) D_r R_r^{q-2}` combined with `D_r ≤ dispMat`. -/
private theorem f6_role_ineq {a b : ℝ} (hab : FixedBox a b) (r : Fin 4) :
    (1 / 2 : ℝ) * expQ0 * (EQ r : ℝ) ≤
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ r : ℝ) ^ (expQ0 - 2) *
        dispMat (tenCopyMat a b (roleIndex r)) := by
  have hE := f6_E_role r
  have hD := (fixedBox_role_bounds hab r).2.2.1
  have hexp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * expQ0 := by unfold expQ0; norm_num
  have hc : (0 : ℝ) ≤ (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ r : ℝ) ^ (expQ0 - 2) := by
    have h1 : (0 : ℝ) ≤ expQ0 - 1 := by unfold expQ0; norm_num
    exact mul_nonneg (mul_nonneg hexp0 h1) (Real.rpow_nonneg (by
      have : (0 : ℝ) < RQ r := by fin_cases r <;> norm_num [RQ]
      exact this.le) _)
  calc (1 / 2 : ℝ) * expQ0 * (EQ r : ℝ)
      ≤ (1 / 2 : ℝ) * expQ0 * ((expQ0 - 1) * (DQ r : ℝ) * (RQ r : ℝ) ^ (expQ0 - 2)) :=
        mul_le_mul_of_nonneg_left hE hexp0
    _ = (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ r : ℝ) ^ (expQ0 - 2) * (DQ r : ℝ) := by ring
    _ ≤ (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ r : ℝ) ^ (expQ0 - 2) *
        dispMat (tenCopyMat a b (roleIndex r)) := mul_le_mul_of_nonneg_left hD hc

/-- Summing the endpoint tangent bounds over the ten copies. -/
private theorem f6_s_sum {a b : ℝ} (hab : FixedBox a b) {s : Fin 4 → ℝ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs : s = (1 - lam) • symEnd 0 + lam • symEnd 1) :
    (1 : ℝ) + 148 / 100000 ≤ ∑ j : Fin 10, hNorm (mulMat s (tenCopyMat a b j)) ^ expQ0 := by
  have hterm : ∀ j : Fin 10, (1 - lam) * (u1Q (copyRole j) : ℝ) + lam * (u2Q (copyRole j) : ℝ) ≤
      hNorm (mulMat s (tenCopyMat a b j)) ^ expQ0 := by
    intro j
    have hw := (f4_w_facts (copyRole j)).1
    have hu := fixedBox_role_bounds hab (copyRole j)
    have hu1 := hu.2.2.2.2.1
    have hu2 := hu.2.2.2.2.2
    rw [← f6_sym_eq j 0] at hu1
    rw [← f6_sym_eq j 1] at hu2
    exact f6_s_lower hlam0 hlam1 hs hw hu1 hu2
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hU1 : ∑ j : Fin 10, (u1Q (copyRole j) : ℝ) = 100218 / 100000 := by
    rw [fin10_sum_expand]
    norm_num [copyRole, u1Q]
  have hU2 : ∑ j : Fin 10, (u2Q (copyRole j) : ℝ) = 100148 / 100000 := by
    rw [fin10_sum_expand]
    norm_num [copyRole, u2Q]
  rw [hU1, hU2] at hsum
  linarith

/-- The second-order terms over the ten copies, grouped by role. -/
private theorem f6_C_bound {a b : ℝ} (hab : FixedBox a b) {d : Fin 4 → ℝ} (hd3 : d 3 = 0)
    (hdsum : d 0 + d 1 + d 2 = 0) :
    (1 / 2 : ℝ) * expQ0 * (20956 / 100000) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) ≤
      ∑ j : Fin 10, (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ (copyRole j) : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b j)) := by
  have G0 := sum3_role_zero (a := a) (b := b) hd3 hdsum
  have G1 := sum3_role_block (a := a) (b := b) hd3 hdsum (j₀ := 1) (j₁ := 2) (j₂ := 3)
    (by decide) (by decide) (by decide) (by decide)
  have G2 := sum3_role_block (a := a) (b := b) hd3 hdsum (j₀ := 4) (j₁ := 5) (j₂ := 6)
    (by decide) (by decide) (by decide) (by decide)
  have G3 := sum3_role_block (a := a) (b := b) hd3 hdsum (j₀ := 7) (j₁ := 8) (j₂ := 9)
    (by decide) (by decide) (by decide) (by decide)
  have hr0 : (1 / 2 : ℝ) * expQ0 * (EQ 0 : ℝ) ≤
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 0 : ℝ) ^ (expQ0 - 2) *
        dispMat (tenCopyMat a b 0) := f6_role_ineq hab 0
  have hr1 : (1 / 2 : ℝ) * expQ0 * (EQ 1 : ℝ) ≤
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 1 : ℝ) ^ (expQ0 - 2) *
        dispMat (tenCopyMat a b 1) := f6_role_ineq hab 1
  have hr2 : (1 / 2 : ℝ) * expQ0 * (EQ 2 : ℝ) ≤
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 2 : ℝ) ^ (expQ0 - 2) *
        dispMat (tenCopyMat a b 4) := f6_role_ineq hab 2
  have hr3 : (1 / 2 : ℝ) * expQ0 * (EQ 3 : ℝ) ≤
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 3 : ℝ) ^ (expQ0 - 2) *
        dispMat (tenCopyMat a b 7) := f6_role_ineq hab 3
  have hE0 : (EQ 0 : ℝ) = 76 / 100000 := by norm_num [EQ]
  have hE1 : (EQ 1 : ℝ) = 257 / 10000 := by norm_num [EQ]
  have hE2 : (EQ 2 : ℝ) = 390 / 10000 := by norm_num [EQ]
  have hE3 : (EQ 3 : ℝ) = 49 / 10000 := by norm_num [EQ]
  rw [hE0] at hr0
  rw [hE1] at hr1
  rw [hE2] at hr2
  rw [hE3] at hr3
  have hS : 0 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by positivity
  rw [fin10_sum_expand]
  change (1 / 2 : ℝ) * expQ0 * (20956 / 100000) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) ≤
    (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 0 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 0)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 1 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 1)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 1 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 2)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 1 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 3)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 2 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 4)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 2 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 5)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 2 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 6)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 3 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 7)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 3 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 8)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 3 : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b 9))
  set X0 : ℝ := (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 0 : ℝ) ^ (expQ0 - 2) with hX0
  set X1 : ℝ := (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 1 : ℝ) ^ (expQ0 - 2) with hX1
  set X2 : ℝ := (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 2 : ℝ) ^ (expQ0 - 2) with hX2
  set X3 : ℝ := (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ 3 : ℝ) ^ (expQ0 - 2) with hX3
  have p0 : X0 * GForm (mulMat d (tenCopyMat a b 0)) =
      X0 * (dispMat (tenCopyMat a b 0) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) := by rw [G0]
  have p1 : X1 * (GForm (mulMat d (tenCopyMat a b 1)) + GForm (mulMat d (tenCopyMat a b 2)) +
      GForm (mulMat d (tenCopyMat a b 3))) = X1 * (3 * dispMat (tenCopyMat a b 1) *
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) := by rw [G1]
  have p2 : X2 * (GForm (mulMat d (tenCopyMat a b 4)) + GForm (mulMat d (tenCopyMat a b 5)) +
      GForm (mulMat d (tenCopyMat a b 6))) = X2 * (3 * dispMat (tenCopyMat a b 4) *
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) := by rw [G2]
  have p3 : X3 * (GForm (mulMat d (tenCopyMat a b 7)) + GForm (mulMat d (tenCopyMat a b 8)) +
      GForm (mulMat d (tenCopyMat a b 9))) = X3 * (3 * dispMat (tenCopyMat a b 7) *
      (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) := by rw [G3]
  have q0 := mul_le_mul_of_nonneg_right hr0 hS
  have q1 := mul_le_mul_of_nonneg_right hr1 hS
  have q2 := mul_le_mul_of_nonneg_right hr2 hS
  have q3 := mul_le_mul_of_nonneg_right hr3 hS
  linear_combination q0 + 3 * q1 + 3 * q2 + 3 * q3 - p0 - p1 - p2 - p3

/-- The normalized main inequality: `LForm h = 1`. -/
theorem sum_pow_norm_normalized {a b : ℝ} (hab : FixedBox a b) {h : Fin 4 → ℝ} (hh : InCone h)
    (hL : LForm h = 1) :
    (100145 / 100000 : ℝ) * hNorm h ^ expQ0 ≤
      ∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0 := by
  obtain ⟨lam, hlam0, hlam1, hs'⟩ := f6_decomp hh hL
  obtain ⟨s, hs_def⟩ : ∃ s : Fin 4 → ℝ, s = ![mean3 h, mean3 h, mean3 h, h 3] := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : Fin 4 → ℝ, d = ![angPart h 0, angPart h 1, angPart h 2, 0] :=
    ⟨_, rfl⟩
  have hs_eq : s = (1 - lam) • symEnd 0 + lam • symEnd 1 := by
    rw [hs_def]
    exact hs'
  have s0 : s 0 = mean3 h := by rw [hs_def]; rfl
  have s1 : s 1 = mean3 h := by rw [hs_def]; rfl
  have s2 : s 2 = mean3 h := by rw [hs_def]; rfl
  have s3 : s 3 = h 3 := by rw [hs_def]; rfl
  have d0 : d 0 = angPart h 0 := by rw [hd_def]; rfl
  have d1 : d 1 = angPart h 1 := by rw [hd_def]; rfl
  have d2 : d 2 = angPart h 2 := by rw [hd_def]; rfl
  have d3 : d 3 = 0 := by rw [hd_def]; rfl
  have e0 : angPart h 0 = h 0 - mean3 h := rfl
  have e1 : angPart h 1 = h 1 - mean3 h := rfl
  have e2 : angPart h 2 = h 2 - mean3 h := rfl
  have hsd : s + d = h := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · change s 0 + d 0 = h 0
      rw [s0, d0, e0]
      ring
    · change s 1 + d 1 = h 1
      rw [s1, d1, e1]
      ring
    · change s 2 + d 2 = h 2
      rw [s2, d2, e2]
      ring
    · change s 3 + d 3 = h 3
      rw [s3, d3]
      ring
  have hd_sum : d 0 + d 1 + d 2 = 0 := by
    rw [d0, d1, d2, e0, e1, e2]
    unfold mean3
    ring
  have hLd : LForm d = 0 := by
    unfold LForm mean3
    rw [d3, d0, d1, d2, e0, e1, e2]
    unfold mean3
    ring
  have hs_cone : InCone s := by
    rw [hs_eq]
    exact cone5_add (cone5_smul (by linarith) (f6_symEnd_cone 0))
      (cone5_smul hlam0 (f6_symEnd_cone 1))
  have hcone : ∀ t ∈ Set.Icc (0 : ℝ) 1, InCone (s + t • d) := by
    intro t ht
    have e : s + t • d = (1 - t) • s + t • h := by
      rw [← hsd]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact cone5_add (cone5_smul (by linarith [ht.2]) hs_cone) (cone5_smul ht.1 hh)
  have hquad : ∀ j : Fin 10, hNorm (mulMat s (tenCopyMat a b j)) ^ expQ0 +
      expQ0 * GForm (mulMat s (tenCopyMat a b j)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b j)) (mulMat d (tenCopyMat a b j)) +
      (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * (RQ (copyRole j) : ℝ) ^ (expQ0 - 2) *
        GForm (mulMat d (tenCopyMat a b j)) ≤
      hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0 :=
    fun j => f6_quad hab j hlam0 hlam1 hs_eq hsd hh hL hLd hcone
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hquad j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hs3 : s 0 = s 1 ∧ s 1 = s 2 := ⟨by rw [s0, s1], by rw [s1, s2]⟩
  have hlin := (sum_angular_terms_eq (a := a) (b := b) hs3 d3 hd_sum).1
  have hlin' : ∑ j : Fin 10, expQ0 * GForm (mulMat s (tenCopyMat a b j)) ^ (-(8 / 33 : ℝ)) *
      hInner (mulMat s (tenCopyMat a b j)) (mulMat d (tenCopyMat a b j)) = 0 := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hlin, mul_zero]
  have hlow1 := f6_s_sum hab hlam0 hlam1 hs_eq
  have hlow2 := f6_C_bound hab d3 hd_sum
  rw [hlin'] at hsum
  have hS : hNorm h ^ expQ0 = GForm h ^ (25 / 33 : ℝ) := s2_hNorm_rpow h
  have hGh : GForm h = 1 + (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) / 5 := by
    have hLh' : LForm h = 1 := hL
    have : GForm h = LForm h * LForm h + (angPart h 0 * angPart h 0 + angPart h 1 * angPart h 1 +
        angPart h 2 * angPart h 2) / 5 := by
      unfold GForm hInner
      simp [Fin.sum_univ_three]
    rw [this, hL, d0, d1, d2]
    ring
  have hpow : GForm h ^ (25 / 33 : ℝ) ≤ 1 + (25 / 33) * ((d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) / 5) := by
    rw [hGh]
    have hS0 : (0 : ℝ) ≤ (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) / 5 := by positivity
    have := rpow_one_add_le_one_add_mul_self (s := (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) / 5)
      (by linarith) (p := 25 / 33) (by norm_num) (by norm_num)
    linarith
  have hS0 : (0 : ℝ) ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by positivity
  have hq : expQ0 = 50 / 33 := rfl
  simp only [hq] at hsum hlow1 hlow2 hS ⊢
  linarith [hS, hpow, hsum, hlow1, hlow2, hS0]

end Percolation.Influence.LowerBound
