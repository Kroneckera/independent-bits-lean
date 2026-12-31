/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.RoleSums

/-!
# Perturbation of the four roles and invariance of the cone

The bounds on the model matrices extend to the fixed box and to all ten copies.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset
namespace Percolation.Influence.LowerBound

open RecTree
/-- Entrywise perturbation of a row-vector product, for `∑ |v u| ≤ 3`. -/
private theorem f4_mulMat_close (v : Fin 4 → ℝ) (hv : |v 0| + |v 1| + |v 2| + |v 3| ≤ 3)
    (H K : Fin 4 → Fin 4 → ℝ) {δ : ℝ} (hHK : ∀ u w, |H u w - K u w| ≤ δ) (j : Fin 4) :
    |mulMat v H j - mulMat v K j| ≤ 3 * δ := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hHK 0 0)
  have e : mulMat v H j - mulMat v K j = ∑ u, v u * (H u j - K u j) := by
    simp only [mulMat, mul_sub, Finset.sum_sub_distrib]
  have b : ∀ u, |v u * (H u j - K u j)| ≤ |v u| * δ := fun u => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hHK u j) (abs_nonneg _)
  rw [e]
  calc |∑ u, v u * (H u j - K u j)| ≤ ∑ u, |v u * (H u j - K u j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u, |v u| * δ := Finset.sum_le_sum fun u _ => b u
    _ = (|v 0| + |v 1| + |v 2| + |v 3|) * δ := by rw [← Finset.sum_mul, Fin.sum_univ_four]
    _ ≤ 3 * δ := mul_le_mul_of_nonneg_right hv hδ

/-- Norm of the difference of two row-vector products. -/
private theorem f4_hNorm_diff (v : Fin 4 → ℝ) (hv : |v 0| + |v 1| + |v 2| + |v 3| ≤ 3)
    (H K : Fin 4 → Fin 4 → ℝ) {δ : ℝ} (hHK : ∀ u w, |H u w - K u w| ≤ δ) :
    hNorm (mulMat v H - mulMat v K) ≤ 9 / 2 * δ := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hHK 0 0)
  have h := hNorm_le_three_halves_of_forall_abs_le (h := mulMat v H - mulMat v K)
    (M := 3 * δ) (by linarith) (fun j => by
      rw [Pi.sub_apply]
      exact f4_mulMat_close v hv H K hHK j)
  linarith

/-- `hNorm x ≤ hNorm y + hNorm (x - y)`. -/
private theorem f4_hNorm_le_add (x y : Fin 4 → ℝ) : hNorm x ≤ hNorm y + hNorm (x - y) := by
  have h := hNorm_add_le y (x - y)
  have e : y + (x - y) = x := by abel
  rw [e] at h
  exact h

/-- `LForm` of a row-vector product moves by at most `(18/5) δ`. -/
private theorem f4_LForm_close (v : Fin 4 → ℝ) (hv : |v 0| + |v 1| + |v 2| + |v 3| ≤ 3)
    (H K : Fin 4 → Fin 4 → ℝ) {δ : ℝ} (hHK : ∀ u w, |H u w - K u w| ≤ δ) :
    |LForm (mulMat v H) - LForm (mulMat v K)| ≤ 18 / 5 * δ := by
  have b0 := abs_le.1 (f4_mulMat_close v hv H K hHK 0)
  have b1 := abs_le.1 (f4_mulMat_close v hv H K hHK 1)
  have b2 := abs_le.1 (f4_mulMat_close v hv H K hHK 2)
  have b3 := abs_le.1 (f4_mulMat_close v hv H K hHK 3)
  unfold LForm mean3
  rw [abs_le]
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- A vector with `GForm x ≤ c ^ 2` and `c ≥ 0` has `hNorm x ≤ c`. -/
private theorem f4_hNorm_le_of_GForm {x : Fin 4 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : GForm x ≤ c ^ 2) : hNorm x ≤ c := by
  unfold hNorm
  calc Real.sqrt (GForm x) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

/-- `GForm x - GForm y = [x - y, x + y]`. -/
private theorem f4_GForm_sub (x y : Fin 4 → ℝ) :
    GForm x - GForm y = hInner (x - y) (x + y) := by
  have hsub : ∀ h k m : Fin 4 → ℝ, hInner (h - k) m = hInner h m - hInner k m := by
    intro h k m
    have e : h - k = h + (-1 : ℝ) • k := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, hInner_add_left, hInner_smul_left]
    ring
  unfold GForm
  rw [hInner_add_right, hsub x y x, hsub x y y, hInner_symm x y]
  ring

/-- `hInner` against a fixed vector moves by at most `M δ` under a bounded perturbation. -/
private theorem f4_hInner_close (w x y : Fin 4 → ℝ) {M δ : ℝ} (hw : hNorm w ≤ M)
    (hxy : hNorm (x - y) ≤ δ) (hM : 0 ≤ M) : |hInner w x - hInner w y| ≤ M * δ := by
  have e : y + (x - y) = x := by abel
  have h1 : hInner w x = hInner w y + hInner w (x - y) := by
    rw [← hInner_add_right w y (x - y), e]
  have h2 : hInner w x - hInner w y = hInner w (x - y) := by rw [h1]; ring
  rw [h2]
  calc |hInner w (x - y)| ≤ hNorm w * hNorm (x - y) := abs_hInner_le w (x - y)
    _ ≤ M * δ := mul_le_mul hw hxy (hNorm_nonneg _) hM

/-- The row-centred matrix `c_i(H) v = H (castSucc i) v - (H 0 v + H 1 v + H 2 v) / 3`. -/
private noncomputable def f4_cen (H : Fin 4 → Fin 4 → ℝ) (i : Fin 3) : Fin 4 → ℝ :=
  fun v => H i.castSucc v - (H 0 v + H 1 v + H 2 v) / 3

/-- Dispersion as the half-sum of `GForm` of the three centred rows. -/
private theorem f4_dispMat_eq (H : Fin 4 → Fin 4 → ℝ) :
    dispMat H = 1 / 2 * (GForm (f4_cen H 0) + GForm (f4_cen H 1) + GForm (f4_cen H 2)) := by
  unfold dispMat f4_cen
  simp only [Fin.sum_univ_three]

/-- One centred row of `H` against that of `K`: the `GForm` moves by `3 δ (2 M + 3 δ)`. -/
private theorem f4_row_close {H K : Fin 4 → Fin 4 → ℝ} {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hHK : ∀ u w, |H u w - K u w| ≤ δ) {i : Fin 3} (hK : GForm (f4_cen K i) ≤ M ^ 2) :
    |GForm (f4_cen H i) - GForm (f4_cen K i)| ≤ 3 * δ * (2 * M + 3 * δ) := by
  have he : hNorm (f4_cen H i - f4_cen K i) ≤ 3 * δ := by
    have h := hNorm_le_three_halves_of_forall_abs_le (h := f4_cen H i - f4_cen K i)
      (M := 2 * δ) (by linarith) (fun v => by
        have h0 := abs_le.1 (hHK 0 v)
        have h1 := abs_le.1 (hHK 1 v)
        have h2 := abs_le.1 (hHK 2 v)
        have hi := abs_le.1 (hHK i.castSucc v)
        simp only [Pi.sub_apply, f4_cen]
        rw [abs_le]
        constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, hi.1, hi.2])
    linarith
  have hKn : hNorm (f4_cen K i) ≤ M := f4_hNorm_le_of_GForm hM hK
  have hHn : hNorm (f4_cen H i) ≤ M + 3 * δ := by
    have := f4_hNorm_le_add (f4_cen H i) (f4_cen K i)
    linarith
  rw [f4_GForm_sub]
  calc |hInner (f4_cen H i - f4_cen K i) (f4_cen H i + f4_cen K i)|
      ≤ hNorm (f4_cen H i - f4_cen K i) * hNorm (f4_cen H i + f4_cen K i) :=
        abs_hInner_le _ _
    _ ≤ (3 * δ) * (2 * M + 3 * δ) := by
        apply mul_le_mul he _ (hNorm_nonneg _) (by linarith)
        have := hNorm_add_le (f4_cen H i) (f4_cen K i)
        linarith

/-- Dispersion of `H` against `K`, when all centred rows of `K` have `hNorm ≤ M`. -/
private theorem f4_dispMat_close {H K : Fin 4 → Fin 4 → ℝ} {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hHK : ∀ u w, |H u w - K u w| ≤ δ) (hK : ∀ i : Fin 3, GForm (f4_cen K i) ≤ M ^ 2) :
    |dispMat H - dispMat K| ≤ 9 / 2 * δ * (2 * M + 3 * δ) := by
  rw [f4_dispMat_eq H, f4_dispMat_eq K]
  have h0 := f4_row_close hδ hM hHK (hK 0)
  have h1 := f4_row_close hδ hM hHK (hK 1)
  have h2 := f4_row_close hδ hM hHK (hK 2)
  have e : 1 / 2 * (GForm (f4_cen H 0) + GForm (f4_cen H 1) + GForm (f4_cen H 2)) -
      1 / 2 * (GForm (f4_cen K 0) + GForm (f4_cen K 1) + GForm (f4_cen K 2)) =
      1 / 2 * ((GForm (f4_cen H 0) - GForm (f4_cen K 0)) +
        (GForm (f4_cen H 1) - GForm (f4_cen K 1)) + (GForm (f4_cen H 2) - GForm (f4_cen K 2))) := by
    ring
  rw [e, abs_le]
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

/-- Each centred row of `K_r` has `GForm` at most `(32/100)²` when `dispMat K ≤ 1/20`. -/
private theorem f4_disp_row_bound {K : Fin 4 → Fin 4 → ℝ} (hK : dispMat K ≤ 1 / 20) (i : Fin 3) :
    GForm (f4_cen K i) ≤ (32 / 100 : ℝ) ^ 2 := by
  have e := f4_dispMat_eq K
  have g0 := GForm_nonneg (f4_cen K 0)
  have g1 := GForm_nonneg (f4_cen K 1)
  have g2 := GForm_nonneg (f4_cen K 2)
  have hsum : GForm (f4_cen K 0) + GForm (f4_cen K 1) + GForm (f4_cen K 2) ≤ 1 / 10 := by
    linarith
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> norm_num <;> linarith

/-- Coefficients of the cone vertices are bounded in `ℓ¹` by `3`. -/
private theorem f4_cone_abs (k : Fin 6) :
    |coneVert k 0| + |coneVert k 1| + |coneVert k 2| + |coneVert k 3| ≤ 3 := by
  fin_cases k <;> norm_num [coneVert, coneVertQ]

/-- The symmetric segment endpoints have `ℓ¹` norm at most `3`. -/
private theorem f4_symEnd_abs (i : Fin 2) :
    |symEnd i 0| + |symEnd i 1| + |symEnd i 2| + |symEnd i 3| ≤ 3 := by
  fin_cases i <;> norm_num [symEnd, symEndQ]

private theorem f4_mulMat_KMat (h : Fin 4 → ℚ) (r v : Fin 4) :
    mulMat (fun i => (h i : ℝ)) (KMat r) v = ((mulMatQ h (KQ r) v : ℚ) : ℝ) := by
  simp [mulMat, mulMatQ, KMat, KQ, Fin.sum_univ_four]
private theorem f4_LForm_cast (h : Fin 4 → ℚ) :
    LForm (fun i => (h i : ℝ)) = ((LFormQ h : ℚ) : ℝ) := by simp [LForm, mean3, LFormQ]; ring
private theorem f4_hInner_cast (h k : Fin 4 → ℚ) :
    hInner (fun i => (h i : ℝ)) (fun i => (k i : ℝ)) = ((hInnerQ h k : ℚ) : ℝ) := by
  simp [hInner, LForm, mean3, angPart, hInnerQ, LFormQ, angPartQ, Fin.sum_univ_three,
    show Fin.castSucc (1 : Fin 3) = 1 from rfl, show Fin.castSucc (2 : Fin 3) = 2 from rfl]; ring
private theorem f4_GForm_wVec (r : Fin 4) : GForm (wVec r) = ((GFormQ (wVecQ r) : ℚ) : ℝ) :=
  f4_hInner_cast (wVecQ r) (wVecQ r)
private theorem f4_hInner_sym (i : Fin 2) (r : Fin 4) :
    hInner (wVec r) (mulMat (symEnd i) (KMat r)) =
      ((hInnerQ (wVecQ r) (mulMatQ (symEndQ i) (KQ r)) : ℚ) : ℝ) :=
  (congrArg (hInner (wVec r)) (funext (f4_mulMat_KMat (symEndQ i) r))).trans
    (f4_hInner_cast (wVecQ r) (mulMatQ (symEndQ i) (KQ r)))

/-- Vertex bounds at the reference matrices `K_r`, transferred from `angular_rat_vert`. -/
private theorem f4_vert_facts (r : Fin 4) (k : Fin 6) :
    (3 / 100 + 5 / 10 ^ 6 : ℝ) ≤ LForm (mulMat (coneVert k) (KMat r)) ∧
      GForm (mulMat (coneVert k) (KMat r)) ≤ ((AQ r : ℝ) - 5 / 10 ^ 6) ^ 2 ∧
      (0 : ℝ) ≤ (AQ r : ℝ) - 5 / 10 ^ 6 := by
  have e : mulMat (coneVert k) (KMat r) = fun v => ((mulMatQ (coneVertQ k) (KQ r) v : ℚ) : ℝ) :=
    funext (f4_mulMat_KMat (coneVertQ k) r)
  rw [e, f4_LForm_cast, GForm, f4_hInner_cast]
  exact ⟨by simpa using (Rat.cast_le (K := ℝ)).2 (angular_rat_vert r k).1,
    by simpa [GFormQ] using (Rat.cast_le (K := ℝ)).2 (angular_rat_vert r k).2.1,
    by simpa using (Rat.cast_le (K := ℝ)).2 (angular_rat_vert r k).2.2⟩

/-- Symmetric-endpoint bounds at the reference matrices `K_r`, from `angular_rat_sym`. -/
private theorem f4_sym_facts (r : Fin 4) (i : Fin 2) :
    GForm (mulMat (symEnd i) (KMat r)) ≤ ((BQ r : ℝ) - 5 / 10 ^ 6) ^ 2 ∧
      (0 : ℝ) ≤ (BQ r : ℝ) - 5 / 10 ^ 6 := by
  have e : mulMat (symEnd i) (KMat r) = fun v => ((mulMatQ (symEndQ i) (KQ r) v : ℚ) : ℝ) :=
    funext (f4_mulMat_KMat (symEndQ i) r)
  rw [e, GForm, f4_hInner_cast]
  exact ⟨by simpa [GFormQ] using (Rat.cast_le (K := ℝ)).2 (angular_rat_sym r i).1,
    by simpa using (Rat.cast_le (K := ℝ)).2 (angular_rat_sym r i).2⟩

/-- Dispersion bounds at the reference matrices `K_r`. -/
private theorem f4_disp_facts (r : Fin 4) :
    (DQ r : ℝ) + 5 / 10 ^ 6 ≤ dispMat (KMat r) ∧ dispMat (KMat r) ≤ 1 / 20 := by
  fin_cases r <;> norm_num [dispMat, GForm, hInner, LForm, mean3, angPart, KMat, KInt, DQ,
    Fin.sum_univ_three, Fin.sum_univ_four]

/-- Tangent base point `w_r` bounds: `0 < G(w_r) ≤ (33/100)²` and `G(w_r) < Z_r`. -/
theorem f4_w_facts (r : Fin 4) :
    0 < GForm (wVec r) ∧ GForm (wVec r) ≤ (33 / 100 : ℝ) ^ 2 ∧ GForm (wVec r) < (ZQ r : ℝ) := by
  obtain ⟨g0, g1, g2, -, -, -, -⟩ := angular_rat_tan r
  rw [f4_GForm_wVec]
  exact ⟨by simpa using (Rat.cast_pos (K := ℝ)).2 g0,
    by simpa using (Rat.cast_le (K := ℝ)).2 g2, by simpa using (Rat.cast_lt (K := ℝ)).2 g1⟩

/-- Tangent values and table constants at `w_r`, for both endpoints, from `angular_rat_tan`. -/
private theorem f4_t_facts (r : Fin 4) :
    (t1Q r : ℝ) ≤ expQ0 * (hInner (wVec r) (mulMat (symEnd 0) (KMat r)) - 2 / 10 ^ 6) -
        (expQ0 - 1) * GForm (wVec r) ∧
      (t2Q r : ℝ) ≤ expQ0 * (hInner (wVec r) (mulMat (symEnd 1) (KMat r)) - 2 / 10 ^ 6) -
        (expQ0 - 1) * GForm (wVec r) ∧
      0 < (t1Q r : ℝ) ∧ 0 < (t2Q r : ℝ) ∧ 0 ≤ (u1Q r : ℝ) ∧ 0 ≤ (u2Q r : ℝ) ∧
      (u1Q r : ℝ) ^ 33 * (ZQ r : ℝ) ^ 8 ≤ (t1Q r : ℝ) ^ 33 ∧
      (u2Q r : ℝ) ^ 33 * (ZQ r : ℝ) ^ 8 ≤ (t2Q r : ℝ) ^ 33 := by
  obtain ⟨-, -, -, h1, h2, h3, h4⟩ := angular_rat_tan r
  obtain ⟨p1, p2, q1, q2⟩ : 0 < t1Q r ∧ 0 < t2Q r ∧ 0 ≤ u1Q r ∧ 0 ≤ u2Q r := by
    fin_cases r <;> norm_num [t1Q, t2Q, u1Q, u2Q]
  rw [f4_GForm_wVec, f4_hInner_sym 0, f4_hInner_sym 1, show expQ0 = 50 / 33 by norm_num [expQ0]]
  exact ⟨by simpa using (Rat.cast_le (K := ℝ)).2 h1, by simpa using (Rat.cast_le (K := ℝ)).2 h2,
    by simpa using (Rat.cast_pos (K := ℝ)).2 p1, by simpa using (Rat.cast_pos (K := ℝ)).2 p2,
    by simpa using (Rat.cast_nonneg (K := ℝ)).2 q1, by simpa using (Rat.cast_nonneg (K := ℝ)).2 q2,
    by simpa using (Rat.cast_le (K := ℝ)).2 h3, by simpa using (Rat.cast_le (K := ℝ)).2 h4⟩

/-- From `t ≤ X`, `u^33 Z^8 ≤ t^33` and `G < Z`, the tangent bound `u ≤ G^{-8/33} X`. -/
private theorem f4_u_bound {u t G Z X : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (hG : 0 < G)
    (hGZ : G < Z) (hX : t ≤ X) (hut : u ^ 33 * Z ^ 8 ≤ t ^ 33) :
    u ≤ G ^ (-(8 / 33 : ℝ)) * X := by
  have hg : 0 < G ^ (8 / 33 : ℝ) := Real.rpow_pos_of_pos hG _
  have hg0 : G ^ (8 / 33 : ℝ) ≠ 0 := hg.ne'
  have hg33 : (G ^ (8 / 33 : ℝ)) ^ 33 = G ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]
    norm_num
  have hG8 : G ^ 8 ≤ Z ^ 8 := pow_le_pow_left₀ hG.le hGZ.le 8
  have hprod : (u * G ^ (8 / 33 : ℝ)) ^ 33 ≤ t ^ 33 := by
    rw [mul_pow, hg33]
    calc u ^ 33 * G ^ 8 ≤ u ^ 33 * Z ^ 8 := mul_le_mul_of_nonneg_left hG8 (pow_nonneg hu _)
      _ ≤ t ^ 33 := hut
  have h1 : u * G ^ (8 / 33 : ℝ) ≤ t := le_of_pow_le_pow_left₀ (by norm_num) ht.le hprod
  have hneg : G ^ (-(8 / 33 : ℝ)) = (G ^ (8 / 33 : ℝ))⁻¹ := Real.rpow_neg hG.le _
  rw [hneg]
  calc u = (u * G ^ (8 / 33 : ℝ)) * (G ^ (8 / 33 : ℝ))⁻¹ := by field_simp
    _ ≤ t * (G ^ (8 / 33 : ℝ))⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hg.le)
    _ ≤ X * (G ^ (8 / 33 : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hX (inv_nonneg.2 hg.le)
    _ = (G ^ (8 / 33 : ℝ))⁻¹ * X := by ring

/-- Uniform bounds for the four representative matrices throughout the fixed box. -/
theorem fixedBox_role_bounds {a b : ℝ} (hab : FixedBox a b) (r : Fin 4) :
    (∀ k : Fin 6, (3 / 100 : ℝ) ≤ LForm (mulMat (coneVert k) (tenCopyMat a b (roleIndex r))) ∧
      hNorm (mulMat (coneVert k) (tenCopyMat a b (roleIndex r))) ≤ (AQ r : ℝ)) ∧
    (∀ i : Fin 2, hNorm (mulMat (symEnd i) (tenCopyMat a b (roleIndex r))) ≤ (BQ r : ℝ)) ∧
    (DQ r : ℝ) ≤ dispMat (tenCopyMat a b (roleIndex r)) ∧
    0 < GForm (wVec r) ∧
    (u1Q r : ℝ) ≤ GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
      (expQ0 * hInner (wVec r) (mulMat (symEnd 0) (tenCopyMat a b (roleIndex r))) -
        (expQ0 - 1) * GForm (wVec r)) ∧
    (u2Q r : ℝ) ≤ GForm (wVec r) ^ (-(8 / 33 : ℝ)) *
      (expQ0 * hInner (wVec r) (mulMat (symEnd 1) (tenCopyMat a b (roleIndex r))) -
        (expQ0 - 1) * GForm (wVec r)) := by
  have hH : ∀ u w, |tenCopyMat a b (roleIndex r) u w - KMat r u w| ≤ 1 / 10 ^ 6 :=
    fun u w => abs_tenCopyMat_sub_KMat_le hab r u w
  have hδ : (0 : ℝ) ≤ 1 / 10 ^ 6 := by norm_num
  obtain ⟨hw0, hw1, hwZ⟩ := f4_w_facts r
  obtain ⟨ht1, ht2, hpt1, hpt2, hu1, hu2, hz1, hz2⟩ := f4_t_facts r
  have hwM : hNorm (wVec r) ≤ 33 / 100 := f4_hNorm_le_of_GForm (by norm_num) hw1
  have hexp0 : (0 : ℝ) ≤ expQ0 := by unfold expQ0; norm_num
  refine ⟨fun k => ⟨?_, ?_⟩, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hL, -, -⟩ := f4_vert_facts r k
    have h1 := (abs_le.1 (f4_LForm_close (coneVert k) (f4_cone_abs k)
      (tenCopyMat a b (roleIndex r)) (KMat r) hH)).1
    linarith
  · obtain ⟨-, hG, hA⟩ := f4_vert_facts r k
    have hK := f4_hNorm_le_of_GForm hA hG
    have h1 := f4_hNorm_diff (coneVert k) (f4_cone_abs k) (tenCopyMat a b (roleIndex r))
      (KMat r) hH
    have h2 := f4_hNorm_le_add (mulMat (coneVert k) (tenCopyMat a b (roleIndex r)))
      (mulMat (coneVert k) (KMat r))
    linarith
  · obtain ⟨hG, hB⟩ := f4_sym_facts r i
    have hK := f4_hNorm_le_of_GForm hB hG
    have h1 := f4_hNorm_diff (symEnd i) (f4_symEnd_abs i) (tenCopyMat a b (roleIndex r))
      (KMat r) hH
    have h2 := f4_hNorm_le_add (mulMat (symEnd i) (tenCopyMat a b (roleIndex r)))
      (mulMat (symEnd i) (KMat r))
    linarith
  · obtain ⟨hD, hDK⟩ := f4_disp_facts r
    have hK : ∀ i : Fin 3, GForm (f4_cen (KMat r) i) ≤ (32 / 100 : ℝ) ^ 2 :=
      fun i => f4_disp_row_bound hDK i
    have h1 := f4_dispMat_close (δ := 1 / 10 ^ 6) (M := 32 / 100) hδ (by norm_num) hH hK
    have h2 := (abs_le.1 h1).1
    linarith
  · exact hw0
  · have hIH : hInner (wVec r) (mulMat (symEnd 0) (KMat r)) - 2 / 10 ^ 6 ≤
        hInner (wVec r) (mulMat (symEnd 0) (tenCopyMat a b (roleIndex r))) := by
      have h := (abs_le.1 (f4_hInner_close (wVec r)
        (mulMat (symEnd 0) (tenCopyMat a b (roleIndex r))) (mulMat (symEnd 0) (KMat r)) hwM
        (f4_hNorm_diff (symEnd 0) (f4_symEnd_abs 0) (tenCopyMat a b (roleIndex r)) (KMat r) hH)
        (by norm_num))).1
      linarith
    have hm := mul_le_mul_of_nonneg_left hIH hexp0
    have hX : (t1Q r : ℝ) ≤
        expQ0 * hInner (wVec r) (mulMat (symEnd 0) (tenCopyMat a b (roleIndex r))) -
        (expQ0 - 1) * GForm (wVec r) := by
      linarith
    exact f4_u_bound hu1 hpt1 hw0 hwZ hX hz1
  · have hIH : hInner (wVec r) (mulMat (symEnd 1) (KMat r)) - 2 / 10 ^ 6 ≤
        hInner (wVec r) (mulMat (symEnd 1) (tenCopyMat a b (roleIndex r))) := by
      have h := (abs_le.1 (f4_hInner_close (wVec r)
        (mulMat (symEnd 1) (tenCopyMat a b (roleIndex r))) (mulMat (symEnd 1) (KMat r)) hwM
        (f4_hNorm_diff (symEnd 1) (f4_symEnd_abs 1) (tenCopyMat a b (roleIndex r)) (KMat r) hH)
        (by norm_num))).1
      linarith
    have hm := mul_le_mul_of_nonneg_left hIH hexp0
    have hX : (t2Q r : ℝ) ≤
        expQ0 * hInner (wVec r) (mulMat (symEnd 1) (tenCopyMat a b (roleIndex r))) -
        (expQ0 - 1) * GForm (wVec r) := by
      linarith
    exact f4_u_bound hu2 hpt2 hw0 hwZ hX hz2

/-- The zero vector lies in the cone. -/
private theorem cone5_zero : InCone (0 : Fin 4 → ℝ) := by
  refine ⟨fun i => ?_, ?_, ?_⟩ <;> simp

/-- The cone is closed under addition. -/
theorem cone5_add {x y : Fin 4 → ℝ} (hx : InCone x) (hy : InCone y) :
    InCone (x + y) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply]
    exact ⟨by linarith [(hx1 i).1, (hy1 i).1], by linarith [(hx1 i).2, (hy1 i).2]⟩
  · simp only [Pi.add_apply]
    linarith
  · simp only [Pi.add_apply]
    linarith

/-- The cone is closed under multiplication by nonnegative scalars. -/
theorem cone5_smul {c : ℝ} (hc : 0 ≤ c) {x : Fin 4 → ℝ} (hx : InCone x) :
    InCone (c • x) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc (hx1 i).1, mul_le_mul_of_nonneg_left (hx1 i).2 hc⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx2 hc]
  · simp only [Pi.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hx3 hc]

/-- Nonnegative finite combinations of cone members stay in the cone. -/
private theorem cone5_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, InCone (f i)) :
    InCone (∑ i ∈ s, w i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cone5_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cone5_add (cone5_smul (hw a (Finset.mem_insert_self a s))
        (hf a (Finset.mem_insert_self a s)))
      (ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- The cone is invariant under the rotation `rot4` of the first three coordinates. -/
theorem cone5_rot4 {h : Fin 4 → ℝ} (hh : InCone h) :
    InCone (fun i => h (rot4 i)) := by
  obtain ⟨h1, h2, h3⟩ := hh
  have c0 : 0 ≤ h 0 ∧ h 0 ≤ h 3 := h1 0
  have c1 : 0 ≤ h 1 ∧ h 1 ≤ h 3 := h1 1
  have c2 : 0 ≤ h 2 ∧ h 2 ≤ h 3 := h1 2
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · change 0 ≤ h 1 ∧ h 1 ≤ h 3
      exact c1
    · change 0 ≤ h 2 ∧ h 2 ≤ h 3
      exact c2
    · change 0 ≤ h 0 ∧ h 0 ≤ h 3
      exact c0
  · change h 3 ≤ h 1 + h 2 + h 0
    linarith
  · change h 1 + h 2 + h 0 ≤ 2 * h 3
    linarith

/-- Strict margin `ε` for the defining inequalities of `InCone`. -/
private def cone5_margin (y : Fin 4 → ℝ) (ε : ℝ) : Prop :=
  ε ≤ y 0 ∧ ε ≤ y 1 ∧ ε ≤ y 2 ∧ y 0 + ε ≤ y 3 ∧ y 1 + ε ≤ y 3 ∧ y 2 + ε ≤ y 3 ∧
    y 3 + ε ≤ y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 + ε ≤ 2 * y 3

/-- A vector within `δ` of a vector with margin `ε` lies in the cone when `5 δ ≤ ε`. -/
private theorem cone5_of_close {x y : Fin 4 → ℝ} {ε δ : ℝ} (hy : cone5_margin y ε)
    (hxy : ∀ j : Fin 4, |x j - y j| ≤ δ) (hδ : 5 * δ ≤ ε) : InCone x := by
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := hy
  obtain ⟨a0, a0'⟩ := abs_le.1 (hxy 0)
  obtain ⟨a1, a1'⟩ := abs_le.1 (hxy 1)
  obtain ⟨a2, a2'⟩ := abs_le.1 (hxy 2)
  obtain ⟨a3, a3'⟩ := abs_le.1 (hxy 3)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · change 0 ≤ x 0 ∧ x 0 ≤ x 3
      constructor <;> linarith
    · change 0 ≤ x 1 ∧ x 1 ≤ x 3
      constructor <;> linarith
    · change 0 ≤ x 2 ∧ x 2 ≤ x 3
      constructor <;> linarith
  · change x 3 ≤ x 0 + x 1 + x 2
    linarith
  · change x 0 + x 1 + x 2 ≤ 2 * x 3
    linarith

/-- Entrywise perturbation of a cone vertex image: a vector with entries in `[-1, 1]`. -/
private theorem cone5_abs_mulMat_sub_le (v : Fin 4 → ℝ) (hv : ∀ u, |v u| ≤ 1)
    (H K : Fin 4 → Fin 4 → ℝ) {δ : ℝ} (hHK : ∀ u w, |H u w - K u w| ≤ δ) (j : Fin 4) :
    |mulMat v H j - mulMat v K j| ≤ 4 * δ := by
  have e : mulMat v H j - mulMat v K j = ∑ u, v u * (H u j - K u j) := by
    simp only [mulMat, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b : ∀ u, |v u * (H u j - K u j)| ≤ δ := fun u => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv u)).trans (hHK u j)
  rw [Fin.sum_univ_four]
  linarith [b 0, b 1, b 2, b 3]

/-- Every entry of a cone vertex has absolute value at most one. -/
private theorem cone5_coneVert_abs (k : Fin 6) (u : Fin 4) : |coneVert k u| ≤ 1 := by
  fin_cases k <;> fin_cases u <;> norm_num [coneVert, coneVertQ]

private theorem cone5_margin_KMat (r : Fin 4) (k : Fin 6) :
    cone5_margin (mulMat (coneVert k) (KMat r)) (1 / 200) := by
  have hm := marginCheck_all r
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hm
  have h := hm k
  simp only [marginCheck, decide_eq_true_eq] at h
  simp only [cone5_margin, mulMat, coneVert, KMat, Fin.sum_univ_four]
  simp only [mulMatQ, KQ] at h
  have lift_le (x y : ℚ) : x ≤ y ↔ (x : ℝ) ≤ (y : ℝ) := Rat.cast_le.symm
  simp only [lift_le] at h
  push_cast at h
  exact h

/-- Vertex images of the role matrices lie in the cone. -/
private theorem cone5_vertex {a b : ℝ} (hab : FixedBox a b) (r : Fin 4) (k : Fin 6) :
    InCone (mulMat (coneVert k) (tenCopyMat a b (roleIndex r))) := by
  refine cone5_of_close (cone5_margin_KMat r k) (δ := 4 * (1 / 10 ^ 6)) (fun j => ?_)
    (by norm_num)
  exact cone5_abs_mulMat_sub_le (coneVert k) (cone5_coneVert_abs k) _ _
    (fun u w => abs_tenCopyMat_sub_KMat_le hab r u w) j

/-- Convex-cone reduction: `InCone h` and vertex-cone images give the cone image of `h`. -/
private theorem cone5_of_vertices {h : Fin 4 → ℝ} (hh : InCone h) (H : Fin 4 → Fin 4 → ℝ)
    (hv : ∀ k : Fin 6, InCone (mulMat (coneVert k) H)) : InCone (mulMat h H) := by
  have c0 : 0 ≤ h 0 ∧ h 0 ≤ h 3 := hh.1 0
  have c1 : 0 ≤ h 1 ∧ h 1 ≤ h 3 := hh.1 1
  have c2 : 0 ≤ h 2 ∧ h 2 ≤ h 3 := hh.1 2
  have hle : h 3 ≤ LForm h := last_le_LForm hh
  have hnn : 0 ≤ LForm h := le_trans (le_trans c0.1 c0.2) hle
  by_cases hL : LForm h = 0
  · have hz : ∀ u : Fin 4, h u = 0 := by
      intro u
      have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      rcases hu with rfl | rfl | rfl | rfl <;> linarith
    have hm : mulMat h H = 0 := by
      funext v
      simp [mulMat, hz]
    rw [hm]
    exact cone5_zero
  · have hpos : 0 < LForm h := lt_of_le_of_ne hnn (Ne.symm hL)
    have hn : InCone ((LForm h)⁻¹ • h) := cone5_smul (inv_nonneg.2 hnn) hh
    have hLn : LForm ((LForm h)⁻¹ • h) = 1 := by
      rw [LForm_smul, inv_mul_cancel₀ hL]
    obtain ⟨α, hα0, _, hαh⟩ := exists_convex_coneVert hn hLn
    have hhu : ∀ u, h u = LForm h * ∑ k : Fin 6, α k * coneVert k u := by
      intro u
      have e := hαh u
      rw [Pi.smul_apply, smul_eq_mul] at e
      rw [← e, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
    have hrep : mulMat h H = ∑ k : Fin 6, (LForm h * α k) • mulMat (coneVert k) H := by
      funext v
      simp only [mulMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [hhu, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hrep]
    exact cone5_sum Finset.univ _ _ (fun k _ => mul_nonneg hpos.le (hα0 k)) (fun k _ => hv k)

/-- Every `h ∈ InCone` keeps the cone under the reference role matrices. -/
private theorem cone5_roleIndex {a b : ℝ} (hab : FixedBox a b) {h : Fin 4 → ℝ} (hh : InCone h)
    (r : Fin 4) : InCone (mulMat h (tenCopyMat a b (roleIndex r))) :=
  cone5_of_vertices hh _ (fun k => cone5_vertex hab r k)

/-- Each of the ten conditional matrices preserves the exterior cone. -/
theorem inCone_mulMat_tenCopyMat {a b : ℝ} (hab : FixedBox a b) {h : Fin 4 → ℝ}
    (hh : InCone h) (j : Fin 10) : InCone (mulMat h (tenCopyMat a b j)) := by
  fin_cases j
  · exact cone5_roleIndex hab hh 0
  · exact cone5_roleIndex hab hh 1
  · change InCone (mulMat h (tenCopyMat a b 2))
    rw [mulMat_rotated_copy (j₀ := 1) (j := 2) (by decide) (by decide) h]
    exact cone5_roleIndex hab (cone5_rot4 hh) 1
  · change InCone (mulMat h (tenCopyMat a b 3))
    rw [mulMat_rotated_copy (j₀ := 2) (j := 3) (by decide) (by decide) h,
      mulMat_rotated_copy (j₀ := 1) (j := 2) (by decide) (by decide) (fun i => h (rot4 i))]
    exact cone5_roleIndex hab (cone5_rot4 (cone5_rot4 hh)) 1
  · exact cone5_roleIndex hab hh 2
  · change InCone (mulMat h (tenCopyMat a b 5))
    rw [mulMat_rotated_copy (j₀ := 4) (j := 5) (by decide) (by decide) h]
    exact cone5_roleIndex hab (cone5_rot4 hh) 2
  · change InCone (mulMat h (tenCopyMat a b 6))
    rw [mulMat_rotated_copy (j₀ := 5) (j := 6) (by decide) (by decide) h,
      mulMat_rotated_copy (j₀ := 4) (j := 5) (by decide) (by decide) (fun i => h (rot4 i))]
    exact cone5_roleIndex hab (cone5_rot4 (cone5_rot4 hh)) 2
  · exact cone5_roleIndex hab hh 3
  · change InCone (mulMat h (tenCopyMat a b 8))
    rw [mulMat_rotated_copy (j₀ := 7) (j := 8) (by decide) (by decide) h]
    exact cone5_roleIndex hab (cone5_rot4 hh) 3
  · change InCone (mulMat h (tenCopyMat a b 9))
    rw [mulMat_rotated_copy (j₀ := 8) (j := 9) (by decide) (by decide) h,
      mulMat_rotated_copy (j₀ := 7) (j := 8) (by decide) (by decide) (fun i => h (rot4 i))]
    exact cone5_roleIndex hab (cone5_rot4 (cone5_rot4 hh)) 3

end Percolation.Influence.LowerBound
