/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.ConeInvariance

/-!
# Bounds for individual copies of a test

Rotating the four representative matrices gives bounds for all ten branches.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open RecTree

/-- Rotating the copy index transfers a rotated matrix to the row argument of `mulMat`. -/
theorem mulMat_rot {H G : Fin 4 → Fin 4 → ℝ} (hG : ∀ u v, G (rot4 u) v = H u v)
    (x : Fin 4 → ℝ) : mulMat x G = mulMat (fun i => x (rot4 i)) H := by
  funext v
  simp only [mulMat]
  rw [← Equiv.sum_comp rot4 (fun u => x u * G u v)]
  exact Finset.sum_congr rfl fun u _ => by simp only [hG]

/-- `LForm` is invariant under the rotation `rot4`. -/
private theorem f6_LForm_rot4 (h : Fin 4 → ℝ) : LForm (fun i => h (rot4 i)) = LForm h := by
  simp only [LForm, mean3, sum3_r0, sum3_r1, sum3_r2, sum3_r3]
  ring

/-- `LForm` of a weighted finite sum. -/
private theorem f6_LForm_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f : ι → Fin 4 → ℝ) : LForm (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i * LForm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LForm, mean3]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LForm_add, LForm_smul, ih]

/-- `hNorm` of a weighted finite sum with nonnegative weights. -/
private theorem f6_hNorm_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f : ι → Fin 4 → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    hNorm (∑ i ∈ s, w i • f i) ≤ ∑ i ∈ s, w i * hNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hNorm, GForm, hInner, LForm, mean3, angPart]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hNorm_add_le (w a • f a) (∑ i ∈ s, w i • f i)
    have h2 : hNorm (w a • f a) = w a * hNorm (f a) := by
      rw [hNorm_smul, abs_of_nonneg (hw a (Finset.mem_insert_self a s))]
    have h3 := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    linarith

/-- Vertex bounds propagate to every `h ∈ InCone`, with the `LForm` factor of `h`. -/
private theorem f6_convex {h : Fin 4 → ℝ} (hh : InCone h) (H : Fin 4 → Fin 4 → ℝ) {c c' : ℝ}
    (hv : ∀ k : Fin 6, c ≤ LForm (mulMat (coneVert k) H))
    (hn : ∀ k : Fin 6, hNorm (mulMat (coneVert k) H) ≤ c') :
    c * LForm h ≤ LForm (mulMat h H) ∧ hNorm (mulMat h H) ≤ c' * LForm h := by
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
    have hL0 : LForm (0 : Fin 4 → ℝ) = 0 := by simp [LForm, mean3]
    have hN0 : hNorm (0 : Fin 4 → ℝ) = 0 := by
      simp [hNorm, GForm, hInner, LForm, mean3, angPart]
    rw [hm]
    constructor
    · rw [hL0, hL]
      simp
    · rw [hN0, hL]
      simp
  · have hpos : 0 < LForm h := lt_of_le_of_ne hnn (Ne.symm hL)
    have hn' : InCone ((LForm h)⁻¹ • h) := cone5_smul (inv_nonneg.2 hnn) hh
    have hLn : LForm ((LForm h)⁻¹ • h) = 1 := by
      rw [LForm_smul, inv_mul_cancel₀ hL]
    obtain ⟨α, hα0, hα1, hαh⟩ := exists_convex_coneVert hn' hLn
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
    have hsum1 : ∑ k : Fin 6, (LForm h * α k) = LForm h := by
      rw [← Finset.mul_sum, hα1, mul_one]
    constructor
    · rw [hrep, f6_LForm_sum]
      have h1 : ∑ k : Fin 6, (LForm h * α k) * c ≤
          ∑ k : Fin 6, (LForm h * α k) * LForm (mulMat (coneVert k) H) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv k) (mul_nonneg hpos.le (hα0 k))
      have h2 : ∑ k : Fin 6, (LForm h * α k) * c = c * LForm h := by
        rw [← Finset.sum_mul, hsum1]
        ring
      linarith
    · rw [hrep]
      have h1 : hNorm (∑ k : Fin 6, (LForm h * α k) • mulMat (coneVert k) H) ≤
          ∑ k : Fin 6, (LForm h * α k) * hNorm (mulMat (coneVert k) H) :=
        f6_hNorm_sum Finset.univ _ _ (fun k _ => mul_nonneg hpos.le (hα0 k))
      have h2 : ∑ k : Fin 6, (LForm h * α k) * hNorm (mulMat (coneVert k) H) ≤
          ∑ k : Fin 6, (LForm h * α k) * c' :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hn k) (mul_nonneg hpos.le (hα0 k))
      have h3 : ∑ k : Fin 6, (LForm h * α k) * c' = c' * LForm h := by
        rw [← Finset.sum_mul, hsum1]
        ring
      linarith

/-- The bound `c · LForm x ≤ LForm (x · H)` and `|x · H| ≤ c' · LForm x` for all `x ∈ InCone`. -/
def BranchBound (H : Fin 4 → Fin 4 → ℝ) (c c' : ℝ) : Prop :=
  ∀ x : Fin 4 → ℝ, InCone x → c * LForm x ≤ LForm (mulMat x H) ∧ hNorm (mulMat x H) ≤ c' * LForm x

/-- The bounds transfer to any matrix `G` that is a `rot4`-rotation of `H`. -/
private theorem f6_transfer_Bdm {H G : Fin 4 → Fin 4 → ℝ} (hG : ∀ u v, G (rot4 u) v = H u v)
    {c c' : ℝ} (hH : BranchBound H c c') : BranchBound G c c' := by
  intro x hx
  rw [mulMat_rot hG x]
  have h := hH (fun i => x (rot4 i)) (cone5_rot4 hx)
  rw [f6_LForm_rot4] at h
  exact h

/-- The representative copies satisfy the bounds of their role. -/
private theorem f6_rep_Bdm {a b : ℝ} (hab : FixedBox a b) (r : Fin 4) :
    BranchBound (tenCopyMat a b (roleIndex r)) (3 / 100) (AQ r : ℝ) :=
  fun _ hx => f6_convex hx _ (fun k => ((fixedBox_role_bounds hab r).1 k).1)
    (fun k => ((fixedBox_role_bounds hab r).1 k).2)

/-- The role of each copy index: `0 ↦ 0`, `1,2,3 ↦ 1`, `4,5,6 ↦ 2`, `7,8,9 ↦ 3`. -/
def copyRole : Fin 10 → Fin 4 := ![0, 1, 1, 1, 2, 2, 2, 3, 3, 3]

/-- Rotation relations between the copies of one orbit (`rot10 j = j'`). -/
theorem tenCopyMat_rot_2 (a b : ℝ) :
    ∀ u v, tenCopyMat a b 2 (rot4 u) v = tenCopyMat a b 1 u v := by
  intro u v
  have e : rot10 1 = 2 := by decide
  have h := tenCopyMat_rot_ne_zero a b (j := 1) (by decide) u v
  rw [e] at h
  exact h

/-- Rotation transfers the matrix of copy `3` to that of copy `2`. -/
theorem tenCopyMat_rot_3 (a b : ℝ) :
    ∀ u v, tenCopyMat a b 3 (rot4 u) v = tenCopyMat a b 2 u v := by
  intro u v
  have e : rot10 2 = 3 := by decide
  have h := tenCopyMat_rot_ne_zero a b (j := 2) (by decide) u v
  rw [e] at h
  exact h

/-- Rotation transfers the matrix of copy `5` to that of copy `4`. -/
theorem tenCopyMat_rot_5 (a b : ℝ) :
    ∀ u v, tenCopyMat a b 5 (rot4 u) v = tenCopyMat a b 4 u v := by
  intro u v
  have e : rot10 4 = 5 := by decide
  have h := tenCopyMat_rot_ne_zero a b (j := 4) (by decide) u v
  rw [e] at h
  exact h

/-- Rotation transfers the matrix of copy `6` to that of copy `5`. -/
theorem tenCopyMat_rot_6 (a b : ℝ) :
    ∀ u v, tenCopyMat a b 6 (rot4 u) v = tenCopyMat a b 5 u v := by
  intro u v
  have e : rot10 5 = 6 := by decide
  have h := tenCopyMat_rot_ne_zero a b (j := 5) (by decide) u v
  rw [e] at h
  exact h

/-- Rotation transfers the matrix of copy `8` to that of copy `7`. -/
theorem tenCopyMat_rot_8 (a b : ℝ) :
    ∀ u v, tenCopyMat a b 8 (rot4 u) v = tenCopyMat a b 7 u v := by
  intro u v
  have e : rot10 7 = 8 := by decide
  have h := tenCopyMat_rot_ne_zero a b (j := 7) (by decide) u v
  rw [e] at h
  exact h

/-- Rotation transfers the matrix of copy `9` to that of copy `8`. -/
theorem tenCopyMat_rot_9 (a b : ℝ) :
    ∀ u v, tenCopyMat a b 9 (rot4 u) v = tenCopyMat a b 8 u v := by
  intro u v
  have e : rot10 8 = 9 := by decide
  have h := tenCopyMat_rot_ne_zero a b (j := 8) (by decide) u v
  rw [e] at h
  exact h

/-- Every copy satisfies the bounds of its role, on the whole cone. -/
theorem branch_bounds {a b : ℝ} (hab : FixedBox a b) (j : Fin 10) :
    BranchBound (tenCopyMat a b j) (3 / 100) (AQ (copyRole j) : ℝ) := by
  have B1 := f6_rep_Bdm hab 1
  have B2 := f6_transfer_Bdm (tenCopyMat_rot_2 a b) B1
  have B4 := f6_rep_Bdm hab 2
  have B5 := f6_transfer_Bdm (tenCopyMat_rot_5 a b) B4
  have B7 := f6_rep_Bdm hab 3
  have B8 := f6_transfer_Bdm (tenCopyMat_rot_8 a b) B7
  fin_cases j
  · exact f6_rep_Bdm hab 0
  · exact B1
  · exact B2
  · exact f6_transfer_Bdm (tenCopyMat_rot_3 a b) B2
  · exact B4
  · exact B5
  · exact f6_transfer_Bdm (tenCopyMat_rot_6 a b) B5
  · exact B7
  · exact B8
  · exact f6_transfer_Bdm (tenCopyMat_rot_9 a b) B8

end Percolation.Influence.LowerBound
