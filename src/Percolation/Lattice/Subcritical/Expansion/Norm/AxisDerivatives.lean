/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Norm.Gradient

/-!
# The norm of a lattice kernel at the coordinate vectors

Outline: `GUIDE.md` §12.14a.

Values and derivatives of the norm `ξ` of a `KernelExpansion` at `eᵢ` and at `eᵢ - eⱼ`, `i ≠ j`. By
the symmetry of `ξ` they do not depend on the choice of the coordinates.

* `KernelExpansion.fderiv_norm_single_apply`: `Dξ(eᵢ) h = ξ(eᵢ) * h i`.
* `KernelExpansion.fderiv_norm_sub_single_left`, `KernelExpansion.fderiv_norm_sub_single_right`:
  `Dξ(eᵢ - eⱼ) eᵢ = ξ(eᵢ - eⱼ) / 2 = -Dξ(eᵢ - eⱼ) eⱼ`.
* `KernelExpansion.norm_single_lt_norm_sub_single`, `KernelExpansion.norm_sub_single_lt_two_mul`:
  `ξ(eᵢ) < ξ(eᵢ - eⱼ) < 2 * ξ(eᵢ)`.
* `KernelExpansion.norm_hessian_single_pos`, `KernelExpansion.norm_hessian_sub_single_pos`: the
  second derivatives `D²ξ(eᵢ)[eⱼ, eⱼ]` and `D²ξ(eᵢ - eⱼ)[eᵢ, eⱼ]` are positive.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ}

/-- A signed permutation maps a multiple of a unit vector to a multiple of a unit vector. -/
theorem signedPermLIE_single (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (i : Fin d) (c : ℝ) :
    signedPermLIE σ ε (Pi.single i c) = Pi.single (σ i) (((ε (σ i) : ℤ) : ℝ) * c) := by
  ext j
  rw [signedPermLIE_apply]
  by_cases hj : j = σ i
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h => hj (by rw [← h, Equiv.apply_symm_apply]),
      mul_zero]

/-- Any two pairs of distinct indices are related by a permutation. -/
private theorem exists_perm_apply_eq {i j k l : Fin d} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin d), σ i = k ∧ σ j = l := by
  refine ⟨(Equiv.swap i k).trans (Equiv.swap (Equiv.swap i k j) l), ?_, ?_⟩
  · have h1 : k ≠ Equiv.swap i k j := fun h =>
      hij ((Equiv.swap i k).injective (by rw [Equiv.swap_apply_left, ← h]))
    rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hkl]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Two distinct indices exist only for `d ≥ 2`. -/
private theorem two_le_of_ne {i j : Fin d} (hij : i ≠ j) : 2 ≤ d :=
  Fin.nontrivial_iff_two_le.1 ⟨i, j, hij⟩

/-- The difference of two distinct unit vectors is not zero. -/
theorem single_sub_single_ne_zero {i j : Fin d} (hij : i ≠ j) :
    (Pi.single i 1 - Pi.single j 1 : Fin d → ℝ) ≠ 0 := fun h => by
  have h1 := congrFun h i
  simp [hij] at h1

namespace KernelExpansion

variable {K : Site d → ℝ} (E : KernelExpansion d K) {i j k l : Fin d}

/-! ### Independence of the coordinates -/

/-- The norm of `eᵢ - eⱼ` does not depend on the pair `i ≠ j`. -/
theorem norm_sub_single_eq (hij : i ≠ j) (hkl : k ≠ l) :
    E.norm (Pi.single i 1 - Pi.single j 1) = E.norm (Pi.single k 1 - Pi.single l 1) := by
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_apply_eq hij hkl
  rw [← E.norm_signedPermLIE σ 1, map_sub, signedPermLIE_single, signedPermLIE_single]
  simp

/-- The curvature of the norm at `eᵢ` in the direction `eⱼ` does not depend on the pair `i ≠ j`. -/
theorem norm_hessian_single_eq (hij : i ≠ j) (hkl : k ≠ l) :
    iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single j 1, Pi.single j 1] =
      iteratedFDeriv ℝ 2 E.norm (Pi.single k 1) ![Pi.single l 1, Pi.single l 1] := by
  obtain ⟨σ, rfl, rfl⟩ := exists_perm_apply_eq hij hkl
  rw [← E.norm_hessian_signedPermLIE σ 1, signedPermLIE_single, signedPermLIE_single]
  simp

/-! ### The gradient -/

/-- The gradient of the norm at a unit vector: `Dξ(eᵢ) h = ξ(eᵢ) * h i`. -/
theorem fderiv_norm_single_apply (i : Fin d) (h : Fin d → ℝ) :
    fderiv ℝ E.norm (Pi.single i 1) h = E.norm (Pi.single i 1) * h i := by
  have hi : (Pi.single i (1 : ℝ) : Fin d → ℝ) ≠ 0 := by simp
  conv_lhs => rw [pi_eq_sum_univ' h, map_sum]
  rw [sum_eq_single i (fun j _ hj => ?_) (fun h => (h (mem_univ i)).elim), map_smul,
    E.fderiv_norm_self hi, smul_eq_mul, mul_comm]
  rw [map_smul, E.fderiv_norm_single_eq_zero (Pi.single_eq_of_ne hj 1), smul_zero]

/-- The derivatives of the norm at `eᵢ - eⱼ` in the directions `eᵢ` and `eⱼ` are opposite. -/
private theorem fderiv_norm_sub_single_neg (i j : Fin d) :
    fderiv ℝ E.norm (Pi.single i 1 - Pi.single j 1) (Pi.single j 1) =
      -fderiv ℝ E.norm (Pi.single i 1 - Pi.single j 1) (Pi.single i 1) := by
  have h1 := E.fderiv_norm_signedPermLIE (Equiv.swap i j) (fun _ => -1)
    (Pi.single i 1 - Pi.single j 1) (Pi.single i 1)
  have h2 : (Pi.single j (-1) - Pi.single i (-1) : Fin d → ℝ) = Pi.single i 1 - Pi.single j 1 := by
    rw [Pi.single_neg, Pi.single_neg]
    abel
  rw [map_sub, signedPermLIE_single, signedPermLIE_single, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one, h2] at h1
  rw [← h1, Pi.single_neg, map_neg, neg_neg]

/-- The derivative of the norm at `eᵢ - eⱼ` in the direction `eᵢ` is `ξ(eᵢ - eⱼ) / 2`. -/
theorem fderiv_norm_sub_single_left (hij : i ≠ j) :
    fderiv ℝ E.norm (Pi.single i 1 - Pi.single j 1) (Pi.single i 1) =
      E.norm (Pi.single i 1 - Pi.single j 1) / 2 := by
  have h1 := E.fderiv_norm_self (single_sub_single_ne_zero hij)
  rw [map_sub, E.fderiv_norm_sub_single_neg i j] at h1
  linarith

/-- The derivative of the norm at `eᵢ - eⱼ` in the direction `eⱼ` is `-ξ(eᵢ - eⱼ) / 2`. -/
theorem fderiv_norm_sub_single_right (hij : i ≠ j) :
    fderiv ℝ E.norm (Pi.single i 1 - Pi.single j 1) (Pi.single j 1) =
      -(E.norm (Pi.single i 1 - Pi.single j 1) / 2) := by
  rw [E.fderiv_norm_sub_single_neg i j, E.fderiv_norm_sub_single_left hij]

/-! ### Comparison of the values -/

/-- `ξ(eᵢ) < ξ(eᵢ - eⱼ)` for `i ≠ j`. -/
theorem norm_single_lt_norm_sub_single (hij : i ≠ j) :
    E.norm (Pi.single i 1) < E.norm (Pi.single i 1 - Pi.single j 1) := by
  set u : Fin d → ℝ := Pi.single i 1 - (2⁻¹ : ℝ) • Pi.single j 1 with hu
  have hui : u i = 1 := by simp [hu, hij]
  have huj : u j = -2⁻¹ := by simp [hu, hij.symm]
  have hu0 : u ≠ 0 := fun h => by simp [h] at hui
  have h1 := E.fderiv_norm_le_sub (v := Pi.single i 1) (by simp) (-((2⁻¹ : ℝ) • Pi.single j 1))
  have h2 := E.fderiv_norm_le_sub hu0 (-((2⁻¹ : ℝ) • Pi.single j 1))
  have h3 := (E.fderiv_norm_single_pos_iff (v := -u) (two_le_of_ne hij) (k := j)).2 (by simp [huj])
  have h4 : u + -((2⁻¹ : ℝ) • Pi.single j 1) = Pi.single i 1 - Pi.single j 1 := by
    rw [hu, sub_add, sub_neg_eq_add, ← add_smul]
    norm_num
  rw [E.fderiv_norm_neg, neg_apply] at h3
  rw [E.fderiv_norm_single_apply, ← sub_eq_add_neg, ← hu] at h1
  rw [h4, map_neg, map_smul, smul_eq_mul] at h2
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero, neg_zero,
    mul_zero] at h1
  linarith

/-- `ξ(eᵢ - eⱼ) < 2 * ξ(eᵢ)` for `i ≠ j`. -/
theorem norm_sub_single_lt_two_mul (hij : i ≠ j) :
    E.norm (Pi.single i 1 - Pi.single j 1) < 2 * E.norm (Pi.single i 1) := by
  have hv := single_sub_single_ne_zero hij
  have h1 : fderiv ℝ E.norm (Pi.single i 1 - Pi.single j 1) (Pi.single i 1) <
      E.norm (Pi.single i 1) := by
    refine ((le_abs_self _).trans (E.abs_fderiv_norm_le_norm hv _)).lt_of_ne fun h => ?_
    obtain ⟨c, -, hc⟩ := ((E.fderiv_norm_eq_norm_iff hv).1 h).exists_nonneg_left hv
    have hci := congrFun hc i
    have hcj := congrFun hc j
    simp [hij, hij.symm] at hci hcj
    linarith
  rw [E.fderiv_norm_sub_single_left hij] at h1
  linarith

/-! ### The Hessian -/

/-- The Hessian at `eᵢ` does not see the radial part: `D²ξ(eᵢ)[eᵢ + h, eᵢ + h] = D²ξ(eᵢ)[h, h]`. -/
theorem norm_hessian_single_add (i : Fin d) (h : Fin d → ℝ) :
    iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single i 1 + h, Pi.single i 1 + h] =
      iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![h, h] := by
  have h1 := E.norm_hessian_sub_smul_self (v := Pi.single i 1) (by simp) h (-1)
  rwa [neg_one_smul, sub_neg_eq_add, add_comm] at h1

/-- The curvature `D²ξ(eᵢ)[eⱼ, eⱼ]` is positive for `i ≠ j`. -/
theorem norm_hessian_single_pos (hij : i ≠ j) :
    0 < iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single j 1, Pi.single j 1] := by
  have hi : (Pi.single i (1 : ℝ) : Fin d → ℝ) ≠ 0 := by simp
  refine lt_of_lt_of_le (inv_pos.2 (mul_pos (mul_pos two_pos E.scale_pos) (norm_pos_iff.2 hi)))
    (E.norm_hessian_single_ge hi hij ?_)
  simp [hij.symm]

/-- The mixed second derivative `D²ξ(eᵢ - eⱼ)[eᵢ, eⱼ]` is positive for `i ≠ j`. -/
theorem norm_hessian_sub_single_pos (hij : i ≠ j) :
    0 < iteratedFDeriv ℝ 2 E.norm (Pi.single i 1 - Pi.single j 1)
      ![Pi.single i 1, Pi.single j 1] := by
  have hv := single_sub_single_ne_zero hij
  have h1 := E.norm_hessian_self_right hv (Pi.single i 1)
  have h2 : 0 < iteratedFDeriv ℝ 2 E.norm (Pi.single i 1 - Pi.single j 1)
      ![Pi.single i 1, Pi.single i 1] :=
    lt_of_lt_of_le (inv_pos.2 (mul_pos (mul_pos two_pos E.scale_pos) (norm_pos_iff.2 hv)))
      (E.norm_hessian_single_ge hv hij.symm (by simp [hij, hij.symm]))
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_sub] at h1 h2 ⊢
  linarith

end KernelExpansion

end Percolation.Lattice
