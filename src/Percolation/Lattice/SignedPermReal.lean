/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.DecayNorm

/-!
# Signed permutations of real coordinate space

Outline: `GUIDE.md` §12.5. The action on sites extends to linear isometries of real coordinate
space for the sup norm. These isometries also preserve the Euclidean pairing.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-- The coordinatewise embedding of integer sites into real space. -/
def siteVec (x : Site d) : Fin d → ℝ := fun i => x i

/-- The real coordinate of a lattice site. -/
@[simp] theorem siteVec_apply (x : Site d) (i : Fin d) : siteVec x i = x i := rfl

/-- The real embedding preserves the sup norm. -/
@[simp] theorem norm_siteVec (x : Site d) : ‖siteVec x‖ = supNorm x := norm_intCast x

/-- The image of a sum of sites. -/
@[simp] theorem siteVec_add (x y : Site d) : siteVec (x + y) = siteVec x + siteVec y :=
  funext fun _ => Int.cast_add _ _

/-- The image of a difference of sites. -/
@[simp] theorem siteVec_sub (x y : Site d) : siteVec (x - y) = siteVec x - siteVec y :=
  funext fun _ => Int.cast_sub _ _

/-- The image of a reflected site. -/
@[simp] theorem siteVec_neg (x : Site d) : siteVec (-x) = -siteVec x :=
  funext fun _ => Int.cast_neg _

variable (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)

/-- Permuting coordinates and changing their signs preserves the sup norm. -/
theorem norm_signedPermReal (v : Fin d → ℝ) :
    ‖fun i => ((ε i : ℤ) : ℝ) * v (σ.symm i)‖ = ‖v‖ := by
  have hunit : ∀ i, ‖((ε i : ℤ) : ℝ)‖ = 1 := fun i => by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
    rw [norm_mul, hunit, one_mul]
    exact norm_le_pi_norm v _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have h := norm_le_pi_norm (fun i => ((ε i : ℤ) : ℝ) * v (σ.symm i)) (σ j)
    simp only [Equiv.symm_apply_apply] at h
    rw [norm_mul, hunit, one_mul] at h
    exact h

/-- Coordinate permutations followed by independent sign changes, as real linear isometries. -/
def signedPermLIE : (Fin d → ℝ) ≃ₗᵢ[ℝ] (Fin d → ℝ) where
  toFun v i := ((ε i : ℤ) : ℝ) * v (σ.symm i)
  invFun v i := ((ε (σ i) : ℤ) : ℝ) * v (σ i)
  left_inv v := funext fun i => by
    rcases Int.units_eq_one_or (ε (σ i)) with h | h <;> simp [h]
  right_inv v := funext fun i => by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  map_add' u v := funext fun i => by simp [mul_add]
  map_smul' r v := funext fun i => by simp [mul_left_comm]
  norm_map' := norm_signedPermReal σ ε

/-- The real action in coordinates. -/
theorem signedPermLIE_apply (v : Fin d → ℝ) (i : Fin d) :
    signedPermLIE σ ε v i = ((ε i : ℤ) : ℝ) * v (σ.symm i) := rfl

/-- The real action extends the action on lattice sites. -/
@[simp] theorem siteVec_signedPerm (x : Site d) :
    siteVec (signedPerm σ ε x) = signedPermLIE σ ε (siteVec x) := by
  funext i
  simp [siteVec, signedPermLIE_apply, signedPerm_apply]

/-- A signed permutation preserves the Euclidean pairing. -/
theorem signedPermLIE_dot (u v : Fin d → ℝ) :
    ∑ i, signedPermLIE σ ε u i * signedPermLIE σ ε v i = ∑ i, u i * v i := by
  have hsq : ∀ i, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun i => by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  calc ∑ i, signedPermLIE σ ε u i * signedPermLIE σ ε v i
      = ∑ i, u (σ.symm i) * v (σ.symm i) := Finset.sum_congr rfl fun i _ => by
        rw [signedPermLIE_apply, signedPermLIE_apply]
        linear_combination (u (σ.symm i) * v (σ.symm i)) * hsq i
    _ = ∑ i, u i * v i := Equiv.sum_comp σ.symm (fun i => u i * v i)

/-- A signed permutation preserves the sum of the squares of the coordinates. -/
theorem signedPermLIE_sum_sq (v : Fin d → ℝ) :
    ∑ i, (signedPermLIE σ ε v i) ^ 2 = ∑ i, v i ^ 2 := by
  simpa only [sq] using signedPermLIE_dot σ ε v v

/-- The decay norm is invariant under the real action. -/
@[simp] theorem decayNorm_signedPermLIE (p : unitInterval) (v : Fin d → ℝ) :
    decayNorm p (signedPermLIE σ ε v) = decayNorm p v := decayNorm_signedPerm p σ ε v

end Percolation.Lattice
