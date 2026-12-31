/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.DecayRate
public import Percolation.Lattice.SupportingTilt
public import Percolation.Tools.Analysis.SeminormExtension

/-!
# The norm of exponential decay, and supporting tilts

Outline: `GUIDE.md` §12.5.

The rate `ξ_p(x)` of exponential decay of the two-point function (`Lattice.decayRate`) is
subadditive in `x ∈ ℤ^d` and homogeneous for integer multiples, so it extends to a unique seminorm
`N` on `ℝ^d`. Below the critical bias the inverse correlation length `λ` is positive, and `N` is a
norm.

* `Lattice.decayNorm p`: the seminorm `N` on `ℝ^d` with `N x = ξ_p(x)` at the sites `x`
  (`Lattice.decayNorm_intCast`).
* `Lattice.decayNorm_signedPerm`: `N` is invariant under permutations and reflections of the
  coordinates.
* `Lattice.invCorrLength_mul_norm_le_decayNorm`, `Lattice.decayNorm_le_mul_sum_abs`,
  `Lattice.decayNorm_le_mul_norm`: `λ ‖y‖ ≤ N y ≤ λ ∑ i, |y i| ≤ d λ ‖y‖` for the sup norm `‖y‖`.
* `Lattice.exists_isSupportingTilt`: every site `x` has a **supporting tilt**
  (`Lattice.IsSupportingTilt`), that is, a vector `t` with `t ⬝ y ≤ ξ_p(y)` for all sites `y` and
  `t ⬝ x = ξ_p(x)`. If `x ≠ 0`, then `λ / d ≤ ‖t‖ ≤ λ`
  (`Lattice.IsSupportingTilt.invCorrLength_le_mul_norm`, `Lattice.IsSupportingTilt.norm_le`).
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### The norm -/

/-- The sup norm of a site is its norm in `ℝ^d`. -/
theorem norm_intCast (x : Site d) : ‖fun i => (x i : ℝ)‖ = supNorm x := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_) ?_
  · rw [Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact Nat.cast_le.2 (natAbs_le_supNorm x i)
  · rcases d.eq_zero_or_pos with rfl | hd
    · simp [supNorm]
    · obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm hd x
      rw [← hi, Nat.cast_natAbs, Int.cast_abs]
      exact norm_le_pi_norm (fun i => (x i : ℝ)) i

/-- The `ℓ¹` norm of a site as a sum in `ℝ`. -/
theorem sum_abs_intCast (x : Site d) : ∑ i, |(x i : ℝ)| = oneNorm x := by
  simp [oneNorm, Nat.cast_natAbs]

/-- The seminorm on `ℝ^d` whose value at a site `x` is the rate `ξ_p(x)` of exponential decay of the
two-point function. It is a norm when the inverse correlation length is positive. -/
noncomputable def decayNorm (p : unitInterval) : Seminorm ℝ (Fin d → ℝ) :=
  .ofInt (.of (decayRate p) (decayRate_add_le p) fun m x => by
    rw [decayRate_zsmul, Int.norm_eq_abs])

variable (p : unitInterval)

/-- The value of the norm `decayNorm p` at a site is the rate of decay in its direction. -/
@[simp]
theorem decayNorm_intCast (x : Site d) : decayNorm p (fun i => (x i : ℝ)) = decayRate p x :=
  Seminorm.ofInt_intCast _ x

/-- The norm `decayNorm p` of a unit vector is the inverse correlation length. -/
@[simp]
theorem decayNorm_single (i : Fin d) : decayNorm p (Pi.single i 1) = invCorrLength d p := by
  rw [← decayRate_step p i, ← decayNorm_intCast]
  congr 1
  ext j
  simp [step_apply, Pi.single_apply]

/-- The norm `decayNorm p` is invariant under permutations and reflections of the coordinates. -/
theorem decayNorm_signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (y : Fin d → ℝ) :
    decayNorm p (fun i => ((ε i : ℤ) : ℝ) * y (σ.symm i)) = decayNorm p y := by
  let L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ :=
    LinearMap.pi fun i => ((ε i : ℤ) : ℝ) • LinearMap.proj (σ.symm i)
  have h : (decayNorm p).comp L = decayNorm p := Seminorm.ext_intCast fun x => by
    rw [Seminorm.comp_apply, decayNorm_intCast, ← decayRate_signedPerm p σ ε x,
      ← decayNorm_intCast]
    congr 1
    ext i
    simp [L]
  exact DFunLike.congr_fun h y

/-- The norm `decayNorm p` is at most the inverse correlation length times the `ℓ¹` norm. -/
theorem decayNorm_le_mul_sum_abs (y : Fin d → ℝ) :
    decayNorm p y ≤ invCorrLength d p * ∑ i, |y i| := by
  simpa only [decayNorm_single, ← Finset.sum_mul, mul_comm] using (decayNorm p).le_sum_abs_mul y

/-- The norm `decayNorm p` is at most `d` times the inverse correlation length times the sup
norm. -/
theorem decayNorm_le_mul_norm (y : Fin d → ℝ) :
    decayNorm p y ≤ d * invCorrLength d p * ‖y‖ := by
  have h : ∑ i, |y i| ≤ d * ‖y‖ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |y i|) ‖y‖
      fun i _ => norm_le_pi_norm y i
  calc decayNorm p y ≤ invCorrLength d p * ∑ i, |y i| := decayNorm_le_mul_sum_abs p y
    _ ≤ invCorrLength d p * (d * ‖y‖) :=
        mul_le_mul_of_nonneg_left h (invCorrLength_nonneg d p)
    _ = d * invCorrLength d p * ‖y‖ := by ring

/-- A coordinate is bounded by the norm `decayNorm p`: averaging over the reflections of the other
coordinates does not increase the norm. -/
theorem invCorrLength_mul_abs_apply_le_decayNorm (y : Fin d → ℝ) (i : Fin d) :
    invCorrLength d p * |y i| ≤ decayNorm p y := by
  -- the reflection of all coordinates except `i`
  let ε : Fin d → ℤˣ := fun j => if j = i then 1 else -1
  have h : (2 * y i) • Pi.single i (1 : ℝ) =
      y + fun j => ((ε j : ℤ) : ℝ) * y ((Equiv.refl _).symm j) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [ε, two_mul]
    · simp [ε, hj]
  have key := map_add_le_add (decayNorm p) y fun j => ((ε j : ℤ) : ℝ) * y ((Equiv.refl _).symm j)
  rw [← h, map_smul_eq_mul, decayNorm_signedPerm, decayNorm_single, Real.norm_eq_abs, abs_mul,
    abs_two] at key
  linarith

/-- The norm `decayNorm p` is at least the inverse correlation length times the sup norm. -/
theorem invCorrLength_mul_norm_le_decayNorm (y : Fin d → ℝ) :
    invCorrLength d p * ‖y‖ ≤ decayNorm p y := by
  rcases (invCorrLength_nonneg d p).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact apply_nonneg _ _
  · rw [← le_div_iff₀' h]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (apply_nonneg _ _) h.le)).2 fun i => ?_
    rw [le_div_iff₀' h]
    exact invCorrLength_mul_abs_apply_le_decayNorm p y i

variable {p} in
/-- If the inverse correlation length is positive, then `decayNorm p` is a norm. -/
theorem decayNorm_pos (h : 0 < invCorrLength d p) {y : Fin d → ℝ} (hy : y ≠ 0) :
    0 < decayNorm p y :=
  (mul_pos h (norm_pos_iff.2 hy)).trans_le (invCorrLength_mul_norm_le_decayNorm p y)

/-! ### Supporting tilts -/

/-- Every site has a supporting tilt. -/
theorem exists_isSupportingTilt (x : Site d) : ∃ t, IsSupportingTilt p x t := by
  obtain ⟨t, ht, hx⟩ := (decayNorm p).exists_dotProduct_le_and_eq fun i => (x i : ℝ)
  exact ⟨t, fun y => ((le_abs_self _).trans (ht _)).trans_eq (decayNorm_intCast p y),
    hx.trans (decayNorm_intCast p x)⟩

namespace IsSupportingTilt

variable {p} {x : Site d} {t : Fin d → ℝ} (h : IsSupportingTilt p x t)
include h

/-- The linear form of a supporting tilt is at most the decay rate in absolute value. -/
theorem abs_sum_le_decayRate (y : Site d) : |∑ i, t i * y i| ≤ decayRate p y := by
  refine abs_le'.2 ⟨h.le_decayRate y, ?_⟩
  simpa only [decayRate_neg, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib] using
    h.le_decayRate (-y)

/-- The linear form of a supporting tilt is at most the norm `decayNorm p` on `ℝ^d`. -/
theorem abs_sum_le_decayNorm (y : Fin d → ℝ) : |∑ i, t i * y i| ≤ decayNorm p y := by
  let q : Seminorm ℝ (Fin d → ℝ) := (normSeminorm ℝ ℝ).comp (dotProductBilin ℝ ℝ t)
  have hq : q ≤ decayNorm p := Seminorm.le_of_intCast_le fun z =>
    (h.abs_sum_le_decayRate z).trans_eq (decayNorm_intCast p z).symm
  exact hq y

/-- The coordinates of a supporting tilt are at most the inverse correlation length. -/
theorem abs_apply_le (i : Fin d) : |t i| ≤ invCorrLength d p := by
  simpa [Pi.single_apply] using h.abs_sum_le_decayNorm (Pi.single i 1)

/-- The sup norm of a supporting tilt is at most the inverse correlation length. -/
theorem norm_le : ‖t‖ ≤ invCorrLength d p :=
  (pi_norm_le_iff_of_nonneg (invCorrLength_nonneg d p)).2 h.abs_apply_le

/-- The sup norm of a supporting tilt at a site `x ≠ 0` is at least the inverse correlation length
divided by `d`. -/
theorem invCorrLength_le_mul_norm (hx : x ≠ 0) : invCorrLength d p ≤ d * ‖t‖ := by
  have hx' : (0 : ℝ) < supNorm x :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt supNorm_eq_zero.1 hx))
  refine le_of_mul_le_mul_right ?_ hx'
  calc invCorrLength d p * supNorm x ≤ ∑ i, t i * x i :=
        (invCorrLength_mul_supNorm_le p x).trans_eq h.eq_decayRate.symm
    _ ≤ ∑ i, ‖t‖ * |(x i : ℝ)| := Finset.sum_le_sum fun i _ => (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t i) (abs_nonneg _)
    _ = ‖t‖ * oneNorm x := by rw [← Finset.mul_sum, sum_abs_intCast]
    _ ≤ ‖t‖ * (d * supNorm x : ℕ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 (oneNorm_le_mul_supNorm x)) (norm_nonneg t)
    _ = d * ‖t‖ * supNorm x := by rw [Nat.cast_mul]; ring

/-- The two-point function tilted by a supporting tilt is at most `1`. -/
theorem exp_sum_mul_twoPoint_le_one (y : Site d) :
    Real.exp (∑ i, t i * y i) * twoPoint p 0 y ≤ 1 := by
  calc _ ≤ Real.exp (decayRate p y) * Real.exp (-decayRate p y) :=
        mul_le_mul (Real.exp_le_exp.2 (h.le_decayRate y)) (twoPoint_le_exp_neg_decayRate p y)
          (twoPoint_nonneg p 0 y) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The opposite vector is a supporting tilt at the opposite site. -/
theorem neg : IsSupportingTilt p (-x) (-t) where
  le_decayRate y := by
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] using
      (neg_le_abs _).trans (h.abs_sum_le_decayRate y)
  eq_decayRate := by simpa [decayRate_neg] using h.eq_decayRate

/-- Permutations and reflections of the coordinates carry supporting tilts to supporting tilts. -/
theorem signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) :
    IsSupportingTilt p (signedPerm σ ε x) fun i => ((ε i : ℤ) : ℝ) * t (σ.symm i) := by
  have key : ∀ y : Site d, ∑ i, ((ε i : ℤ) : ℝ) * t (σ.symm i) * (Lattice.signedPerm σ ε y i : ℤ) =
      ∑ i, t i * y i := fun y => by
    rw [← Equiv.sum_comp σ.symm fun i => t i * (y i : ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [signedPerm_apply, hi]
  refine ⟨fun y => ?_, by rw [key, h.eq_decayRate, decayRate_signedPerm]⟩
  obtain ⟨z, rfl⟩ := (Lattice.signedPerm σ ε).surjective y
  rw [key, decayRate_signedPerm]
  exact h.le_decayRate z

end IsSupportingTilt

end Percolation.Lattice
