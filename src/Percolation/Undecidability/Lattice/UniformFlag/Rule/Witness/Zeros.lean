/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Norm.AxisDerivatives
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.MixedRatio

/-!
# Coordinates and exact arithmetic witnesses

Outline: `GUIDE.md` §10.18. Along an axis, the Hessian with one transverse input reads a single
coordinate. A positive integer root extends to a tuple satisfying all three arithmetic checks,
with an arbitrarily large multiplier.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- Along an axial ray, the mixed derivative with an adjacent probe reads precisely
one coordinate. The scale factor is the reciprocal radius. -/
theorem witness_hessian_axis {d : ℕ} {K : Site d → ℝ} (E : KernelExpansion d K)
    {i j : Fin d} (hij : i ≠ j) {m : ℕ} (hm : 1 ≤ m) (X : Site d) :
    iteratedFDeriv ℝ 2 E.norm (siteVec (m • step i)) ![siteVec (step j), siteVec X] =
      (X j : ℝ) * iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single j 1, Pi.single j 1] /
        (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hstep : siteVec (step j) = Pi.single j (1 : ℝ) := by
    simpa using siteVec_unit_smul_step (1 : ℤˣ) j
  have hmstep : siteVec (m • step i) = (m : ℝ) • Pi.single i (1 : ℝ) := by
    ext k; simp [step_apply, Pi.single_apply]
  have hX : siteVec X = ∑ k : Fin d, (X k : ℝ) • Pi.single k (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hmstep, hstep, E.norm_hessian_smul hm', hX, bilinear_sum_smul_right,
    sum_eq_single_of_mem j (mem_univ j)]
  · rw [smul_apply, smul_eq_mul]; ring
  · intro k _ hk
    rw [smul_apply, smul_eq_mul, E.norm_hessian_single_eq_zero hk.symm
      (Pi.single_eq_of_ne hij.symm _), mul_zero, mul_zero]

/-- Extend a positive root to an exact zero of all three polynomials, with the first
`b + 1` entries at least the prescribed multiplier. -/
theorem witness_arith_zeros {d b g : ℕ} {P : PolyList ℕ}
    (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (hsol : P.HasPosRoot) {M : ℕ} :
    ∃ y : ℕ → ℕ,
      (∀ s ≤ b, M ≤ y s) ∧ y b = M ∧
      (intCheckPoly d b).eval (fun i => (y i : ℝ)) = 0 ∧
      (coprimeCheckPoly b).eval (fun i => (y i : ℝ)) = 0 ∧
      (clearedTargetPoly b g P).eval (fun i => (y i : ℝ)) = 0 := by
  obtain ⟨k0, hk0_pos, hk0_zero⟩ := hsol
  let m : ℕ → ℕ := fun i => 1 + (i + 1) * b.factorial * M
  let y0 : ℕ → ℕ := fun i =>
    if i < b then m i * k0 i
    else if i = b then M
    else ∑ j ∈ Finset.range b, k0 j
  let y : ℕ → ℕ := fun i =>
    if i < b + 2 then y0 i
    else ∑ j ∈ Finset.range (b + 2), (primorial (frameDenom d) ^ j) * y0 j ^ (intExp d b)
  have hy_lt : ∀ i < b, y i = m i * k0 i := fun i hi => by
    simp only [y, y0, show i < b + 2 by omega, hi, ↓reduceIte]
  have hy_b : y b = M := by
    simp only [y, y0, show b < b + 2 by omega, lt_irrefl, ↓reduceIte]
  have hy_b1 : y (b + 1) = ∑ j ∈ Finset.range b, k0 j := by
    simp only [y, y0, show b + 1 < b + 2 by omega, show ¬(b + 1 < b) by omega,
      show b + 1 ≠ b by omega, ↓reduceIte]
  have hy_b2 : y (b + 2) =
      ∑ j ∈ Finset.range (b + 2), (primorial (frameDenom d) ^ j) * y j ^ (intExp d b) := by
    simp only [y, lt_irrefl, ↓reduceIte]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (Finset.mem_range.1 hj)]
  have hmul : ∀ i < b, (y i : ℝ) = (multPoly b i).eval (fun j => (y j : ℝ)) * (k0 i : ℝ) := by
    intro i hi
    rw [eval_multPoly, hy_b, hy_lt i hi]
    simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  refine ⟨y, ?_, hy_b, ?_, ?_, ?_⟩
  · intro s hs
    rcases hs.lt_or_eq with hlt | rfl
    · rw [hy_lt s hlt]
      have hfac := Nat.mul_pos (Nat.succ_pos s) (Nat.factorial_pos b)
      exact ((Nat.le_mul_of_pos_left M hfac).trans (Nat.le_add_left _ _)).trans
        (Nat.le_mul_of_pos_right _ (hk0_pos s))
    · rw [hy_b]
  · rw [eval_intCheckPoly, hy_b2, Nat.cast_sum, sub_eq_zero]
    exact sum_congr rfl fun _ _ => by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  · rw [eval_coprimeCheckPoly, hy_b1, Nat.cast_sum, sum_mul, sub_eq_zero]
    exact sum_congr rfl fun i hi => (eval_clearedVar_of_mul hmul (mem_range.mp hi)).symm
  · rw [eval_clearedTargetPoly_of_mul hP hgP hmul, PolyList.eval_natCast P k0,
      hk0_zero, Int.cast_zero, mul_zero]

end Percolation.Lattice.UniformFlag
