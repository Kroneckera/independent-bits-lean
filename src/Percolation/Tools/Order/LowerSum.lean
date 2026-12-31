/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Percolation.Tools.Probability.FiniteLaw

/-!
# Linear lower sums on a finite partial order

Summing over principal lower sets defines the zeta transform. Its kernel is trivial by
well-founded induction. See `GUIDE.md` §1.
-/

@[expose] public section

open Matrix

namespace Percolation

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Summation over the principal lower set of `x`. -/
noncomputable def lowerSum (x : P) : (P → ℝ) →ₗ[ℝ] ℝ where
  toFun f := lawProb f (Set.Iic x)
  map_add' f g := lawProb_add f g _
  map_smul' c f := lawProb_smul c f _

/-- Evaluation of a lower sum. -/
theorem lowerSum_apply (x : P) (f : P → ℝ) : lowerSum x f = lawProb f (Set.Iic x) := rfl

/-- At the top element a lower sum is the total mass. -/
@[simp] theorem lowerSum_top [OrderTop P] (f : P → ℝ) : lowerSum ⊤ f = ∑ x, f x := by
  simp [lowerSum_apply]

/-- Lower sums in finite-sum notation. -/
theorem lowerSum_eq_sum [DecidableLE P] (x : P) (f : P → ℝ) :
    lowerSum x f = ∑ y with y ≤ x, f y := by
  rw [lowerSum_apply, lawProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ≤ x <;> simp [hy]

/-- Uniqueness in Möbius inversion. -/
theorem eq_zero_of_forall_lowerSum_eq_zero {f : P → ℝ} (h : ∀ x, lowerSum x f = 0) : f = 0 := by
  classical
  funext x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    have hx := h x
    rw [lowerSum_eq_sum, Finset.sum_eq_single_of_mem x (by simp) fun y hy hne =>
      ih y (lt_of_le_of_ne (Finset.mem_filter.1 hy).2 hne)] at hx
    exact hx

/-- The transform by lower sums is injective. -/
theorem lowerSum_injective : Function.Injective (fun f : P → ℝ => fun x => lowerSum x f) := by
  intro f g h
  exact sub_eq_zero.mp (eq_zero_of_forall_lowerSum_eq_zero fun x => by
    rw [map_sub, sub_eq_zero]; exact congrFun h x)

open scoped Classical in
/-- The zeta matrix has rows indexed by upper endpoints. -/
noncomputable def zetaMat (P : Type*) [PartialOrder P] : Matrix P P ℝ :=
  Matrix.of fun x y => if y ≤ x then 1 else 0

/-- Multiplying by the zeta matrix forms all lower sums. -/
theorem zetaMat_mulVec (f : P → ℝ) : zetaMat P *ᵥ f = fun x => lowerSum x f := by
  classical
  funext x
  rw [lowerSum_eq_sum, Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ≤ x <;> simp [zetaMat, hy]

/-- Nonsingularity of the zeta matrix of any finite partial order. -/
theorem det_zetaMat_ne_zero [DecidableEq P] : (zetaMat P).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  rw [zetaMat_mulVec] at h0
  exact hv (eq_zero_of_forall_lowerSum_eq_zero (congrFun h0))

end Percolation
