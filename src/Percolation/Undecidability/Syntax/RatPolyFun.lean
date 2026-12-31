/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Ring

/-!
# Rational polynomial functions

A rational polynomial in a specified set of coordinates can be represented in integer
syntax after multiplication by a positive integer. See `GUIDE.md` §10.
-/

@[expose] public section

open PosetLaws

namespace Percolation

variable {V : Type*} {s : Set V}

/-- Polynomial functions with rational coefficients in the coordinates belonging to `s`. -/
noncomputable def ratPolyFun (s : Set V) : Subalgebra ℚ ((V → ℝ) → ℝ) :=
  Algebra.adjoin ℚ ((fun (v : V) (x : V → ℝ) => x v) '' s)

/-- Each of the specified coordinates is a generator. -/
theorem coord_mem_ratPolyFun {v : V} (hv : v ∈ s) : (fun x : V → ℝ => x v) ∈ ratPolyFun s :=
  Algebra.subset_adjoin ⟨v, hv, rfl⟩

/-- Clear the denominators without adding variables or reversing the sign. -/
theorem exists_polyList_eval_eq {f : (V → ℝ) → ℝ} (hf : f ∈ ratPolyFun s) :
    ∃ (k : ℕ) (Q : PolyList V), 0 < k ∧ Q.UsesOnly s ∧ ∀ x, Q.eval x = k * f x := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨v, hv, rfl⟩ := hf
    exact ⟨1, .var v, one_pos, PolyList.usesOnly_var hv, fun x => by simp⟩
  | algebraMap r =>
    refine ⟨r.den, .const r.num, r.den_pos, PolyList.usesOnly_const _, fun x => ?_⟩
    change PolyList.eval _ x = (r.den : ℝ) * (algebraMap ℚ ((V → ℝ) → ℝ) r) x
    rw [Pi.algebraMap_apply, eq_ratCast, PolyList.eval_const]
    exact_mod_cast (Rat.den_mul_eq_num r).symm
  | add f g _ _ hf hg =>
    obtain ⟨k, Q, hk, hQ, h⟩ := hf
    obtain ⟨l, R, hl, hR, h'⟩ := hg
    refine ⟨k * l, PolyList.smul l Q ++ PolyList.smul k R, Nat.mul_pos hk hl,
      (hQ.smul _).append (hR.smul _), fun x => ?_⟩
    simp only [PolyList.eval_append, PolyList.eval_smul, h, h', Pi.add_apply]
    push_cast; ring
  | mul f g _ _ hf hg =>
    obtain ⟨k, Q, hk, hQ, h⟩ := hf
    obtain ⟨l, R, hl, hR, h'⟩ := hg
    refine ⟨k * l, Q.mul R, Nat.mul_pos hk hl, hQ.mul hR, fun x => ?_⟩
    simp only [PolyList.eval_mul, h, h', Pi.mul_apply]
    push_cast; ring

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ((V → ℝ) → ℝ)}

/-- A pointwise determinant of rational polynomials is a rational polynomial. -/
theorem det_mem_ratPolyFun (hM : ∀ i j, M i j ∈ ratPolyFun s) :
    (fun x => (Matrix.of fun i j => M i j x).det) ∈ ratPolyFun s := by
  have h : (fun x => (Matrix.of fun i j => M i j x).det) = M.det := by
    funext x
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply]
  rw [h, Matrix.det_apply]
  exact Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _
    (Subalgebra.prod_mem _ fun i _ => hM _ _) _

/-- Each cofactor is a rational polynomial in the original coordinates. -/
theorem adjugate_mem_ratPolyFun (hM : ∀ i j, M i j ∈ ratPolyFun s) (i j : n) :
    M.adjugate i j ∈ ratPolyFun s := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _
    (Subalgebra.prod_mem _ fun k _ => ?_) _
  by_cases h : σ k = j
  · subst h; rw [Matrix.updateRow_self]
    by_cases h' : k = i
    · subst h'; simp
    · simp [Pi.single_eq_of_ne h']
  · rw [Matrix.updateRow_ne h]; exact hM _ _

end Percolation
