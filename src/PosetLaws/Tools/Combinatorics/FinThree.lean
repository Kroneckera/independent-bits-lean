/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Three distinct elements of `Fin 3`

Three distinct elements of `Fin 3` are all its elements, so sums and products over `Fin 3` can be
written in the order of any three distinct elements, for instance `i`, `i + 1`, `i + 2`.
-/

@[expose] public section

namespace Fin

variable {i j k : Fin 3}

/-- Three distinct elements are all elements of `Fin 3`. -/
theorem univ_three_eq_of_ne (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
  decide +revert

/-- Every element of `Fin 3` is one of three distinct elements. -/
theorem eq_or_eq_or_eq_of_ne (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  decide +revert

/-- Every element of `Fin 3` belongs to three distinct elements. -/
theorem exists_ne_ne_ne (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide +revert

/-- A product over `Fin 3`, in the order of three distinct elements. -/
@[to_additive /-- A sum over `Fin 3`, in the order of three distinct elements. -/]
theorem prod_univ_three_of_ne {M : Type*} [CommMonoid M] (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : Fin 3 → M) : ∏ l, f l = f i * f j * f k := by
  rw [univ_three_eq_of_ne hij hik hjk, Finset.prod_insert (by simp [hij, hik]),
    Finset.prod_insert (by simp [hjk]), Finset.prod_singleton, mul_assoc]

/-! ### The cyclic order -/

/-- The elements `i`, `i + 1`, `i + 2` are distinct. -/
theorem three_rotate_ne (i : Fin 3) : i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by
  decide +revert

/-- Sums of two steps in the cyclic order of `Fin 3`. -/
theorem three_add_add (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  decide +revert

/-- A product over `Fin 3`, beginning at `i`. -/
@[to_additive /-- A sum over `Fin 3`, beginning at `i`. -/]
theorem prod_univ_three_rotate {M : Type*} [CommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    ∏ l, f l = f i * f (i + 1) * f (i + 2) :=
  let ⟨h01, h02, h12⟩ := three_rotate_ne i
  prod_univ_three_of_ne h01 h02 h12 f

end Fin
