/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Elements of a simple algebraic extension

For `β` algebraic over a field `K`, every element of `K(β)` is a polynomial in `β`
(`IntermediateField.exists_eq_aeval_of_mem_adjoin_simple`). If moreover `β ^ 2 = c ∈ K`, every
element of `K(β)` is `a + b β` with `a, b ∈ K`
(`IntermediateField.exists_eq_add_mul_of_mem_adjoin`).

## References

* S. Lang, *Algebra*, V §1 (simple algebraic extensions).
-/

@[expose] public section

open Polynomial

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For `β` algebraic over `K`, every element of `K(β)` is a polynomial in `β`. -/
theorem exists_eq_aeval_of_mem_adjoin_simple {β : L} (hβ : IsAlgebraic K β) {z : L}
    (hz : z ∈ adjoin K {β}) : ∃ r : K[X], z = aeval β r := by
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hβ,
    Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hz
  obtain ⟨r, hr⟩ := hz
  exact ⟨r, hr.symm⟩

/-- If `i ^ 2 ∈ K` in an extension `L` of a field `K`, every element of `K(i)` is of the form
`a + b * i` with `a b : K`. -/
theorem exists_eq_add_mul_of_mem_adjoin {i : L} {c : K} (hi : i ^ 2 = algebraMap K L c) {z : L}
    (hz : z ∈ adjoin K {i}) : ∃ a b : K, z = algebraMap K L a + algebraMap K L b * i := by
  have hint : IsIntegral K i :=
    ⟨X ^ 2 - C c, monic_X_pow_sub_C _ two_ne_zero, by simp [hi]⟩
  have hz' : z ∈ Algebra.adjoin K {i} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hz
  clear hz
  induction hz' using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, b, rfl⟩ := ihx
    obtain ⟨a', b', rfl⟩ := ihy
    exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, b, rfl⟩ := ihx
    obtain ⟨a', b', rfl⟩ := ihy
    refine ⟨a * a' + b * b' * c, a * b' + b * a', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap K L b * algebraMap K L b') * hi

end IntermediateField
