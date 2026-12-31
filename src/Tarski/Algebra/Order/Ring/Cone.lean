/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Algebra.Ring.Subsemiring.Support

/-!
# Ordered domains from positive cones

A subsemiring `S` of a ring `R` that is pointed (`S ∩ -S = 0`) and spanning (`S ∪ -S = R`) is the
set of nonnegative elements of a unique linear order on `R` making it an ordered ring:
`a ≤ b ↔ b - a ∈ S`. If `R` has no zero divisors (for example, a field), it is a strictly ordered
ring. This packages Mathlib's `LinearOrder.ofAddSubmonoid` and `IsOrderedRing.ofSubsemiring`.

## Main definitions

* `Subsemiring.toLinearOrder`: the linear order with positive cone `S`.
* `Subsemiring.isStrictOrderedRing_toLinearOrder`: it makes a domain `R` a strictly ordered ring.

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][bochnak98], §1.1 (orderings of a
  field and their positive cones).
-/

@[expose] public section

namespace Subsemiring

variable {R : Type*} [Ring R] (S : Subsemiring R) (h₁ : S.IsPointed) (h₂ : S.IsSpanning)

/-- The linear order on a ring whose set of nonnegative elements is the pointed spanning
subsemiring `S`: `a ≤ b ↔ b - a ∈ S`. -/
noncomputable abbrev toLinearOrder : LinearOrder R := by
  classical exact LinearOrder.ofAddSubmonoid h₁ h₂

theorem le_iff_toLinearOrder {a b : R} :
    (S.toLinearOrder h₁ h₂).le a b ↔ b - a ∈ S := Iff.rfl

theorem nonneg_iff_toLinearOrder {a : R} :
    (S.toLinearOrder h₁ h₂).le 0 a ↔ a ∈ S := by
  rw [le_iff_toLinearOrder, sub_zero]

/-- A ring without zero divisors ordered by a pointed spanning subsemiring is a strictly ordered
ring. -/
theorem isStrictOrderedRing_toLinearOrder [NoZeroDivisors R] [Nontrivial R] :
    letI := S.toLinearOrder h₁ h₂
    IsStrictOrderedRing R := by
  let _ := S.toLinearOrder h₁ h₂
  have : IsOrderedRing R := IsOrderedRing.ofSubsemiring h₁
  infer_instance

end Subsemiring
