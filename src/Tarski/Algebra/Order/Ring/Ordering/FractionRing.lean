/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Tarski.Algebra.Order.Ring.Cone

/-!
# The ordered residue field of an ordering

Let `P` be an ordering of a commutative ring `A` (a prime cone: a subsemiring containing the
squares, with `P ∪ -P = A` and prime support `supp P = P ∩ -P`). Its residue field
`k(P) = Frac(A / supp P)` carries the ordering whose positive cone is
`{φ a / φ b | a b ∈ P}`, where `φ : A → k(P)` is the canonical map, and `P` is the preimage of
that cone: `0 ≤ φ a ↔ a ∈ P`. So every ordering of `A` is the preimage of the nonnegative elements
under a ring homomorphism into an ordered field.

The cone is defined, and its properties proved, for any ring homomorphism `φ : A → k` into a field
whose kernel is `supp P` and whose image generates `k` as a field of fractions.

## Main statements

* `Subsemiring.IsOrdering.mem_of_mul_mul_self_mem`: `a b² ∈ P` and `b ∉ supp P` give `a ∈ P`.
* `Tarski.residueCone`: the cone `{φ a / φ b | a b ∈ P}`.
* `Subsemiring.IsOrdering.exists_ringHom_nonneg_iff`: an ordered field `k` and `φ : A →+* k`
  with `0 ≤ φ a ↔ a ∈ P`.

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][bochnak98], Proposition 4.3.4 and
  Lemma 4.3.5.
-/

@[expose] public section

namespace Subsemiring.IsOrdering

variable {A : Type*} [CommRing A] {P : Subsemiring A}

/-- For an ordering `P`, if `b ∉ supp P` and `a b² ∈ P`, then `a ∈ P`. -/
theorem mem_of_mul_mul_self_mem (hP : P.IsOrdering) {a b : A} (hb : b ∉ P.support)
    (h : a * (b * b) ∈ P) : a ∈ P := by
  by_contra ha
  have hna : -a ∈ P := (isSpanning_def.mp hP.isSpanning a).resolve_left ha
  have hI := hP.isPrime_supportIdeal
  have hs : a * (b * b) ∈ P.supportIdeal hP.isSpanning := by
    rw [mem_supportIdeal, mem_support, ← neg_mul]
    exact ⟨h, mul_mem hna (hP.isPreordering.mul_self_mem b)⟩
  rcases hI.mem_or_mem hs with h' | h'
  · exact ha (mem_support.mp h').1
  · exact hb ((hI.mem_or_mem h').elim id id)

end Subsemiring.IsOrdering

namespace Tarski

variable {A k : Type*} [CommRing A] [Field k]

/-- For an ordering `P` of `A` and a ring homomorphism `φ : A → k` into a field, the cone
`{φ a / φ b | φ b ≠ 0, a b ∈ P}` of `k`. -/
def residueCone (P : Subsemiring A) (hP : P.IsOrdering) (φ : A →+* k) : Subsemiring k where
  carrier := {x | ∃ a b : A, φ b ≠ 0 ∧ a * b ∈ P ∧ x = φ a / φ b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, hab, rfl⟩ ⟨a', b', hb', hab', rfl⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
    · have := mul_mem hab hab'
      rwa [show a * a' * (b * b') = a * b * (a' * b') by ring]
    · rw [map_mul, map_mul, mul_div_mul_comm]
  one_mem' := ⟨1, 1, by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, hab, rfl⟩ ⟨a', b', hb', hab', rfl⟩
    have hsq := hP.isPreordering
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_, ?_⟩
    · rw [show (a * b' + a' * b) * (b * b') = a * b * (b' * b') + a' * b' * (b * b) by ring]
      exact add_mem (mul_mem hab (hsq.mul_self_mem b')) (mul_mem hab' (hsq.mul_self_mem b))
    · rw [div_add_div _ _ hb hb']
      simp only [map_add, map_mul]
      ring
  zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩

variable {P : Subsemiring A} (hP : P.IsOrdering) {φ : A →+* k}

theorem mem_residueCone {x : k} :
    x ∈ residueCone P hP φ ↔ ∃ a b : A, φ b ≠ 0 ∧ a * b ∈ P ∧ x = φ a / φ b := Iff.rfl

/-- If the kernel of `φ` is the support of `P`, then `P` is the preimage of the cone. -/
theorem map_mem_residueCone_iff (hker : ∀ a, φ a = 0 ↔ a ∈ P.support) {a : A} :
    φ a ∈ residueCone P hP φ ↔ a ∈ P := by
  refine ⟨fun ⟨a', b', hb', hab', h⟩ => ?_, fun ha => ⟨a, 1, by simp, by simpa, by simp⟩⟩
  have hs : a * (b' * b') - a' * b' ∈ P.support := (hker _).mp (by
    rw [map_sub, map_mul, map_mul, map_mul, h, ← mul_assoc, div_mul_cancel₀ _ hb', sub_self])
  refine hP.mem_of_mul_mul_self_mem (fun hb => hb' ((hker b').mpr hb)) ?_
  simpa using add_mem (Subsemiring.mem_support.mp hs).1 hab'

/-- If the kernel of `φ` is the support of `P`, the cone is pointed. -/
theorem residueCone_isPointed (hker : ∀ a, φ a = 0 ↔ a ∈ P.support) :
    (residueCone P hP φ).IsPointed := by
  rw [Subsemiring.isPointed_def]
  rintro x ⟨a, b, hb, hab, rfl⟩ hnx
  have hsq : φ b * φ b ∈ residueCone P hP φ :=
    ⟨b * b, 1, by simp, by simpa using hP.isPreordering.mul_self_mem b, by simp⟩
  have h : φ (-(a * b)) ∈ residueCone P hP φ := by
    convert mul_mem hnx hsq using 1
    rw [map_neg, map_mul, neg_mul, ← mul_assoc, div_mul_cancel₀ _ hb]
  have h0 :=
    (hker _).mpr (Subsemiring.mem_support.mpr ⟨hab, (map_mem_residueCone_iff hP hker).mp h⟩)
  rw [map_mul, mul_eq_zero, or_iff_left hb] at h0
  rw [h0, zero_div]

/-- If every element of `k` is a fraction `φ a / φ b`, the cone is spanning. -/
theorem residueCone_isSpanning (hsurj : ∀ x : k, ∃ a b : A, φ b ≠ 0 ∧ x = φ a / φ b) :
    (residueCone P hP φ).IsSpanning := by
  rw [Subsemiring.isSpanning_def]
  intro x
  obtain ⟨a, b, hb, rfl⟩ := hsurj x
  rcases Subsemiring.isSpanning_def.mp hP.isSpanning (a * b) with h | h
  · exact Or.inl ⟨a, b, hb, h, rfl⟩
  · exact Or.inr ⟨-a, b, hb, by rwa [neg_mul], by rw [map_neg, neg_div]⟩

end Tarski

namespace Subsemiring.IsOrdering

open Tarski

universe u

/-- Every ordering `P` of a commutative ring `A` is the preimage of the nonnegative elements under
a ring homomorphism into an ordered field (BCR, Proposition 4.3.4): the map to the residue field
`Frac(A / supp P)`, ordered by `residueCone`. -/
theorem exists_ringHom_nonneg_iff {A : Type u} [CommRing A] {P : Subsemiring A}
    (hP : P.IsOrdering) :
    ∃ (k : Type u) (_ : Field k) (_ : LinearOrder k) (_ : IsStrictOrderedRing k) (φ : A →+* k),
      ∀ a, 0 ≤ φ a ↔ a ∈ P := by
  have := hP.isPrime_supportIdeal
  let I := P.supportIdeal hP.isSpanning
  let φ := (algebraMap (A ⧸ I) (FractionRing (A ⧸ I))).comp (Ideal.Quotient.mk I)
  have hker : ∀ a, φ a = 0 ↔ a ∈ P.support := fun a => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem,
      mem_supportIdeal]
  have hsurj : ∀ x, ∃ a b : A, φ b ≠ 0 ∧ x = φ a / φ b := fun x => by
    obtain ⟨r, s, hs, hx⟩ := IsFractionRing.div_surjective (A ⧸ I) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := A ⧸ I) hs, hx.symm⟩
  have h₁ := residueCone_isPointed hP hker
  have h₂ := residueCone_isSpanning hP hsurj
  let _ := (residueCone P hP φ).toLinearOrder h₁ h₂
  have := (residueCone P hP φ).isStrictOrderedRing_toLinearOrder h₁ h₂
  refine ⟨_, inferInstance, (residueCone P hP φ).toLinearOrder h₁ h₂, inferInstance, φ,
    fun a => ?_⟩
  rw [Subsemiring.nonneg_iff_toLinearOrder]
  exact map_mem_residueCone_iff hP hker

end Subsemiring.IsOrdering
