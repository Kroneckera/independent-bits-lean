/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Order.Hom.Basic

/-!
# Layered orders

Mathlib-only tool. A rank function `r : α → β` into a linear order gives the *layered* partial
order on `α`: `x ≤ y` if `x = y` or `r x < r y` (`PartialOrder.ofRank`). Points of the same rank
are incomparable, and points of different rank are always comparable. Stars, diamonds and towers of
diamonds are of this kind. A map from a layered order that increases strictly with the rank and
keeps distinct points of the same rank incomparable is an order embedding
(`OrderEmbedding.ofRank`).
-/

@[expose] public section

variable {α β γ : Type*}

/-- The layered order of a rank function: `x ≤ y` if `x = y` or `r x < r y`. -/
abbrev PartialOrder.ofRank [LinearOrder β] (r : α → β) : PartialOrder α where
  le x y := x = y ∨ r x < r y
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      exacts [Or.inr hxy, Or.inr (hxy.trans hyz)]
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · exact hyx.elim Eq.symm fun h => absurd h hxy.not_gt

/-- An order embedding of a layered order: the map increases strictly with the rank, and distinct
points of the same rank have incomparable images. -/
def OrderEmbedding.ofRank [LinearOrder β] [PartialOrder α] [PartialOrder γ] {r : α → β}
    (hr : ∀ x y : α, x ≤ y ↔ x = y ∨ r x < r y) (f : α → γ)
    (hlt : ∀ x y, r x < r y → f x < f y) (heq : ∀ x y, r x = r y → f x ≤ f y → x = y) : α ↪o γ :=
  OrderEmbedding.ofMapLEIff f fun x y => by
    rw [hr]
    refine ⟨fun h => ?_, ?_⟩
    · rcases lt_trichotomy (r x) (r y) with h' | h' | h'
      · exact Or.inr h'
      · exact Or.inl (heq x y h' h)
      · exact absurd h (hlt y x h').not_ge
    · rintro (rfl | h)
      exacts [le_rfl, (hlt x y h).le]
