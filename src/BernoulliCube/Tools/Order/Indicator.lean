/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Order.UpperLower.Basic

/-!
# Monotone indicators

Mathlib-only tool. The indicator of an upper set of a preorder is increasing when the function it
cuts out is increasing and nonnegative on the set (`IsUpperSet.monotone_indicator`,
`IsUpperSet.monotone_indicator_one`), and dually the indicator of a lower set is decreasing
(`IsLowerSet.antitone_indicator`, `IsLowerSet.antitone_indicator_one`). `Monotone.ite_one_zero` is
the form with `if` for a monotone predicate.
-/

@[expose] public section

/-- The indicator of a set is nonnegative. -/
theorem Set.indicator_one_nonneg {α M : Type*} [Zero M] [One M] [Preorder M] [ZeroLEOneClass M]
    (s : Set α) (a : α) : 0 ≤ s.indicator (1 : α → M) a :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) a

variable {α M : Type*} [Preorder α] [Preorder M] [Zero M]

/-- On a preorder, the indicator of an upper set is monotone when the function it cuts out is
monotone and nonnegative on the set. -/
theorem IsUpperSet.monotone_indicator {s : Set α} (hs : IsUpperSet s) {f : α → M}
    (hf : Monotone f) (h0 : ∀ x ∈ s, 0 ≤ f x) : Monotone (s.indicator f) := by
  intro x y hxy
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hs hxy hx)]
    exact hf hxy
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg h0 y

/-- On a preorder, the indicator of a lower set is antitone when the function it cuts out is
antitone and nonnegative on the set. -/
theorem IsLowerSet.antitone_indicator {s : Set α} (hs : IsLowerSet s) {f : α → M}
    (hf : Antitone f) (h0 : ∀ x ∈ s, 0 ≤ f x) : Antitone (s.indicator f) :=
  (hs.toDual.monotone_indicator (f := f ∘ OrderDual.ofDual) hf.dual_left h0).dual_left

variable [One M] [ZeroLEOneClass M]

/-- The indicator of an upper set is monotone. -/
theorem IsUpperSet.monotone_indicator_one {s : Set α} (hs : IsUpperSet s) :
    Monotone (s.indicator (1 : α → M)) :=
  hs.monotone_indicator monotone_const fun _ _ => zero_le_one

/-- The indicator of a lower set is antitone. -/
theorem IsLowerSet.antitone_indicator_one {s : Set α} (hs : IsLowerSet s) :
    Antitone (s.indicator (1 : α → M)) :=
  hs.antitone_indicator antitone_const fun _ _ => zero_le_one

/-- The indicator of a monotone predicate, written with `if`, is monotone. -/
theorem Monotone.ite_one_zero {P : α → Prop} [DecidablePred P] (hP : Monotone P) :
    Monotone fun a => if P a then (1 : M) else 0 := by
  intro a b hab
  by_cases ha : P a
  · simp [ha, hP hab ha]
  · simp only [ha, ite_false]
    split_ifs
    exacts [zero_le_one, le_rfl]
