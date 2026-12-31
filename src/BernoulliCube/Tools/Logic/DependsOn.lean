/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The variables on which a function depends

Mathlib-only tool, about Mathlib's predicate `DependsOn f s`.

* `dependsOn_comp_update`: fixing the variable `i` leaves a function of the other variables.
* `dependsOn_indicator_one_iff`: the indicator of a set reads the variables that the set reads.
* `eq_of_mem_pi_of_forall_update_eq`: a function of finitely many variables takes the same value at
  two points of a box that differ only in variables along which it is constant on the box. Hence
  a function depends only on the variables at which it can change
  (`dependsOn_setOf_exists_update_ne`).
* `DependsOn.comap_le_iSup`: a measurable function that depends only on the variables in `S` is
  measurable with respect to these variables.
-/

@[expose] public section

open Finset
open scoped MeasureTheory

/-- Fixing the coordinate `i` leaves a function of the other coordinates. -/
theorem dependsOn_comp_update {ι β : Type*} [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → β) (i : ι) (b : α i) :
    DependsOn (fun x => f (Function.update x i b)) {i}ᶜ := fun x y h =>
  congrArg f <| funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simpa [hj] using h j hj

/-- The indicator of an event reads the coordinates that the event reads. -/
theorem dependsOn_indicator_one {ι M : Type*} {α : ι → Type*} [Zero M] [One M]
    {X : Set (∀ i, α i)} {T : Set ι} (h : DependsOn (· ∈ X) T) :
    DependsOn (X.indicator (1 : (∀ i, α i) → M)) T := fun x y hxy => by
  classical
  simp only [Set.indicator_apply, Eq.to_iff (h hxy), Pi.one_apply]

/-- A set reads the variables that its indicator reads. -/
theorem dependsOn_indicator_one_iff {ι : Type*} (M : Type*) {α : ι → Type*} [MulZeroOneClass M]
    [Nontrivial M] {X : Set (∀ i, α i)} {T : Set ι} :
    DependsOn (X.indicator (1 : (∀ i, α i) → M)) T ↔ DependsOn (· ∈ X) T :=
  ⟨fun h x y hxy => propext <| by
    change x ∈ X ↔ y ∈ X
    rw [← Set.indicator_eq_one_iff_mem M, h hxy, Set.indicator_eq_one_iff_mem M],
    dependsOn_indicator_one⟩

/-- **Essential variables on a box.** A function of finitely many variables takes the same value at
two points `x`, `y` of the box `Set.univ.pi S` if, for every variable `i` with `x i ≠ y i`, it is
constant along `i` on the box. -/
theorem eq_of_mem_pi_of_forall_update_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    {α : ι → Type*} {β : Type*} {S : ∀ i, Set (α i)} {f : (∀ i, α i) → β} {x y : ∀ i, α i}
    (hx : x ∈ Set.univ.pi S) (hy : y ∈ Set.univ.pi S)
    (h : ∀ i, x i ≠ y i → ∀ z ∈ Set.univ.pi S, ∀ a ∈ S i, f (Function.update z i a) = f z) :
    f x = f y := by
  cases nonempty_fintype ι
  -- move `z` to `y` one variable at a time, along the variables where `x` and `y` differ
  suffices ∀ s : Finset ι, ∀ z ∈ Set.univ.pi S, (∀ i, z i ≠ y i → i ∈ s ∧ x i ≠ y i) →
      f z = f y from this univ x hx fun i hi => ⟨mem_univ i, hi⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ hz
    rw [show z = y from funext fun i => by_contra fun hi => notMem_empty i (hz i hi).1]
  | @insert a s _ ih =>
    intro z hz hzs
    have hy' : Function.update z a (y a) ∈ Set.univ.pi S := fun i _ => by
      rcases eq_or_ne i a with rfl | hia
      · simpa using hy i trivial
      · simpa [hia] using hz i trivial
    have hstep : f (Function.update z a (y a)) = f z := by
      by_cases ha : z a = y a
      · rw [← ha, Function.update_eq_self]
      · exact h a (hzs a ha).2 z hz (y a) (hy a trivial)
    rw [← hstep]
    refine ih _ hy' fun i hi => ?_
    rcases eq_or_ne i a with rfl | hia
    · simp at hi
    · rw [Function.update_of_ne hia] at hi
      exact ⟨(mem_insert.1 (hzs i hi).1).resolve_left hia, (hzs i hi).2⟩

/-- **Essential variables.** A function of finitely many variables depends only on the variables
at which it can change. -/
theorem dependsOn_setOf_exists_update_ne {ι : Type*} [Finite ι] [DecidableEq ι] {α : ι → Type*}
    {β : Type*} (f : (∀ i, α i) → β) :
    DependsOn f {i | ∃ x a, f (Function.update x i a) ≠ f x} := fun x y hxy =>
  eq_of_mem_pi_of_forall_update_eq (S := fun _ => Set.univ) (by simp) (by simp)
    fun i hi z _ a _ => of_not_not fun hne => hi (hxy i ⟨z, a, hne⟩)

/-! ### Measurability -/

/-- A measurable function that depends only on the coordinates in `S` is measurable with respect to
these coordinates. -/
theorem DependsOn.comap_le_iSup {ι β : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, Nonempty (α i)] [MeasurableSpace β] {f : (∀ i, α i) → β} (hf : Measurable f) {S : Set ι}
    (hS : DependsOn f S) :
    MeasurableSpace.comap f inferInstance ≤
      ⨆ i ∈ S, MeasurableSpace.comap (fun x : ∀ i, α i => x i) inferInstance := by
  classical
  -- `f` does not see the map `r` that replaces the coordinates outside `S` by constants
  let r : (∀ i, α i) → ∀ i, α i := fun x i => if i ∈ S then x i else Classical.arbitrary _
  have hfr : f = f ∘ r := funext fun x => hS fun i hi => by simp [r, hi]
  have hr : Measurable[⨆ i ∈ S, MeasurableSpace.comap (fun x : ∀ i, α i => x i) inferInstance] r :=
    @Measurable.of_eval _ _ _ (_) _ r fun i => by
      by_cases hi : i ∈ S
      · simp only [r, hi, ite_true]
        exact (comap_measurable _).mono (le_iSup₂_of_le i hi le_rfl) le_rfl
      · simp only [r, hi, ite_false]
        exact @measurable_const _ _ _ (_) _
  rw [hfr]
  exact (hf.comp hr).comap_le
