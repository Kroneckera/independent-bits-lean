/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import BernoulliCube.Product
public import BernoulliCube.Tools.Logic.DependsOn

/-!
# Essential coordinates

A coordinate is *essential* for a function on the cube when its discrete derivative does not vanish
identically, and for an event when the coordinate is pivotal at some word. See `GUIDE.md`,
section 18.

* `dependsOn_setOf_coordDeriv_ne_zero`, `dependsOn_indicator_setOf_isPivotal`,
  `dependsOn_setOf_isPivotal`: a function and an event read only their essential coordinates.
* `mem_iff_mem_of_not_isPivotal`: an event takes the same value at two words of an interval `[L, U]`
  that differ only at coordinates where it is nowhere pivotal in the interval.
* `exists_coordDeriv_ne_zero_of_influence_ne_zero`, `exists_isPivotal_of_influence_ne_zero`: a
  coordinate of nonzero influence is essential, for all real biases. Under full support a coordinate
  has positive influence on an increasing function exactly when it is essential
  (`influence_pos_iff`), and such a coordinate exists unless the function is constant
  (`exists_influence_pos`).
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [DecidableEq ι]

/-! ### Functions and events read their essential coordinates -/

/-- Pivotality at `i` does not depend on the state of `i`. -/
theorem isPivotal_update_self (A : Set (ι → Bool)) (i : ι) (x : ι → Bool) (b : Bool) :
    IsPivotal A i (Function.update x i b) ↔ IsPivotal A i x := by
  simp only [IsPivotal, Function.update_idem]

/-- An event takes the same value at two words of an interval `[L, U]` that differ only at
coordinates where it is nowhere pivotal in the interval. -/
theorem mem_iff_mem_of_not_isPivotal [Finite ι] {A : Set (ι → Bool)} {L U x y : ι → Bool}
    (hLx : L ≤ x) (hxU : x ≤ U) (hLy : L ≤ y) (hyU : y ≤ U)
    (h : ∀ i, x i ≠ y i → ∀ z, L ≤ z → z ≤ U → ¬IsPivotal A i z) : x ∈ A ↔ y ∈ A := by
  have hmem : ∀ {z : ι → Bool}, L ≤ z → z ≤ U → z ∈ Set.univ.pi fun i => Set.Icc (L i) (U i) :=
    fun hL hU i _ => ⟨hL i, hU i⟩
  refine Eq.to_iff (eq_of_mem_pi_of_forall_update_eq (f := (· ∈ A)) (hmem hLx hxU) (hmem hLy hyU)
    fun i hi z hz a _ => ?_)
  have hp := not_not.1 (h i hi z (fun j => (hz j trivial).1) fun j => (hz j trivial).2)
  rw [eq_iff_iff]
  conv_rhs => rw [← Function.update_eq_self i z]
  generalize z i = c
  cases a <;> cases c <;> first | exact Iff.rfl | exact hp | exact hp.symm

/-- A function on the cube depends only on the coordinates at which its discrete derivative does
not vanish identically. -/
theorem dependsOn_setOf_coordDeriv_ne_zero [Finite ι] (f : (ι → Bool) → ℝ) :
    DependsOn f {i | ∃ x, coordDeriv f i x ≠ 0} := by
  refine (dependsOn_setOf_exists_update_ne f).mono ?_
  rintro i ⟨x, a, h⟩
  refine ⟨x, fun h0 => h ?_⟩
  have hall : ∀ b, f (Function.update x i b) = f (Function.update x i true) := by
    intro b
    cases b
    · exact (sub_eq_zero.1 (by rwa [coordDeriv_apply] at h0)).symm
    · rfl
  rw [hall a, ← hall (x i), Function.update_eq_self]

/-- The discrete derivative of an indicator vanishes exactly where the coordinate is not
pivotal. -/
theorem coordDeriv_indicator_eq_zero_iff {A : Set (ι → Bool)} {i : ι} {x : ι → Bool} :
    coordDeriv (A.indicator 1) i x = 0 ↔ ¬IsPivotal A i x := by
  rw [coordDeriv_apply, IsPivotal, not_not]
  by_cases hT : Function.update x i true ∈ A <;> by_cases hF : Function.update x i false ∈ A <;>
    simp [hT, hF]

/-- The indicator of an event depends only on the coordinates that can be pivotal for it. -/
theorem dependsOn_indicator_setOf_isPivotal [Finite ι] (A : Set (ι → Bool)) :
    DependsOn (A.indicator (1 : (ι → Bool) → ℝ)) {i | ∃ x, IsPivotal A i x} := by
  simpa only [ne_eq, coordDeriv_indicator_eq_zero_iff, not_not] using
    dependsOn_setOf_coordDeriv_ne_zero (A.indicator (1 : (ι → Bool) → ℝ))

/-- An event depends only on the coordinates that can be pivotal for it. -/
theorem dependsOn_setOf_isPivotal [Finite ι] (A : Set (ι → Bool)) :
    DependsOn (· ∈ A) {i | ∃ x, IsPivotal A i x} :=
  (dependsOn_indicator_one_iff ℝ).1 (dependsOn_indicator_setOf_isPivotal A)

/-! ### Coordinates of nonzero influence -/

variable [Fintype ι]

/-- A coordinate of nonzero influence is essential: the discrete derivative does not vanish
identically. This holds for all real biases. -/
theorem exists_coordDeriv_ne_zero_of_influence_ne_zero {p : ι → ℝ} {f : (ι → Bool) → ℝ} {i : ι}
    (h : influence p f i ≠ 0) : ∃ x, coordDeriv f i x ≠ 0 := by
  by_contra! h0
  exact h ((bernExp_congr p h0).trans (bernExp_const p 0))

/-- A coordinate of nonzero influence on an event can be pivotal for it. This holds for all real
biases. -/
theorem exists_isPivotal_of_influence_ne_zero {p : ι → ℝ} {A : Set (ι → Bool)} {i : ι}
    (h : influence p (A.indicator 1) i ≠ 0) : ∃ x, IsPivotal A i x := by
  obtain ⟨x, hx⟩ := exists_coordDeriv_ne_zero_of_influence_ne_zero h
  exact ⟨x, not_not.1 (mt coordDeriv_indicator_eq_zero_iff.2 hx)⟩

/-- Under full support, a coordinate has positive influence on an increasing function exactly when
the function can change there. -/
theorem influence_pos_iff {p : ι → ℝ} (hp : FullSupport p) {f : (ι → Bool) → ℝ}
    (hf : Monotone f) {i : ι} : 0 < influence p f i ↔ ∃ x, coordDeriv f i x ≠ 0 := by
  have hnn := coordDeriv_nonneg hf i
  exact ⟨fun h => exists_coordDeriv_ne_zero_of_influence_ne_zero h.ne',
    fun ⟨x, hx⟩ => bernExp_pos hp hnn ((hnn x).lt_of_ne' hx)⟩

/-- Under full support, an increasing function does not change at a coordinate without influence. -/
theorem coordDeriv_eq_zero_of_influence_eq_zero {p : ι → ℝ} (hp : FullSupport p)
    {f : (ι → Bool) → ℝ} (hf : Monotone f) {i : ι} (h : influence p f i = 0) (x : ι → Bool) :
    coordDeriv f i x = 0 :=
  of_not_not fun hx => h.not_gt ((influence_pos_iff hp hf).2 ⟨x, hx⟩)

/-- Under full support, some coordinate has positive influence on an increasing function that is
not constant. -/
theorem exists_influence_pos {p : ι → ℝ} (hp : FullSupport p) {f : (ι → Bool) → ℝ}
    (hf : Monotone f) {x y : ι → Bool} (h : f x ≠ f y) : ∃ i, 0 < influence p f i := by
  by_contra! h0
  exact h (dependsOn_setOf_coordDeriv_ne_zero f fun i hi =>
    absurd ((influence_pos_iff hp hf).2 hi) (h0 i).not_gt)

end BernoulliCube
