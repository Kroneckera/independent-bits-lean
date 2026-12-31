/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import BernoulliCube.Influence

/-!
# Functions of one or two coordinates

See `GUIDE.md`, section 20.

* `bernExp_comp_apply`: `E g(xᵢ) = pᵢ g(1) + (1 - pᵢ) g(0)`; `bernExp_comp_apply_apply` is the form
  for two coordinates.
* `bernExp_comp_apply_mul`: a function of `xᵢ` is independent of a function that does not read `i`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-- A function of the coordinate `i` reads only `i`. -/
theorem dependsOn_comp_apply {β : Type*} (g : Bool → β) (i : ι) :
    DependsOn (fun x : ι → Bool => g (x i)) {i} :=
  fun _ _ h => congrArg g (h i (Set.mem_singleton i))

variable [Fintype ι] [DecidableEq ι]

/-- **The mean of a function of one coordinate**: `E g(xᵢ) = pᵢ g(1) + (1 - pᵢ) g(0)`. -/
theorem bernExp_comp_apply (p : ι → ℝ) (i : ι) (g : Bool → ℝ) :
    bernExp p (fun x => g (x i)) = p i * g true + (1 - p i) * g false := by
  rw [bernExp_split p _ i]
  simp only [Function.update_self, bernExp_const]

/-- **The mean of a function of two coordinates** `i ≠ j`. -/
theorem bernExp_comp_apply_apply (p : ι → ℝ) {i j : ι} (hij : i ≠ j) (g : Bool → Bool → ℝ) :
    bernExp p (fun x => g (x i) (x j)) =
      p i * (p j * g true true + (1 - p j) * g true false) +
        (1 - p i) * (p j * g false true + (1 - p j) * g false false) := by
  rw [bernExp_split p _ i]
  simp only [Function.update_self, Function.update_of_ne hij.symm, bernExp_comp_apply]

/-- **One coordinate is independent of the others**: if `h` does not read `i`, then
`E[g(xᵢ) h] = (pᵢ g(1) + (1 - pᵢ) g(0)) E h`. -/
theorem bernExp_comp_apply_mul (p : ι → ℝ) (i : ι) (g : Bool → ℝ) {h : (ι → Bool) → ℝ}
    (hh : DependsOn h ({i}ᶜ : Set ι)) :
    bernExp p (fun x => g (x i) * h x) =
      (p i * g true + (1 - p i) * g false) * bernExp p h := by
  rw [bernExp_mul_of_dependsOn p disjoint_compl_right (dependsOn_comp_apply g i) hh,
    bernExp_comp_apply]

end BernoulliCube
