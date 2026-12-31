/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import BernoulliCube.Product
public import Percolation.Network.Operations
public import Percolation.ThreePoint.Defs

/-!
# The five partitions of three outlets

We index partitions by five states and define the symmetric law on them.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

/-- The five partitions of three outlets: `0 ↦ ⊥`, `1 ↦ alone 0`, `2 ↦ alone 1`, `3 ↦ alone 2`,
`4 ↦ ⊤`. -/
def threeStateToSetoid : Fin 5 → Setoid (Fin 3)
  | 0 => ⊥
  | 1 => alone 0
  | 2 => alone 1
  | 3 => alone 2
  | 4 => ⊤

/-- State `0` represents `⊥`. -/
@[simp]
theorem threeStateToSetoid_zero : threeStateToSetoid 0 = ⊥ := rfl
/-- State `1` represents `alone 0`. -/
@[simp]
theorem threeStateToSetoid_one : threeStateToSetoid 1 = alone 0 := rfl
/-- State `2` represents `alone 1`. -/
@[simp]
theorem threeStateToSetoid_two : threeStateToSetoid 2 = alone 1 := rfl
/-- State `3` represents `alone 2`. -/
@[simp]
theorem threeStateToSetoid_three : threeStateToSetoid 3 = alone 2 := rfl
/-- State `4` represents `⊤`. -/
@[simp]
theorem threeStateToSetoid_four : threeStateToSetoid 4 = ⊤ := rfl

open Classical in
/-- The inverse map from `Setoid (Fin 3)` to `Fin 5`. -/
noncomputable def setoidToThreeState (π : Setoid (Fin 3)) : Fin 5 :=
  if π 0 1 then (if π 0 2 then 4 else 3)
  else if π 0 2 then 2
  else if π 1 2 then 1
  else 0

/-- Left inverse of `threeStateToSetoid`. -/
theorem setoidToThreeState_threeStateToSetoid (v : Fin 5) :
    setoidToThreeState (threeStateToSetoid v) = v := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rw [threeStateToSetoid_zero]; simp [setoidToThreeState]
  · rw [threeStateToSetoid_one]; simp [setoidToThreeState, alone_rel]
  · rw [threeStateToSetoid_two]; simp [setoidToThreeState, alone_rel]
  · rw [threeStateToSetoid_three]; simp [setoidToThreeState, alone_rel]
  · rw [threeStateToSetoid_four]; simp [setoidToThreeState]

/-- Right inverse of `threeStateToSetoid`. -/
theorem threeStateToSetoid_setoidToThreeState (π : Setoid (Fin 3)) :
    threeStateToSetoid (setoidToThreeState π) = π := by
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  · simp [setoidToThreeState, threeStateToSetoid]
  · simp [setoidToThreeState, threeStateToSetoid]
  · fin_cases i <;> simp [setoidToThreeState, threeStateToSetoid, alone_rel]

/-- The bijection between `Fin 5` and `Setoid (Fin 3)`. -/
noncomputable def threeStateEquiv : Fin 5 ≃ Setoid (Fin 3) where
  toFun := threeStateToSetoid
  invFun := setoidToThreeState
  left_inv := setoidToThreeState_threeStateToSetoid
  right_inv := threeStateToSetoid_setoidToThreeState

/-- Unfolding of `threeStateEquiv`. -/
@[simp]
theorem threeStateEquiv_apply (v : Fin 5) : threeStateEquiv v = threeStateToSetoid v := rfl

/-- The symmetric weight vector `(b, c, c, c, a)` on `Fin 5` with `c = (1 - a - b) / 3`. -/
noncomputable def symThreeWeight (a b : ℝ) : Fin 5 → ℝ
  | 0 => b
  | 1 => (1 - a - b) / 3
  | 2 => (1 - a - b) / 3
  | 3 => (1 - a - b) / 3
  | 4 => a

/-- The weights of `symThreeWeight a b` sum to `1`. -/
theorem sum_symThreeWeight (a b : ℝ) : ∑ v : Fin 5, symThreeWeight a b v = 1 := by
  rw [Fin.sum_univ_five]
  simp only [symThreeWeight]
  ring

/-- The symmetric law on `Setoid (Fin 3)` corresponding to `(a, b)`. -/
noncomputable def symThreeLaw (a b : ℝ) (π : Setoid (Fin 3)) : ℝ :=
  symThreeWeight a b (threeStateEquiv.symm π)

/-- Unfolding of `symThreeLaw` on `threeStateToSetoid v`. -/
@[simp]
theorem symThreeLaw_threeStateToSetoid (a b : ℝ) (v : Fin 5) :
    symThreeLaw a b (threeStateToSetoid v) = symThreeWeight a b v := by
  change symThreeWeight a b (setoidToThreeState (threeStateToSetoid v)) = symThreeWeight a b v
  rw [setoidToThreeState_threeStateToSetoid]

end Percolation.Influence.LowerBound
