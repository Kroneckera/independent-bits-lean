/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Statements
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The binary numbering of a Boolean cube

The binary numbering `Cube k ≃ Fin (2 ^ k)` (`Cube.equivFin`) gives the point with number `i` the
binary digits of `i` (`Cube.equivFin_symm_apply`); it is monotone, and the order of two points is
the order of the digits of their numbers. The list of all points in the order of their numbers is
`cubeList k`. In contrast to `Finset.toList` it is computed without choice, so the constructions of
inequalities that run over all points of a cube are programs.
-/

@[expose] public section

open Finset

namespace PosetLaws.Undecidability

/-! ### The numbering -/

/-- The cube `Cube k` numbered by `Fin (2 ^ k)`: the point `ω` is the number with binary digits
`ω` (bit `b` of weight `2 ^ b`). -/
def Cube.equivFin (k : ℕ) : Cube k ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The point with number `i` has the binary digits of `i`. -/
theorem Cube.equivFin_symm_apply {k : ℕ} (i : Fin (2 ^ k)) (b : Fin k) :
    (Cube.equivFin k).symm i b = (i : ℕ).testBit b := by
  have key : ∀ x : Fin 2, finTwoEquiv x = decide ((x : ℕ) = 1) := by decide
  simp [Cube.equivFin, Nat.testBit_eq_decide_div_mod_eq, ← finFunctionFinEquiv_symm_apply_val,
    key]

theorem Cube.testBit_equivFin {k : ℕ} (ω : Cube k) (b : Fin k) :
    (Cube.equivFin k ω : ℕ).testBit b = ω b := by
  simpa using (Cube.equivFin_symm_apply (Cube.equivFin k ω) b).symm

/-- The order of two points is the order of the binary digits of their numbers. -/
theorem Cube.equivFin_symm_le_iff {k : ℕ} {i j : Fin (2 ^ k)} :
    (Cube.equivFin k).symm i ≤ (Cube.equivFin k).symm j ↔
      ∀ b < k, (i : ℕ).testBit b ≤ (j : ℕ).testBit b := by
  simp [Pi.le_def, Cube.equivFin_symm_apply, Fin.forall_iff]

theorem Cube.monotone_equivFin (k : ℕ) : Monotone fun ω : Cube k => (Cube.equivFin k ω : ℕ) := by
  refine fun ω ω' h => Nat.le_of_testBit fun b hb => ?_
  rcases lt_or_ge b k with hbk | hbk
  · rw [← Fin.val_mk hbk, Cube.testBit_equivFin] at hb ⊢
    exact Bool.le_iff_imp.1 (h _) hb
  · rw [Nat.testBit_lt_two_pow ((Cube.equivFin k ω).isLt.trans_le
      (Nat.pow_le_pow_right two_pos hbk))] at hb
    exact absurd hb Bool.false_ne_true

/-! ### The list of the points -/

/-- The points of `Cube k` in the order of their numbers. -/
def cubeList (k : ℕ) : List (Cube k) :=
  (List.finRange (2 ^ k)).map (Cube.equivFin k).symm

@[simp]
theorem mem_cubeList {k : ℕ} (ω : Cube k) : ω ∈ cubeList k :=
  List.mem_map.2 ⟨Cube.equivFin k ω, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

@[simp]
theorem length_cubeList (k : ℕ) : (cubeList k).length = 2 ^ k := by
  simp [cubeList]

theorem nodup_cubeList (k : ℕ) : (cubeList k).Nodup :=
  (List.nodup_finRange _).map (Cube.equivFin k).symm.injective

theorem sum_cubeList_map {k : ℕ} {M : Type*} [AddCommMonoid M] (h : Cube k → M) :
    ((cubeList k).map h).sum = ∑ ω, h ω := by
  rw [cubeList, List.map_map, ← Fin.sum_univ_def]
  exact (Cube.equivFin k).symm.sum_comp h

theorem sum_cubeList_filter {k : ℕ} {M : Type*} [AddCommMonoid M] (p : Cube k → Prop)
    [DecidablePred p] (h : Cube k → M) :
    (((cubeList k).filter p).map h).sum = ∑ ω with p ω, h ω := by
  rw [sum_filter, ← sum_cubeList_map, List.sum_map_ite]
  simp

end PosetLaws.Undecidability
