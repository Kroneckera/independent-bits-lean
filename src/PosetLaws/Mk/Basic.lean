/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.ImageLaws
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Basic API of the star posets `Mₖ` (the type and its order are defined in `ImageLaws`)

Outline: GUIDE.md §3.4. Order facts (`x ≤ ⊥ ↔ x = ⊥`, `⊤ ≤ x ↔ x = ⊤`, the comparabilities of an
atom) and the decomposition of a sum over `Mₖ` into bottom, atoms and top.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ}

/-- The two poles bound the star, also when it has no atoms. -/
instance : BoundedOrder (Mk k) where
  bot := .bot
  top := .top
  bot_le _ := .inl rfl
  le_top _ := .inr (.inl rfl)

/-- Incomparable elements have join the top and meet the bottom. -/
instance : Lattice (Mk k) where
  sup x y := if x ≤ y then y else if y ≤ x then x else ⊤
  inf x y := if x ≤ y then x else if y ≤ x then y else ⊥
  le_sup_left x y := by split_ifs <;> first | assumption | exact le_rfl | exact le_top
  le_sup_right x y := by split_ifs <;> first | assumption | exact le_rfl | exact le_top
  sup_le x y z hx hy := by
    split_ifs with h h' <;> try assumption
    rcases hx with rfl | rfl | rfl
    · exact (h bot_le).elim
    · exact le_rfl
    · exact (h' hy).elim
  inf_le_left x y := by split_ifs <;> first | assumption | exact le_rfl | exact bot_le
  inf_le_right x y := by split_ifs <;> first | assumption | exact le_rfl | exact bot_le
  le_inf x y z hy hz := by
    split_ifs with h h' <;> try assumption
    rcases hy with rfl | rfl | rfl
    · exact le_rfl
    · exact (h' le_top).elim
    · exact (h hz).elim

/-- The lower pole, in constructor notation. -/
theorem le_bot_iff' (x : Mk k) : x ≤ .bot ↔ x = .bot := le_bot_iff

/-- The upper pole, in constructor notation. -/
theorem top_le_iff' (x : Mk k) : .top ≤ x ↔ x = .top := top_le_iff

/-- Only the lower pole lies strictly below an atom. -/
theorem le_atom_iff (x : Mk k) (i : Fin k) : x ≤ .atom i ↔ x = .bot ∨ x = .atom i := by
  cases x <;> simp [Mk.le_def]

/-- Only the upper pole lies strictly above an atom. -/
theorem atom_le_iff (i : Fin k) (y : Mk k) : .atom i ≤ y ↔ y = .atom i ∨ y = .top := by
  cases y <;> simp [Mk.le_def, eq_comm]

/-- An upper bound of an atom and a point not below that atom is the top. -/
theorem eq_top_of_le_of_atom_le {z w : Mk k} {i : Fin k} (hz : z ≤ w) (hi : .atom i ≤ w)
    (hb : z ≠ .bot) (ha : z ≠ .atom i) : w = .top := by
  rcases (atom_le_iff i w).mp hi with rfl | h
  · exact ((le_atom_iff z i).mp hz).elim (fun h => (hb h).elim) (fun h => (ha h).elim)
  · exact h

/-- The elementary symmetric sum of the atom masses as a multiset polynomial. -/
theorem e_eq_esymm (j : ℕ) (ν : Mk k → ℝ) :
    e j ν = (univ.val.map fun i => ν (.atom i)).esymm j :=
  (Finset.esymm_map_val (fun i => ν (.atom i)) univ j).symm

/-- Sum over the two poles and the atoms of a star. -/
theorem sum_univ_mk {M : Type*} [AddCommMonoid M] (g : Mk k → M) :
    ∑ x, g x = g .bot + ∑ i, g (.atom i) + g .top := by
  rw [← Equiv.sum_comp Mk.equivOption.symm g, Fintype.sum_option, Fintype.sum_option]
  have h1 : (Mk.equivOption (k := k)).symm none = .bot := rfl
  have h2 : (Mk.equivOption (k := k)).symm (some none) = .top := rfl
  have h3 : ∀ i : Fin k, (Mk.equivOption (k := k)).symm (some (some i)) = .atom i :=
    fun i => rfl
  simp only [h1, h2, h3]
  abel

end PosetLaws.Mk
