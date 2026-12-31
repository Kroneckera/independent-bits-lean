/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Statements

/-!
# The layout of the 34 output bits: 22 tag bits followed by 12 payload bits

Outline: GUIDE.md §6.8.

A word of `Cube 34` is `join b y = Fin.append b y` for a tag pattern `b : Cube 22` and a payload
`y : Cube 12`; this is the case `d = 22`, `l = 12` of the tags-first layout of the display lemma
(`Display/Closure`). `join` is injective and splits sums over `Cube 34`. For a law `μ` on `Cube 34`,
`tagMass μ b` is the mass of the tag pattern `b`, and `payloadMean μ b j` is the nominal mean of the
payload bit `j` at `b`, normalized by the fair tag mass `2⁻²²`:
`2²² · μ(tag = b, payload bit j = 1)`. `flipTag b i` is the tag neighbour of `b` in direction `i`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-- The word with tag pattern `b` and payload `y`. -/
def join (b : Cube 22) (y : Cube 12) : Cube 34 := Fin.append b y

/-- The mass of the tag pattern `b` under `μ`. -/
def tagMass (μ : Cube 34 → ℝ) (b : Cube 22) : ℝ := ∑ y, μ (join b y)

/-- The nominal mean of the payload bit `j` at the tag pattern `b`:
`2²² · μ(tag = b, payload bit j = 1)`. -/
def payloadMean (μ : Cube 34 → ℝ) (b : Cube 22) (j : Fin 12) : ℝ :=
  2 ^ 22 * ∑ y with y j = true, μ (join b y)

/-- The tag neighbour of `b` in direction `i`. -/
def flipTag (b : Cube 22) (i : Fin 22) : Cube 22 := Function.update b i (!b i)

theorem join_injective {b b' : Cube 22} {y y' : Cube 12} (h : join b y = join b' y') :
    b = b' ∧ y = y' :=
  Prod.mk.inj ((Fin.appendEquiv 22 12).injective h)

/-- Sums over `Cube 34` split into tags and payloads. -/
theorem sum_cube34 {M : Type*} [AddCommMonoid M] (F : Cube 34 → M) :
    ∑ v, F v = ∑ b : Cube 22, ∑ y : Cube 12, F (join b y) :=
  ((Fin.appendEquiv 22 12).sum_comp F).symm.trans (Fintype.sum_prod_type _)

end PosetLaws.Undecidability
