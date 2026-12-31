/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Defs
import Mathlib.Tactic.Abel

/-!
# The ports of a register

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Facts on the finite set of the `156` ports and on the events of the register, for the networks and
for all laws alike.

* `signedShift c g g' a` is the shift from a port of `g` to its designated port in `g'`, so that
  `mate x g a = (g, x.2.1, x.2.2 + signedShift x.2.1 x.1 g a)` in both directions (`mate_eq`). The
  designation is symmetric (`mate_mate`), and different signs give different ports
  (`mate_injective`).
* `sign_eq_of_two_common_mates`: two ports of one chunk have at most one common designated port in
  a third group; this is where the differences of the lists of shifts matter.
* `not_adjacent_of_adjacent_of_adjacent`: the cyclic order of a chunk has no triangle. Two groups
  are opposite in one chunk (`exists_eq_opposite`) and adjacent in the two others
  (`exists_adjacent_ne`).
* A group has `39` ports (`card_groupPorts`), and a port does not lie in the groups of its opponents
  (`Opponent.notMem_groupPorts`).
* All events of the register are increasing (`isUpperSet_guard`, `LocalTest.isUpperSet_event`), and
  the matching bits of two groups against each other are the same events (`matching_comm`).

All finite checks are over the chunks, the groups and the signs; the index of a port never enters.
-/

@[expose] public section

open PosetLaws.Tools (revSign)
open Finset

namespace Percolation

namespace SiteRegister

/-! ### Numbers of ports -/

/-- A register has `156` ports. -/
theorem card_port : Fintype.card Port = 156 := by
  simp [ZMod.card]

/-- A set of ports has at most `156` elements. -/
theorem card_le_port (S : Finset Port) : S.card ≤ 156 :=
  card_port ▸ card_le_univ S

/-- A set of ports has at most `156` elements, as a real number. -/
theorem cast_card_le_port (S : Finset Port) : (S.card : ℝ) ≤ 156 := by
  exact_mod_cast card_le_port S

/-- A group has `39` ports. -/
theorem card_groupPorts (S : Finset (Fin 4)) : (groupPorts S).card = 39 * S.card := by
  have h : groupPorts S = S ×ˢ (univ : Finset (Fin 3 × ZMod 13)) := by
    ext x
    simp [mem_groupPorts]
  rw [h, card_product, card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- The ports of fewer groups. -/
theorem groupPorts_subset {S S' : Finset (Fin 4)} (h : S ⊆ S') :
    groupPorts S ⊆ groupPorts S' :=
  fun _ hx => mem_groupPorts.2 (h (mem_groupPorts.1 hx))

/-- Disjoint sets of groups have disjoint sets of ports. -/
theorem disjoint_groupPorts {S S' : Finset (Fin 4)} (h : Disjoint S S') :
    Disjoint (groupPorts S) (groupPorts S') :=
  disjoint_left.2 fun _ hx hx' =>
    disjoint_left.1 h (mem_groupPorts.1 hx) (mem_groupPorts.1 hx')

/-- The ports of a set of groups without the group of `x` do not contain `x`. -/
theorem groupPorts_subset_erase {S : Finset (Fin 4)} {x : Port} (h : x.1 ∉ S) :
    groupPorts S ⊆ univ.erase x :=
  subset_erase.2 ⟨subset_univ _, fun hx => h (mem_groupPorts.1 hx)⟩

/-! ### Signed shifts -/

/-- The shift from a port of the group `g` to the port of `g'` that is designated for its sign `a`,
in the chunk `c`. -/
def signedShift (c : Fin 3) (g g' : Fin 4) (a : Fin 3) : ZMod 13 :=
  if g < g' then shift c g g' a else -shift c g' g (revSign a)

/-- The designated port in both directions, by the signed shift. -/
theorem mate_eq (x : Port) (g : Fin 4) (a : Fin 3) :
    mate x g a = (g, x.2.1, x.2.2 + signedShift x.2.1 x.1 g a) := by
  unfold mate signedShift
  split_ifs <;> simp [sub_eq_add_neg]

/-- The designated port against `g` lies in `g`. -/
@[simp]
theorem mate_fst (x : Port) (g : Fin 4) (a : Fin 3) : (mate x g a).1 = g := by
  rw [mate_eq]

/-- The designated port lies in the chunk of the port. -/
@[simp]
theorem mate_snd_fst (x : Port) (g : Fin 4) (a : Fin 3) : (mate x g a).2.1 = x.2.1 := by
  rw [mate_eq]

/-- The index of the designated port. -/
@[simp]
theorem mate_snd_snd (x : Port) (g : Fin 4) (a : Fin 3) :
    (mate x g a).2.2 = x.2.2 + signedShift x.2.1 x.1 g a := by
  rw [mate_eq]

/-- Reversing a sign twice gives the sign. -/
@[simp]
theorem revSign_revSign : ∀ a : Fin 3, revSign (revSign a) = a := by
  decide

/-- The reversed designation has the opposite shift. -/
theorem signedShift_revSign {g g' : Fin 4} (h : g ≠ g') (c a : Fin 3) :
    signedShift c g' g (revSign a) = -signedShift c g g' a := by
  rcases h.lt_or_gt with h | h
  · simp [signedShift, h, h.not_gt]
  · simp [signedShift, h, h.not_gt]

/-- The shift of the sign `=` is zero. -/
@[simp]
theorem signedShift_one : ∀ (c : Fin 3) (g g' : Fin 4), signedShift c g g' 1 = 0 := by
  decide

/-- Different signs have different shifts. -/
theorem signedShift_injective : ∀ (c : Fin 3) (g g' : Fin 4), (signedShift c g g').Injective := by
  decide

/-- The designation is symmetric. -/
theorem mate_mate {x : Port} {g : Fin 4} (h : x.1 ≠ g) (a : Fin 3) :
    mate (mate x g a) x.1 (revSign a) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [mate_fst]
  · simp only [mate_snd_fst]
  · simp only [mate_snd_snd, mate_fst, mate_snd_fst]
    rw [signedShift_revSign h]
    abel

/-- Different signs have different designated ports. -/
theorem mate_injective (x : Port) (g : Fin 4) : (mate x g).Injective := fun a b h =>
  signedShift_injective x.2.1 x.1 g (add_left_cancel (a := x.2.2) (by
    simpa using congrArg (fun y : Port => y.2.2) h))

/-! ### The cyclic orders -/

/-- Adjacency of groups in a chunk is symmetric. -/
theorem Adjacent.symm : ∀ {c : Fin 3} {g g' : Fin 4}, Adjacent c g g' → Adjacent c g' g := by
  decide

/-- A port and its opponents lie in different groups. -/
theorem Opponent.ne {x : Port} {g : Fin 4} (h : Opponent x g) : x.1 ≠ g :=
  h.1.symm

/-- A port does not belong to the group of its opponent. -/
theorem Opponent.notMem_groupPorts {x : Port} {g : Fin 4} (h : Opponent x g) :
    x ∉ groupPorts {g} := by
  simpa using h.ne

/-- A port does not belong to the groups of its opponents. -/
theorem Opponent.notMem_groupPorts_pair {x : Port} {g g' : Fin 4} (h : Opponent x g)
    (h' : Opponent x g') : x ∉ groupPorts {g, g'} := by
  simpa using ⟨h.ne, h'.ne⟩

/-- Every port has two opponents. -/
theorem exists_opponents (x : Port) : ∃ g g', g ≠ g' ∧ Opponent x g ∧ Opponent x g' := by
  have h : ∀ (c : Fin 3) (g : Fin 4), ∃ g' g'', g' ≠ g'' ∧ Adjacent c g g' ∧ Adjacent c g g'' := by
    decide
  exact h x.2.1 x.1

/-- The cyclic order of the groups in a chunk has no triangle. -/
theorem not_adjacent_of_adjacent_of_adjacent : ∀ {c : Fin 3} {g g' g'' : Fin 4},
    Adjacent c g g' → Adjacent c g' g'' → ¬Adjacent c g g'' := by
  decide

/-- Two groups are opposite in one chunk. -/
theorem exists_eq_opposite : ∀ {g g' : Fin 4}, g ≠ g' → ∃ c : Fin 3, g' = opposite c g := by
  decide

/-- Two groups are adjacent in two chunks, hence in a chunk that differs from a given one. -/
theorem exists_adjacent_ne : ∀ {g g' : Fin 4}, g ≠ g' → ∀ c₀ : Fin 3,
    ∃ c ≠ c₀, Adjacent c g g' := by
  decide

/-- The four lists of signed shifts: the first or the second list of shifts (`l`), in the direction
of the designation or against it (`e`). -/
private def shiftList (e l : Bool) (a : Fin 3) : ZMod 13 :=
  if e then (if l then ![1, 0, 4] a else ![2, 0, 7] a)
  else -(if l then ![1, 0, 4] (revSign a) else ![2, 0, 7] (revSign a))

private theorem signedShift_eq_shiftList : ∀ {c : Fin 3} {h g : Fin 4}, Adjacent c h g → ∀ a,
    signedShift c h g a = shiftList (h < g) (g = opposite (![2, 2, 0] c) h) a := by
  decide

/-- The two neighbours of a group in a cyclic order are joined to it by different lists. -/
private theorem opposite_iff_not : ∀ {c : Fin 3} {h h' g : Fin 4}, h ≠ h' → Adjacent c h g →
    Adjacent c h' g → (g = opposite (![2, 2, 0] c) h' ↔ g ≠ opposite (![2, 2, 0] c) h) := by
  decide

/-- The nonzero differences of one list are different. -/
private theorem eq_of_shiftList_sub_eq : ∀ (e l : Bool) (a a' b b' : Fin 3),
    shiftList e l b - shiftList e l a ≠ 0 →
      shiftList e l b - shiftList e l a = shiftList e l b' - shiftList e l a' → a = a' := by
  decide

/-- The differences between the two lists are different, in all directions. -/
private theorem eq_of_shiftList_sub_eq_not : ∀ (e e' l : Bool) (a a' b b' : Fin 3),
    shiftList e' (!l) b - shiftList e l a = shiftList e' (!l) b' - shiftList e l a' → a = a' := by
  decide

/-- **Two ports of one chunk have at most one common designated port.** Let the groups `h` and `h'`
be adjacent to `g` in the chunk `c`, and let `d` be the difference of the indices of two different
ports in `h` and `h'`. If the signs `a, b` and the signs `a', b'` both lead to a common port of
`g`, then `a = a'`. -/
theorem sign_eq_of_two_common_mates {c : Fin 3} {g h h' : Fin 4} (hg : Adjacent c h g)
    (hg' : Adjacent c h' g) {d : ZMod 13} (hd : h = h' → d ≠ 0) {a a' b b' : Fin 3}
    (h₁ : d + signedShift c h g a = signedShift c h' g b)
    (h₂ : d + signedShift c h g a' = signedShift c h' g b') : a = a' := by
  have h₃ : signedShift c h' g b - signedShift c h g a =
      signedShift c h' g b' - signedShift c h g a' := by linear_combination h₂ - h₁
  simp only [signedShift_eq_shiftList hg, signedShift_eq_shiftList hg'] at h₁ h₃
  by_cases hh : h = h'
  · subst hh
    exact eq_of_shiftList_sub_eq _ _ a a' b b' (by rw [← h₁, add_sub_cancel_right]; exact hd rfl) h₃
  · simp only [opposite_iff_not hh hg hg', ne_eq, decide_not] at h₃
    exact eq_of_shiftList_sub_eq_not _ _ _ a a' b b' h₃

/-- In a chunk, an adjacency between two groups other than `g₀` touches the opposite of `g₀`. -/
theorem adjacent_touches_opposite :
    ∀ (c : Fin 3) (g₀ g g' : Fin 4), g ≠ g₀ → g' ≠ g₀ → Adjacent c g g' →
      g = opposite c g₀ ∨ g' = opposite c g₀ := by
  decide

/-! ### The events of the register -/

/-- Guards are increasing events. -/
theorem isUpperSet_guard (x : Port) : IsUpperSet (guard x) := fun _ _ h hx => h hx

/-- Links are increasing events. -/
theorem isUpperSet_link (x y : Port) : IsUpperSet (link x y) := fun _ _ h hx => h hx

/-- Sign bits are increasing events. -/
theorem isUpperSet_signBit (x : Port) (g : Fin 4) (a : Fin 3) : IsUpperSet (signBit x g a) :=
  isUpperSet_link x _

/-- Matching bits are increasing events. -/
theorem isUpperSet_matching (g g' : Fin 4) (a : Fin 3) : IsUpperSet (matching g g' a) :=
  fun _ _ h hπ x hx ho => isUpperSet_signBit x g' a h (hπ x hx ho)

/-- Collapses are increasing events. -/
theorem isUpperSet_collapse (g : Fin 4) : IsUpperSet (collapse g) := by
  intro _ _ h hπ c
  obtain ⟨x, y, hx, hc, hy, hc', hxy⟩ := hπ c
  exact ⟨x, y, hx, hc, hy, hc', isUpperSet_link x y h hxy⟩

/-- The event of a local test is increasing. -/
theorem LocalTest.isUpperSet_event : ∀ J : LocalTest, IsUpperSet J.event
  | collapse₁ g | centered _ g => isUpperSet_collapse g
  | collapse₂ g g' => (isUpperSet_collapse g).union (isUpperSet_collapse g')
  | matched g g' a =>
    ((isUpperSet_collapse g).union (isUpperSet_collapse g')).union (isUpperSet_matching g g' a)
  | signed x g a => (isUpperSet_collapse g).union (isUpperSet_signBit x g a)

/-- The matching bits of two groups against each other are the same events. -/
theorem matching_comm {g g' : Fin 4} (h : g ≠ g') (a : Fin 3) :
    matching g g' a = matching g' g (revSign a) := by
  have key : ∀ {g g' : Fin 4} (_ : g ≠ g') (a : Fin 3),
      matching g g' a ⊆ matching g' g (revSign a) := by
    rintro g _ h a π H y rfl ho
    have hl := H (mate y g (revSign a)) (mate_fst _ _ _)
      (by simpa [Opponent] using Adjacent.symm ho)
    have hm := mate_mate h.symm (revSign a)
    rw [revSign_revSign] at hm
    rw [signBit, hm] at hl
    exact Setoid.symm' π hl
  refine (key h a).antisymm ?_
  simpa only [revSign_revSign] using key h.symm (revSign a)

/-- An exact report on every designated link is an exact report of the matching bits. -/
theorem groupReports_subset_matchingReports {g g' : Fin 4} (h : g ≠ g') (a : Fin 3) :
    groupReports g g' a ⊆ matchingReports g g' a := by
  intro π H b
  obtain ⟨c, -, hc⟩ := exists_adjacent_ne h 0
  refine ⟨fun hb => (H (g, c, 0) rfl hc b).1 (hb (g, c, 0) rfl hc), ?_⟩
  rintro rfl x hx ho
  exact (H x hx ho b).2 rfl

/-- The display of one group is the complement of its collapse. -/
theorem display_singleton (g : Fin 4) : display {g} = (collapse g)ᶜ := by
  ext π; simp [display]

/-- The display of two groups is the complement of the union of their collapses. -/
theorem display_pair (g g' : Fin 4) : display {g, g'} = (collapse g ∪ collapse g')ᶜ := by
  ext π; simp [display]

/-- More groups are displayed less often. -/
theorem display_anti {S S' : Finset (Fin 4)} (h : S ⊆ S') : display S' ⊆ display S :=
  fun _ hπ g hg => hπ g (h hg)

end SiteRegister

end Percolation
