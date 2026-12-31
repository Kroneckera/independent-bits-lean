/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.Columns

/-!
# Constant columns and crossing pairs

A *crossing pair* (`IsCrossingPair`) consists of two sets of ones `X` and `Y` of different colors
`i` and `j`, such that `X ∪ Y` without one element of `X` has the color `j`, and without one element
of `Y` the color `i`. Then `X` and `Y` are disjoint minterms, and `Y` is a column at `X` with the
same color in all rows. Conversely, a column at a minterm `X` with the same color in all rows forms
a crossing pair with `X` (`CubicBounds.isCrossingPair_of_isColumn`).

For a map with the two-sided cubic bounds, if `X` belongs to a crossing pair, then `X` and every
minterm of another color form a crossing pair (`CubicBounds.isCrossingPair_of_isMinterm`). So one
crossing pair is enough for all minterms of different colors to be disjoint, and the map is a
disjoint join of at most three colors (`CubicBounds.isDisjointJoin_of_isCrossingPair`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube

variable {k : ℕ} {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → Mk k} {X Y Z U : Finset ι}
  {i j l : Fin k}

/-- A **crossing pair**: sets of ones `X` and `Y` of different colors `i` and `j`, such that `X ∪ Y`
without one element of `X` has the color `j`, and without one element of `Y` the color `i`. -/
structure IsCrossingPair (f : (ι → Bool) → Mk k) (X Y : Finset ι) (i j : Fin k) : Prop where
  ne : i ≠ j
  left : f (onesPoint X) = .atom i
  right : f (onesPoint Y) = .atom j
  erase_left : ∀ d ∈ X, f (onesPoint (X.erase d ∪ Y)) = .atom j
  erase_right : ∀ d ∈ Y, f (onesPoint (X ∪ Y.erase d)) = .atom i

namespace IsCrossingPair

/-- The two sets of a crossing pair may be exchanged. -/
theorem symm (h : IsCrossingPair f X Y i j) : IsCrossingPair f Y X j i where
  ne := h.ne.symm
  left := h.right
  right := h.left
  erase_left d hd := by rw [union_comm]; exact h.erase_right d hd
  erase_right d hd := by rw [union_comm]; exact h.erase_left d hd

/-- The second set of a crossing pair is a column at the first one. -/
theorem isColumn (hf : Monotone f) (h : IsCrossingPair f X Y i j) : IsColumn f X Y := by
  refine minimal_iff_forall_lt.2 ⟨eq_top_of_atom_of_atom hf h.left h.right h.ne subset_union_left
    subset_union_right, fun W hW htop => ?_⟩
  obtain ⟨d, hd, hWd⟩ := ssubset_iff_exists_subset_erase.1 hW
  have hle := hf (monotone_onesPoint (union_subset_union_right (s := X) hWd))
  rw [htop, h.erase_right d hd, top_le_iff'] at hle
  exact nomatch hle

/-- The first set of a crossing pair is a minterm. -/
theorem isMinterm (hf : Monotone f) (h : IsCrossingPair f X Y i j) : IsMinterm f X := by
  refine minimal_iff_forall_lt.2 ⟨h.left.trans_ne (by simp), fun W hW => not_not.2 ?_⟩
  obtain ⟨d, hd, hWd⟩ := ssubset_iff_exists_subset_erase.1 hW
  have h1 := h.left ▸ hf (monotone_onesPoint hW.subset)
  have h2 := h.erase_left d hd ▸ hf (monotone_onesPoint (hWd.trans subset_union_left))
  refine ((le_atom_iff _ i).1 h1).resolve_right fun hWi => h.ne ?_
  rwa [hWi, atom_le_atom_iff] at h2

/-- The sets of a crossing pair are disjoint. -/
theorem disjoint (hf : Monotone f) (h : IsCrossingPair f X Y i j) : Disjoint X Y :=
  (h.isColumn hf).disjoint

end IsCrossingPair

/-- A minterm is not empty if the map starts at the bottom. -/
theorem IsMinterm.nonempty (hX : IsMinterm f X) (h0 : f (onesPoint ∅) = .bot) : X.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  exact hX.prop (h ▸ h0)

variable [Fintype ι]

/-- **A column with the same color in all rows gives a crossing pair.** -/
theorem CubicBounds.isCrossingPair_of_isColumn (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (hX : IsMinterm f X) (hXi : f (onesPoint X) = .atom i)
    (hU : IsColumn f X U) (hij : i ≠ j)
    (hc : ∀ d ∈ X, f (onesPoint (X.erase d ∪ U)) = .atom j) : IsCrossingPair f X U i j where
  ne := hij
  left := hXi
  right := by
    obtain ⟨d, hd⟩ := hX.nonempty h0
    refine ((le_atom_iff _ j).1 (hc d hd ▸ hf (monotone_onesPoint
      subset_union_right))).resolve_left fun hbot => ?_
    refine h.ne_top_of_forall subset_union_right hbot (c := j) (fun Z l hUZ hZ hZl => ?_) hU.prop
    -- a set between `U` and `X ∪ U` with a color misses some element of `X`
    obtain ⟨e, he, heZ⟩ : ∃ e ∈ X, e ∉ Z := not_subset.1 fun hXZ => by
      rw [subset_antisymm hZ (union_subset hXZ hUZ), hU.prop] at hZl
      exact nomatch hZl
    refine (atom_le_atom_iff l j).1 (hZl ▸ hc e he ▸ hf (monotone_onesPoint fun a ha => ?_))
    exact (mem_union.1 (hZ ha)).elim (fun haX => mem_union_left _
      (mem_erase.2 ⟨fun hae => heZ (hae ▸ ha), haX⟩)) (mem_union_right _)
  erase_left := hc
  erase_right d hd := ((atom_le_iff i _).1 (hXi ▸ hf (monotone_onesPoint
    subset_union_left))).resolve_right (hU.ne_top (erase_ssubset hd))

/-- **Crossing pairs spread.** If `X` belongs to a crossing pair, then `X` and every minterm of
another color form a crossing pair. -/
theorem CubicBounds.isCrossingPair_of_isMinterm (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (hXY : IsCrossingPair f X Y i j) (hZ : IsMinterm f Z)
    (hZl : f (onesPoint Z) = .atom l) (hil : i ≠ l) : IsCrossingPair f X Z i l := by
  have hX := hXY.isMinterm hf
  obtain ⟨U, hUZ, hU⟩ := exists_isColumn_subset (f := f) (X := X) (W := Z)
    (eq_top_of_atom_of_atom hf hXY.left hZl hil subset_union_left subset_union_right)
  -- the column `U` has the same color in all rows, by comparison with the column `Y`
  obtain ⟨c, hci, hc⟩ : ∃ c ≠ i, ∀ d ∈ X, f (onesPoint (X.erase d ∪ U)) = .atom c := by
    by_cases hsep : ∃ d ∈ X, f (onesPoint (X.erase d ∪ U)) ≠ f (onesPoint (X.erase d ∪ Y))
    · obtain ⟨d, hd, hsep⟩ := hsep
      obtain ⟨c, hci, hc, -⟩ :=
        h.exists_column_color hf hd (hX.eq_bot (erase_ssubset hd)) hXY.left hU
      exact ⟨c, hci, fun e he =>
        (h.column_eq hf hX hXY.left hU (hXY.isColumn hf) hd he hsep).trans hc⟩
    · push Not at hsep
      exact ⟨j, hXY.ne.symm, fun d hd => (hsep d hd).trans (hXY.erase_left d hd)⟩
  have hXU := h.isCrossingPair_of_isColumn hf h0 hX hXY.left hU hci.symm hc
  have hUZ : U = Z := hUZ.eq_or_ssubset.resolve_right fun hlt => by
    simpa [hZ.eq_bot hlt] using hXU.right
  subst hUZ
  rwa [Mk.atom.inj (hZl.symm.trans hXU.right)]

/-- **A crossing pair makes the map a disjoint join** of at most three colors. -/
theorem CubicBounds.isDisjointJoin_of_isCrossingPair (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (hXY : IsCrossingPair f X Y i j) :
    #(presentColors f) ≤ 3 ∧ IsDisjointJoin f := by
  have hX := hXY.isMinterm hf
  refine ⟨?_, isDisjointJoin_of_disjoint_minterms hf (fun S hS => ?_)
    fun A B a b hA hB hAa hBb hab => ?_⟩
  · -- all colors occur in one row
    obtain ⟨d, hd⟩ := hX.nonempty h0
    refine (card_le_card fun c hc => ?_).trans (h.card_presentColors_above_le_three hf
      (hX.eq_bot (erase_ssubset hd)) (d := d) (c := i) (by rw [insert_erase hd, hXY.left]))
    obtain ⟨x, hx⟩ := mem_presentColors.1 hc
    obtain ⟨S, rfl⟩ : ∃ S : Finset ι, onesPoint S = x := ⟨_, (openSetEquiv ι).symm_apply_apply x⟩
    obtain ⟨Z, -, hZ, hZc⟩ := exists_isMinterm_subset_of_eq_atom hf hx
    rw [mem_presentColors]
    by_cases hic : i = c
    · refine ⟨onesPoint X, ?_⟩
      rw [onesPoint_sup_onesPoint, union_eq_right.2 (erase_subset d X), hXY.left, hic]
    · refine ⟨onesPoint Z, ?_⟩
      rw [onesPoint_sup_onesPoint]
      exact (h.isCrossingPair_of_isMinterm hf h0 hXY hZ hZc hic).erase_left d hd
  · obtain ⟨A, B, a, b, hab, -, hA, -, hB, hAa, hBb⟩ :=
      h.exists_two_colors (empty_subset S) h0 hS
    exact ⟨A, hA, B, hB, a, b, hab, hAa, hBb⟩
  · -- `A` crosses `X` or `Y`, so it crosses `B`
    obtain ⟨C, c, hC⟩ : ∃ C c, IsCrossingPair f A C a c := by
      by_cases hia : i = a
      · exact ⟨Y, j, (h.isCrossingPair_of_isMinterm hf h0 hXY.symm hA hAa
          (hia ▸ hXY.ne.symm)).symm⟩
      · exact ⟨X, i, (h.isCrossingPair_of_isMinterm hf h0 hXY hA hAa hia).symm⟩
    exact (h.isCrossingPair_of_isMinterm hf h0 hC hB hBb hab).disjoint hf

end PosetLaws.Mk
