/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Finset.Max

/-!
# Covering a closed interval by finitely many open intervals

In any linear order, a closed interval `[a, b]` is covered by the open intervals of a finite list
iff its left end is covered and so is every right end of a listed interval that lies in `[a, b]`.
For a point `x` of `[a, b]`, take among the intervals with left end below `x` one with the
largest right end `r`: if `r ≤ x`, the interval covering `r` would have a larger right end. The
criterion makes inclusion of a rational closed interval in a finite union of rational open
intervals decidable by finitely many comparisons.

## Main statements

* `Set.Icc_subset_biUnion_Ioo_iff`.
-/

@[expose] public section

namespace Set

/-- **A closed interval is covered by finitely many open intervals** iff its left end is covered
and so is every right end of an interval of the family lying in it. -/
theorem Icc_subset_biUnion_Ioo_iff {α : Type*} [LinearOrder α] {a b : α} {L : List (α × α)}
    (hab : a ≤ b) :
    Icc a b ⊆ ⋃ I ∈ L, Ioo I.1 I.2 ↔
      a ∈ ⋃ I ∈ L, Ioo I.1 I.2 ∧ ∀ I ∈ L, I.2 ∈ Icc a b → I.2 ∈ ⋃ J ∈ L, Ioo J.1 J.2 := by
  constructor
  · intro h
    exact ⟨h ⟨le_rfl, hab⟩, fun _ _ hI => h hI⟩
  · rintro ⟨ha, hL⟩ x hx
    obtain ⟨I₀, hI₀, ha₀⟩ := mem_iUnion₂.1 ha
    obtain ⟨I, hIT, hmax⟩ := Finset.exists_max_image
      (L.toFinset.filter fun J : α × α => J.1 < x) Prod.snd
      ⟨I₀, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hI₀, lt_of_lt_of_le ha₀.1 hx.1⟩⟩
    rw [Finset.mem_filter, List.mem_toFinset] at hIT
    obtain ⟨hIL, hIx⟩ := hIT
    by_cases hxI : x < I.2
    · exact mem_iUnion₂.2 ⟨I, hIL, hIx, hxI⟩
    · replace hxI := not_lt.1 hxI
      have hI₀max : I₀.2 ≤ I.2 :=
        hmax I₀ (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hI₀, lt_of_lt_of_le ha₀.1 hx.1⟩)
      obtain ⟨J, hJL, hJ⟩ := mem_iUnion₂.1
        (hL I hIL ⟨le_of_lt (ha₀.2.trans_le hI₀max), hxI.trans hx.2⟩)
      have hJmax : J.2 ≤ I.2 :=
        hmax J (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hJL, lt_of_lt_of_le hJ.1 hxI⟩)
      exact absurd hJ.2 (not_lt.2 hJmax)

end Set
