/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The rank of an element in a finite set

`rankIn S u` is the number of elements of the finite set `S` below `u`. It is strictly increasing on
`S` and maps `S` onto `{0, …, #S - 1}` (`rankIn_lt_rankIn_iff`, `image_rankIn`).
-/

@[expose] public section

open Finset

namespace PosetLaws.Tools

variable {α : Type*} [LinearOrder α]

/-- The rank of `u` in the finite set `S`: the number of elements of `S` below `u`. -/
def rankIn (S : Finset α) (u : α) : ℕ := (S.filter fun v => v < u).card

theorem rankIn_lt_rankIn_iff {S : Finset α} {u v : α} (hu : u ∈ S) :
    rankIn S u < rankIn S v ↔ u < v := by
  refine ⟨fun h => not_le.1 fun hvu => ?_, fun h => card_lt_card ?_⟩
  · exact (card_le_card (monotone_filter_right S fun _ _ hx => hx.trans_le hvu)).not_gt h
  · refine (ssubset_iff_of_subset (monotone_filter_right S fun _ _ hx => hx.trans h)).2 ?_
    exact ⟨u, mem_filter.2 ⟨hu, h⟩, fun hc => lt_irrefl u (mem_filter.1 hc).2⟩

theorem rankIn_injOn (S : Finset α) : Set.InjOn (rankIn S) S := by
  intro u hu v hv huv
  rcases lt_trichotomy u v with h | h | h
  · have := (rankIn_lt_rankIn_iff hu).2 h
    omega
  · exact h
  · have := (rankIn_lt_rankIn_iff hv).2 h
    omega

theorem rankIn_lt_card {S : Finset α} {u : α} (hu : u ∈ S) : rankIn S u < S.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ S)).2
    ⟨u, hu, fun hc => lt_irrefl u (mem_filter.1 hc).2⟩)

theorem image_rankIn (S : Finset α) : S.image (rankIn S) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (rankIn_lt_card hu)
  · rw [card_range, card_image_of_injOn (rankIn_injOn S)]

/-- The element of `S` of rank `j` has rank `j`. -/
theorem rankIn_orderEmbOfFin (S : Finset α) {k : ℕ} (h : S.card = k) (j : Fin k) :
    rankIn S (S.orderEmbOfFin h j) = j := by
  have hfilt : S.filter (fun v => v < S.orderEmbOfFin h j) =
      (univ.filter (fun i : Fin k => i < j)).image (S.orderEmbOfFin h) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, hxj⟩
      have hx' : x ∈ Set.range (S.orderEmbOfFin h) := by
        rw [range_orderEmbOfFin]
        exact hx
      obtain ⟨i, rfl⟩ := hx'
      exact ⟨i, (S.orderEmbOfFin h).lt_iff_lt.1 hxj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨orderEmbOfFin_mem S h i, (S.orderEmbOfFin h).lt_iff_lt.2 hi⟩
  unfold rankIn
  rw [hfilt, card_image_of_injective _ (S.orderEmbOfFin h).injective]
  have hIio : (univ.filter (fun i : Fin k => i < j)) = Iio j := by
    ext i
    simp
  rw [hIio, Fin.card_Iio]

end PosetLaws.Tools
