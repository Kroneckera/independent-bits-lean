/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Frequent increments of maps with bounded steps

Outline: `GUIDE.md` §1.14.

Let `φ` be an injective map from the box `{0, …, l}^d` to `Fin d → ℤ` whose increments along the
edges of the box are bounded by `L` in the sup norm. In each direction `j` there are
`l * (l + 1) ^ (d - 1)` edges and at most `(2L + 1) ^ d` values of the increment, so some increment
`u` occurs often. All values of `φ` lie in the box of radius `d * L * l` around `φ 0`, which has
`2 * (d * L * l) + 1` points per side; for large `l` the number of starting points of the increment
`u` exceeds `m` times the number of points of a face of this box. This is what the coefficient
bound for polynomials from many points of a box needs.

* `abs_apply_sub_apply_zero_le`: `|φ z i - φ 0 i| ≤ d * L * l`.
* `exists_frequent_increment`: the frequent increment in the direction `j`.
* `frequentIncrementSide d L m = m * (2L + 1) ^ d * (2 (d * L) + 1) ^ (d - 1) + 1`: every
  `l ≥ frequentIncrementSide d L m` is large enough (`frequentIncrementSide_spec`).
-/

@[expose] public section

open Finset

variable {d l L m : ℕ} {φ : (Fin d → ℕ) → Fin d → ℤ}

/-- A map with steps at most `L` moves by at most `d * L * l` on the box `{0, …, l}^d`. -/
theorem abs_apply_sub_apply_zero_le
    (hφ : ∀ z, (∀ i, z i ≤ l) → ∀ j, z j < l → ∀ i, |φ (z + Pi.single j 1) i - φ z i| ≤ L)
    {z : Fin d → ℕ} (hz : ∀ i, z i ≤ l) (i : Fin d) : |φ z i - φ 0 i| ≤ (d * L * l : ℕ) := by
  have key : ∀ n, ∀ z : Fin d → ℕ, (∀ i, z i ≤ l) → ∑ i, z i = n →
      |φ z i - φ 0 i| ≤ (n * L : ℕ) := fun n => by
    induction n with
    | zero =>
      intro z _ hn
      have h0 : z = 0 := funext fun i => sum_eq_zero_iff.1 hn i (mem_univ i)
      simp [h0]
    | succ n ih =>
      intro z hz hn
      obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, z j ≠ 0 := by
        by_contra! h
        rw [sum_eq_zero h] at hn
        lia
      -- `z` is the end of an edge in the direction `j` that starts at `w`
      obtain ⟨w, rfl⟩ : ∃ w : Fin d → ℕ, z = w + Pi.single j 1 :=
        ⟨z - Pi.single j 1, funext fun i => by
          obtain rfl | hi := eq_or_ne i j
          · simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)]
          · simp [hi]⟩
      have hw : ∀ i, w i ≤ l := fun i => (Nat.le_add_right _ _).trans (hz i)
      have hwj : w j < l := Nat.lt_of_succ_le (by simpa using hz j)
      have hsum : ∑ i, w i = n := by
        simpa [sum_add_distrib] using hn
      have h1 := abs_le.1 (ih w hw hsum)
      have h2 := abs_le.1 (hφ w hw j hwj i)
      rw [add_one_mul, Nat.cast_add]
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  refine (key _ z hz rfl).trans (Nat.cast_le.2 ?_)
  calc (∑ i, z i) * L ≤ (∑ _i : Fin d, l) * L := by
        gcongr with i
        exact hz i
    _ = d * L * l := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- The number of the edges in the direction `j` of the box `{0, …, l}^d`. -/
theorem card_filter_apply_lt_box (l : ℕ) (j : Fin d) :
    #{z ∈ Fintype.piFinset fun _ : Fin d => range (l + 1) | z j < l} = l * (l + 1) ^ (d - 1) := by
  have h : {z ∈ Fintype.piFinset fun _ : Fin d => range (l + 1) | z j < l} =
      Fintype.piFinset fun i => if i = j then range l else range (l + 1) := by
    ext z
    simp only [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h i => ?_, fun h => ⟨fun i => ?_, by simpa using h j⟩⟩
    · split_ifs with hi
      · exact mem_range.2 (hi ▸ h.2)
      · exact h.1 i
    · have hi := h i
      split_ifs at hi
      · exact mem_range.2 ((mem_range.1 hi).trans (Nat.lt_succ_self l))
      · exact hi
  rw [h, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl, card_range,
    prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi), card_range], prod_const,
    card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

/-- **A frequent increment.** Let `φ` be injective on the box `{0, …, l}^d`, with increments along
the edges at most `L` in the sup norm, and let
`(2L + 1) ^ d * (m * (2 (d L l) + 1) ^ (d - 1)) < l * (l + 1) ^ (d - 1)`. Then for each direction
`j` there is an increment `u`, at most `L` in the sup norm, that occurs at the starting points `y`
of a set `S` of more than `m * (2 (d L l) + 1) ^ (d - 1)` values of `φ`, all of them in the box of
radius `d L l` around `φ 0`. -/
theorem exists_frequent_increment (hinj : Set.InjOn φ {z | ∀ i, z i ≤ l})
    (hφ : ∀ z, (∀ i, z i ≤ l) → ∀ j, z j < l → ∀ i, |φ (z + Pi.single j 1) i - φ z i| ≤ L)
    (hl : (2 * L + 1) ^ d * (m * (2 * (d * L * l) + 1) ^ (d - 1)) < l * (l + 1) ^ (d - 1))
    (j : Fin d) :
    ∃ u : Fin d → ℤ, (∀ i, |u i| ≤ L) ∧ ∃ S : Finset (Fin d → ℤ),
      m * (2 * (d * L * l) + 1) ^ (d - 1) < #S ∧
      ∀ y ∈ S, (∀ i, |y i - φ 0 i| ≤ (d * L * l : ℕ)) ∧
        ∃ z, (∀ i, z i ≤ l) ∧ z j < l ∧ φ z = y ∧ φ (z + Pi.single j 1) = y + u := by
  set B := {z ∈ Fintype.piFinset fun _ : Fin d => range (l + 1) | z j < l} with hB
  have hmem : ∀ z ∈ B, (∀ i, z i ≤ l) ∧ z j < l := fun z hz => by
    rw [hB, mem_filter, Fintype.mem_piFinset] at hz
    exact ⟨fun i => Nat.lt_succ_iff.1 (mem_range.1 (hz.1 i)), hz.2⟩
  have hmaps : ∀ z ∈ B, φ (z + Pi.single j 1) - φ z ∈
      Fintype.piFinset fun _ : Fin d => Icc (-(L : ℤ)) L := fun z hz =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (hφ z (hmem z hz).1 j (hmem z hz).2 i))
  have hcard : #(Fintype.piFinset fun _ : Fin d => Icc (-(L : ℤ)) L) = (2 * L + 1) ^ d := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    lia
  obtain ⟨u, hu, hlt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (by rwa [hcard, card_filter_apply_lt_box] : _ * (m * (2 * (d * L * l) + 1) ^ (d - 1)) < #B)
  refine ⟨u, fun i => abs_le.2 (mem_Icc.1 (Fintype.mem_piFinset.1 hu i)),
    {z ∈ B | φ (z + Pi.single j 1) - φ z = u}.image φ, ?_, fun y hy => ?_⟩
  · rwa [card_image_of_injOn]
    exact hinj.mono fun z hz => (hmem z (mem_filter.1 hz).1).1
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨hzB, hzu⟩ := mem_filter.1 hz
    exact ⟨abs_apply_sub_apply_zero_le hφ (hmem z hzB).1, z, (hmem z hzB).1, (hmem z hzB).2, rfl,
      (sub_eq_iff_eq_add'.1 hzu)⟩

/-- A side `l` of the box for which frequent increments occur more than
`m * (2 (d L l) + 1) ^ (d - 1)` times. -/
def frequentIncrementSide (d L m : ℕ) : ℕ :=
  m * (2 * L + 1) ^ d * (2 * (d * L) + 1) ^ (d - 1) + 1

/-- The definition of `frequentIncrementSide`. -/
theorem frequentIncrementSide_def (d L m : ℕ) :
    frequentIncrementSide d L m = m * (2 * L + 1) ^ d * (2 * (d * L) + 1) ^ (d - 1) + 1 :=
  rfl

/-- Every `l ≥ frequentIncrementSide d L m` satisfies the hypothesis of
`exists_frequent_increment`. -/
theorem frequentIncrementSide_spec (hl : frequentIncrementSide d L m ≤ l) :
    (2 * L + 1) ^ d * (m * (2 * (d * L * l) + 1) ^ (d - 1)) < l * (l + 1) ^ (d - 1) := by
  have hl1 : 1 ≤ l := (Nat.le_add_left 1 _).trans hl
  have hside : 2 * (d * L * l) + 1 ≤ (2 * (d * L) + 1) * l :=
    calc 2 * (d * L * l) + 1 ≤ 2 * (d * L * l) + l := Nat.add_le_add_left hl1 _
      _ = (2 * (d * L) + 1) * l := by ring
  calc (2 * L + 1) ^ d * (m * (2 * (d * L * l) + 1) ^ (d - 1))
      ≤ (2 * L + 1) ^ d * (m * ((2 * (d * L) + 1) * l) ^ (d - 1)) := by gcongr
    _ = m * (2 * L + 1) ^ d * (2 * (d * L) + 1) ^ (d - 1) * l ^ (d - 1) := by
        rw [mul_pow]
        ring
    _ < l * l ^ (d - 1) := Nat.mul_lt_mul_of_pos_right hl (pow_pos hl1 _)
    _ ≤ l * (l + 1) ^ (d - 1) := by
        gcongr
        exact Nat.le_succ l
