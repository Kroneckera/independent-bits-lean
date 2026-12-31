/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.Moves

/-!
# The triangle with given connection probabilities

Let `P` be a point of the open base. The law `lawOver P w` has five positive masses exactly when `w`
lies strictly between `minHeight P = max 0 ((∑ P i - 1) / 2)` and the least `P i`
(`lawOver_pos_iff`); the height of the star over `P` lies there (`starHeight_mem_Ioo`).

* `triangleHeight_mem_Ioo`, `sq_bot_eq_prod_isolProb_iff`: in this interval there is exactly one
  height, `triangleHeight P`, at which the mass `o` at `⊥` and the isolation probabilities `Iᵢ`
  satisfy `o ^ 2 = I₀ * I₁ * I₂`.
* `sq_bot_lt_prod_isolProb_iff`, `prod_isolProb_lt_sq_bot_iff`: below this height `o ^ 2` is
  smaller than the product, and above it `o ^ 2` is larger.
* `exists_triangleLaw_eq_lawOver_iff`: `lawOver P w` is the law of a triangle whose three edges have
  probabilities in `(0, 1)` if and only if `w = triangleHeight P`.

The function `o ^ 2 - I₀ * I₁ * I₂` crosses zero only upwards: this is the elementary inequality
`prod_add_lt_sq_add` for positive numbers.

The definitions of `minHeight` and `triangleHeight` are in `Percolation.ThreePoint.Body.Defs`,
imported through `Percolation.ThreePoint.Body.Moves`.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {P : Fin 3 → ℝ} {w : ℝ}

/-! ### The heights with positive masses -/

/-- The heights with five positive masses form an open interval. -/
theorem lawOver_pos_iff :
    (∀ π, 0 < lawOver P w π) ↔ w ∈ Set.Ioo (minHeight P) (univ.inf' univ_nonempty P) := by
  rw [Set.mem_Ioo, minHeight, max_lt_iff, lt_inf'_iff]
  constructor
  · intro h
    have hb := h ⊥
    have ht := h ⊤
    rw [lawOver_bot] at hb
    rw [lawOver_top] at ht
    refine ⟨⟨ht, by linarith⟩, fun i _ => ?_⟩
    have := h (alone i)
    rw [lawOver_alone] at this
    linarith
  · rintro ⟨⟨h0, h1⟩, h2⟩ π
    rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
    · rw [lawOver_bot]
      linarith
    · rwa [lawOver_top]
    · rw [lawOver_alone]
      linarith [h2 i (mem_univ i)]

/-- The heights with nonnegative masses form the closed interval with the same ends. -/
theorem lawOver_nonneg_iff :
    (∀ π, 0 ≤ lawOver P w π) ↔ w ∈ Set.Icc (minHeight P) (univ.inf' univ_nonempty P) := by
  rw [Set.mem_Icc, minHeight, max_le_iff, le_inf'_iff]
  constructor
  · intro h
    have hb := h ⊥
    have ht := h ⊤
    rw [lawOver_bot] at hb
    rw [lawOver_top] at ht
    refine ⟨⟨ht, by linarith⟩, fun i _ => ?_⟩
    have := h (alone i)
    rw [lawOver_alone] at this
    linarith
  · rintro ⟨⟨h0, h1⟩, h2⟩ π
    rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
    · rw [lawOver_bot]
      linarith
    · rwa [lawOver_top]
    · rw [lawOver_alone]
      linarith [h2 i (mem_univ i)]

/-- The star over a point of the open base has five positive masses. -/
theorem starHeight_mem_Ioo (hP : P ∈ openBodyBase) :
    starHeight P ∈ Set.Ioo (minHeight P) (univ.inf' univ_nonempty P) :=
  lawOver_pos_iff.1 <| (pairProb_mem_openBodyBase_iff
    (bondLaws_subset_bondClosure _ (lawOver_starHeight_mem_bondLaws hP))).1 <| by
      rwa [pairProb_lawOver]

/-! ### One zero -/

/-- **The function can cross zero only upwards.** Let `o ≥ 0`, `h > 0` and `Iᵢ ≥ o + h`. If
`I₀ * I₁ * I₂ ≤ o ^ 2`, then `(I₀ + h) * (I₁ + h) * (I₂ + h) < (o + 2 * h) ^ 2`. -/
theorem prod_add_lt_sq_add {o h : ℝ} {I : Fin 3 → ℝ} (ho : 0 ≤ o) (hh : 0 < h)
    (hI : ∀ i, o + h ≤ I i) (hle : ∏ i, I i ≤ o ^ 2) : ∏ i, (I i + h) < (o + 2 * h) ^ 2 := by
  have hoh : 0 < o + h := by linarith
  have h1 : (∏ i, (I i + h)) * (o + h) ^ 3 ≤ (∏ i, I i) * (o + 2 * h) ^ 3 := by
    have h2 : ∏ i, ((I i + h) * (o + h)) ≤ ∏ i, (I i * (o + 2 * h)) := by
      refine prod_le_prod₀ (fun i _ => mul_nonneg (by linarith [hI i]) hoh.le) fun i _ => ?_
      nlinarith [mul_nonneg hh.le (sub_nonneg.2 (hI i))]
    simpa [prod_mul_distrib] using h2
  have h3 : o ^ 2 * (o + 2 * h) < (o + h) ^ 3 := by
    have h4 : (o + h) ^ 3 - o ^ 2 * (o + 2 * h) = o ^ 2 * h + 3 * o * h ^ 2 + h ^ 3 := by ring
    have h5 : 0 < o ^ 2 * h + 3 * o * h ^ 2 + h ^ 3 := by positivity
    linarith
  refine lt_of_mul_lt_mul_right (a := (o + h) ^ 3) ?_ (by positivity)
  calc (∏ i, (I i + h)) * (o + h) ^ 3 ≤ (∏ i, I i) * (o + 2 * h) ^ 3 := h1
    _ ≤ o ^ 2 * (o + 2 * h) ^ 3 := by gcongr
    _ = (o + 2 * h) ^ 2 * (o ^ 2 * (o + 2 * h)) := by ring
    _ < (o + 2 * h) ^ 2 * (o + h) ^ 3 := by gcongr

/-- If `I₀ * I₁ * I₂ ≤ o ^ 2` for the law over `P` with the height `v`, then the strict inequality
holds for every larger height `w` at which the masses are nonnegative. -/
theorem prod_isolProb_lt_sq_bot_of_lt {v : ℝ} (hv : minHeight P ≤ v) (hvw : v < w)
    (hw : w ≤ univ.inf' univ_nonempty P)
    (h : ∏ i, isolProb (lawOver P v) i ≤ lawOver P v ⊥ ^ 2) :
    ∏ i, isolProb (lawOver P w) i < lawOver P w ⊥ ^ 2 := by
  have h1 : (∑ i, P i - 1) / 2 ≤ v := (le_max_right _ _).trans hv
  have hP : ∀ i, w ≤ P i := fun i => (le_inf'_iff _ _).1 hw i (mem_univ i)
  have hlt := prod_add_lt_sq_add (o := lawOver P v ⊥) (h := w - v)
    (I := fun i => isolProb (lawOver P v) i) (by rw [lawOver_bot]; linarith) (sub_pos.2 hvw)
    (fun i => by rw [lawOver_bot, isolProb_lawOver]; linarith [hP i]) h
  have e1 : ∀ i, isolProb (lawOver P w) i = isolProb (lawOver P v) i + (w - v) := fun i => by
    rw [isolProb_lawOver, isolProb_lawOver]
    ring
  have e2 : lawOver P w ⊥ = lawOver P v ⊥ + 2 * (w - v) := by
    rw [lawOver_bot, lawOver_bot]
    ring
  simpa only [e1, e2] using hlt

/-- In terms of the five masses, `o ^ 2 - I₀ * I₁ * I₂` is `o * (o * w - ∑ xᵢ * xⱼ) - x₀ * x₁ * x₂`
for every law over `P`. -/
private theorem sq_bot_sub_prod_isolProb (P : Fin 3 → ℝ) (w : ℝ) :
    lawOver P w ⊥ ^ 2 - ∏ i, isolProb (lawOver P w) i = lawOver P w ⊥ * (lawOver P w ⊥ * w -
      ((P 0 - w) * (P 1 - w) + (P 0 - w) * (P 2 - w) + (P 1 - w) * (P 2 - w))) -
        (P 0 - w) * (P 1 - w) * (P 2 - w) := by
  have h := sq_sub_prod_eq_of_sum_eq_one (a := lawOver P w ⊥) (b := w) (x := fun i => P i - w)
    (by rw [lawOver_bot, Fin.sum_univ_three, Fin.sum_univ_three]; ring)
  rw [← h]
  simp only [isolProb_fin_three, lawOver_alone]

/-- The triangle height is a zero of `o ^ 2 - I₀ * I₁ * I₂` with five positive masses. -/
private theorem triangleHeight_spec (hP : P ∈ openBodyBase) :
    triangleHeight P ∈ Set.Ioo (minHeight P) (univ.inf' univ_nonempty P) ∧
      ∏ i, isolProb (lawOver P (triangleHeight P)) i = lawOver P (triangleHeight P) ⊥ ^ 2 := by
  have hcont : Continuous fun w => lawOver P w ⊥ ^ 2 - ∏ i, isolProb (lawOver P w) i := by
    simp only [lawOver_bot, isolProb_lawOver]
    fun_prop
  obtain ⟨hS1, hS2⟩ := starHeight_mem_Ioo hP
  have hlt := hS1.trans hS2
  -- the function is negative at the lower end
  have hlow : lawOver P (minHeight P) ⊥ ^ 2 - ∏ i, isolProb (lawOver P (minHeight P)) i < 0 := by
    have hx : ∀ i, 0 < P i - minHeight P := fun i =>
      sub_pos.2 (hlt.trans_le (inf'_le _ (mem_univ i)))
    have h0 : 0 ≤ lawOver P (minHeight P) ⊥ := by
      rw [lawOver_bot]
      linarith [le_max_right 0 ((∑ i, P i - 1) / 2), minHeight.eq_1 P]
    have h1 : lawOver P (minHeight P) ⊥ * minHeight P = 0 := by
      rw [lawOver_bot]
      rcases max_choice 0 ((∑ i, P i - 1) / 2) with h | h
      · rw [minHeight, h, mul_zero]
      · rw [minHeight, h]
        ring
    rw [sq_bot_sub_prod_isolProb, h1]
    have p1 := mul_pos (hx 0) (hx 1)
    have p2 := mul_pos (hx 0) (hx 2)
    have p3 := mul_pos (hx 1) (hx 2)
    have p4 := mul_pos p1 (hx 2)
    have p5 := mul_nonneg h0 (add_pos (add_pos p1 p2) p3).le
    linarith
  -- and positive at the upper end
  have hhigh : 0 < lawOver P (univ.inf' univ_nonempty P) ⊥ ^ 2 -
      ∏ i, isolProb (lawOver P (univ.inf' univ_nonempty P)) i := by
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty P
    rw [hi]
    obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
    have h1 := (hP i).2
    have hj := (hP (i + 1)).1
    have hk := (hP (i + 2)).1
    have hb : lawOver P (P i) ⊥ = 1 + P i - P (i + 1) - P (i + 2) := by
      rw [lawOver_bot, Fin.sum_univ_three_rotate P i]
      ring
    have hb0 : 0 < lawOver P (P i) ⊥ := by
      rw [hb]
      linarith [mul_pos (sub_pos.2 hj.2) (sub_pos.2 hk.2)]
    have he : lawOver P (P i) ⊥ ^ 2 - ∏ l, isolProb (lawOver P (P i)) l =
        lawOver P (P i) ⊥ * (P i - P (i + 1) * P (i + 2)) := by
      rw [Fin.prod_univ_three_rotate _ i, isolProb_lawOver, isolProb_lawOver, isolProb_lawOver, hb,
        Fin.sum_univ_three_rotate P i]
      ring
    rw [he]
    exact mul_pos hb0 (sub_pos.2 h1)
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Ioo hlt.le hcont.continuousOn ⟨hlow, hhigh⟩
  have ht' := (sub_eq_zero.1 ht).symm
  have hleast : IsLeast {w | w ∈ Set.Icc (minHeight P) (univ.inf' univ_nonempty P) ∧
      ∏ i, isolProb (lawOver P w) i ≤ lawOver P w ⊥ ^ 2} t :=
    ⟨⟨⟨ht1.le, ht2.le⟩, ht'.le⟩, fun v hv => not_lt.1 fun hvt =>
      (prod_isolProb_lt_sq_bot_of_lt hv.1.1 hvt ht2.le hv.2).ne ht'⟩
  rw [triangleHeight, hleast.csInf_eq]
  exact ⟨⟨ht1, ht2⟩, ht'⟩

/-- The law over `P` with the height `triangleHeight P` has five positive masses. -/
theorem triangleHeight_mem_Ioo (hP : P ∈ openBodyBase) :
    triangleHeight P ∈ Set.Ioo (minHeight P) (univ.inf' univ_nonempty P) :=
  (triangleHeight_spec hP).1

/-- **Above the triangle** `I₀ * I₁ * I₂ < o ^ 2`, and only there. -/
theorem prod_isolProb_lt_sq_bot_iff (hP : P ∈ openBodyBase)
    (hw : w ∈ Set.Icc (minHeight P) (univ.inf' univ_nonempty P)) :
    ∏ i, isolProb (lawOver P w) i < lawOver P w ⊥ ^ 2 ↔ triangleHeight P < w := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := triangleHeight_spec hP
  refine ⟨fun h => lt_of_not_ge fun hle => ?_, fun h =>
    prod_isolProb_lt_sq_bot_of_lt h1.le h hw.2 h3.le⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact h.ne h3
  · exact (prod_isolProb_lt_sq_bot_of_lt hw.1 hlt h2.le h.le).ne h3

/-- **The triangle over `P`** has the only height at which `o ^ 2 = I₀ * I₁ * I₂`. -/
theorem sq_bot_eq_prod_isolProb_iff (hP : P ∈ openBodyBase)
    (hw : w ∈ Set.Icc (minHeight P) (univ.inf' univ_nonempty P)) :
    lawOver P w ⊥ ^ 2 = ∏ i, isolProb (lawOver P w) i ↔ w = triangleHeight P := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := triangleHeight_spec hP
  refine ⟨fun h => ?_, fun h => h ▸ h3.symm⟩
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · exact ((prod_isolProb_lt_sq_bot_iff hP hw).2 hlt).ne' h
  · exact (prod_isolProb_lt_sq_bot_of_lt hw.1 hlt h2.le h.ge).ne h3

/-- **Below the triangle** `o ^ 2 < I₀ * I₁ * I₂`, and only there. -/
theorem sq_bot_lt_prod_isolProb_iff (hP : P ∈ openBodyBase)
    (hw : w ∈ Set.Icc (minHeight P) (univ.inf' univ_nonempty P)) :
    lawOver P w ⊥ ^ 2 < ∏ i, isolProb (lawOver P w) i ↔ w < triangleHeight P := by
  have h1 := prod_isolProb_lt_sq_bot_iff hP hw
  have h2 := sq_bot_eq_prod_isolProb_iff hP hw
  exact ⟨fun h => (not_lt.1 fun h' => (h1.2 h').not_gt h).lt_of_ne fun h' => h.ne (h2.2 h'),
    fun h => (not_lt.1 fun h' => (h1.1 h').not_gt h).lt_of_ne fun h' => h.ne (h2.1 h')⟩

/-- **The laws of triangles.** Over a point of the open base exactly one law is the law of a
triangle whose three edges have probabilities in `(0, 1)`: that of the height
`triangleHeight P`. -/
theorem exists_triangleLaw_eq_lawOver_iff (hP : P ∈ openBodyBase) :
    (∃ r : Fin 3 → ℝ, (∀ i, r i ∈ Set.Ioo 0 1) ∧ triangleLaw r = lawOver P w) ↔
      w = triangleHeight P := by
  constructor
  · rintro ⟨r, hr, h⟩
    have hb : lawOver P w ⊥ ^ 2 = ∏ i, isolProb (lawOver P w) i := by
      simp only [← h, triangleLaw_bot, isolProb_triangleLaw, Fin.prod_univ_three]
      simp only [Fin.isValue, Fin.reduceAdd]
      ring
    have hpos : ∀ π, 0 < lawOver P w π := by
      rw [← h]
      refine (pairProb_mem_openBodyBase_iff ?_).1 (by rwa [h, pairProb_lawOver])
      exact bondLaws_subset_bondClosure _ (boundedBondLaws_subset_bondLaws _ _
        (triangleLaw_mem_boundedBondLaws fun i => Set.Ioo_subset_Icc_self (hr i)))
    exact (sq_bot_eq_prod_isolProb_iff hP (Set.Ioo_subset_Icc_self (lawOver_pos_iff.1 hpos))).1 hb
  · rintro rfl
    obtain ⟨h1, h3⟩ := triangleHeight_spec hP
    have hpos := lawOver_pos_iff.2 h1
    set μ := lawOver P (triangleHeight P) with hμ
    have hm : ∏ i, (μ ⊥ + μ (alone i)) = μ ⊥ ^ 2 * 1 := by
      rw [mul_one, ← h3]
      exact prod_congr rfl fun i _ => (isolProb_fin_three μ i).symm
    obtain ⟨e1, e2⟩ := triangleLaw_coords (hpos ⊥) (fun i => (hpos (alone i)).le) hm
    refine ⟨fun i => μ (alone i) / (μ ⊥ + μ (alone i)), fun i => ⟨?_, ?_⟩, ?_⟩
    · exact div_pos (hpos _) (add_pos (hpos _) (hpos _))
    · rw [div_lt_one (add_pos (hpos _) (hpos _))]
      linarith [hpos ⊥]
    · refine eq_of_isolProb (by rw [sum_triangleLaw, hμ, sum_lawOver]) (by rw [e1, div_one])
        fun i => ?_
      rw [e2, div_one, isolProb_fin_three]

/-- The law over `P` with the height of the triangle is the law of a bond network. -/
theorem lawOver_triangleHeight_mem_bondLaws (hP : P ∈ openBodyBase) :
    lawOver P (triangleHeight P) ∈ bondLaws (Fin 3) := by
  obtain ⟨r, hr, h⟩ := (exists_triangleLaw_eq_lawOver_iff hP).2 rfl
  rw [← h]
  exact boundedBondLaws_subset_bondLaws _ _
    (triangleLaw_mem_boundedBondLaws fun i => Set.Ioo_subset_Icc_self (hr i))

end Percolation
