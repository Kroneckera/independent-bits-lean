/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.FloorRoof

/-!
# Roads and ferries: the same base and the same floor

Networks with hyperedges ("ferries") on three terminals have the laws `hyperLaws (Fin 3)`, which are
the laws in `cubicRegion`; the limits of the laws of bond networks ("roads") are the body
`bondClosure (Fin 3)`.

* `hyperLaws_eq_setOf_floor`: a law is the law of a network with hyperedges if and only if it lies
  over the same base as the body, not below the floor of the body, and its height is at most the
  least connection probability.
* `exists_lawOver_mem_hyperLaws_notMem_bondClosure`: over every point of the open base there are
  laws of networks with hyperedges above the roof of the body.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {P : Fin 3 → ℝ} {μ : Setoid (Fin 3) → ℝ} {w : ℝ}

/-- The sum of the three products of two numbers, beginning at the index `i`. -/
private theorem sum_mul_rotate (x : Fin 3 → ℝ) (i : Fin 3) :
    x i * x (i + 1) + x i * x (i + 2) + x (i + 1) * x (i + 2) =
      x 0 * x 1 + x 0 * x 2 + x 1 * x 2 := by
  fin_cases i
  · rfl
  · change x 1 * x 2 + x 1 * x 0 + x 2 * x 0 = _
    ring
  · change x 2 * x 0 + x 2 * x 1 + x 0 * x 1 = _
    ring

/-- Every law in `cubicRegion` lies over the base of the body. -/
theorem pairProb_mem_bodyBase_of_mem_cubicRegion (hμ : μ ∈ cubicRegion) :
    pairProb μ ∈ bodyBase := by
  obtain ⟨h0, hsum, hH, -⟩ := mem_cubicRegion_iff.1 hμ
  intro i
  obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
  rw [← sum_mul_rotate (fun i => μ (alone i)) i] at hH
  rw [sum_setoid_fin_three_of_ne μ h01 h02 h12] at hsum
  simp only [pairProb_def]
  refine ⟨⟨add_nonneg (h0 _) (h0 _), ?_⟩, ?_⟩
  · linarith [h0 ⊥, h0 (alone (i + 1)), h0 (alone (i + 2))]
  · have h1 := mul_nonneg (h0 (alone i))
      (add_nonneg (add_nonneg (h0 ⊤) (h0 (alone (i + 1)))) (h0 (alone (i + 2))))
    have h2 : μ ⊥ = 1 - μ ⊤ - μ (alone i) - μ (alone (i + 1)) - μ (alone (i + 2)) := by linarith
    rw [h2] at hH
    linarith [h0 (alone i)]

/-- **The floor is the floor for hyperedges, too.** A law belongs to `cubicRegion` if and only if it
lies over the base, not below the floor of the body, and its height is at most the least connection
probability. -/
theorem lawOver_mem_cubicRegion_iff (hP : P ∈ bodyBase) :
    lawOver P w ∈ cubicRegion ↔ w ∈ Set.Icc (bodyFloor P) (univ.inf' univ_nonempty P) := by
  by_cases hP' : P ∈ openBodyBase
  · constructor
    · intro h
      rw [bodyFloor_eq_min hP']
      exact ⟨min_le_of_lawOver_mem_cubicRegion hP' h,
        (lawOver_nonneg_iff.1 (mem_cubicRegion_iff.1 h).1).2⟩
    · rintro ⟨h1, h2⟩
      rw [bodyFloor_eq_min hP'] at h1
      have h3 : minHeight P < w :=
        (lt_min (starHeight_mem_Ioo hP').1 (triangleHeight_mem_Ioo hP').1).trans_le h1
      have h4 : max 0 ((∑ i, P i - 1) / 2) < w := h3
      rw [max_lt_iff] at h4
      refine (mem_cubicRegion_iff_isolProb_or_connProb (lawOver_nonneg_iff.2 ⟨h3.le, h2⟩)
        (sum_lawOver P w) (by rw [lawOver_bot]; linarith) (by rw [lawOver_top]; exact h4.1)).2 ?_
      rcases min_le_iff.1 h1 with h | h
      · right
        rw [prod_connProb_eq]
        simp only [← pairProb_def]
        rw [pairProb_lawOver, lawOver_top]
        exact (Real.sqrt_le_left h4.1.le).1 h
      · left
        rw [← Fin.prod_univ_three (isolProb _)]
        exact not_lt.1 fun hlt =>
          ((sq_bot_lt_prod_isolProb_iff hP' ⟨h3.le, h2⟩).1 hlt).not_ge h
  · -- outside the open base only the height of the star is left
    obtain ⟨i, hi⟩ := (notMem_openBodyBase_iff hP).1 hP'
    have hS : starHeight P = P i := by
      rw [starHeight, Fin.prod_univ_three_rotate P i, mul_assoc, hi, Real.sqrt_mul_self (hP i).1.1]
    rw [bodyFloor_eq_starHeight hP hP', hS]
    constructor
    · intro h
      have hw := (lawOver_nonneg_iff.1 (mem_cubicRegion_iff.1 h).1).2
      refine ⟨?_, hw⟩
      have h0 := (mem_cubicRegion_iff.1 h).2.2.1
      have h1 := (mem_cubicRegion_iff.1 h).1 ⊤
      rw [← sum_mul_rotate (fun i => lawOver P w (alone i)) i, lawOver_bot, lawOver_top,
        Fin.sum_univ_three_rotate P i] at h0
      simp only [lawOver_alone] at h0
      rw [lawOver_top] at h1
      have h2 := (le_inf'_iff _ _).1 hw i (mem_univ i)
      have h3 := (le_inf'_iff _ _).1 hw (i + 1) (mem_univ _)
      have h4 := (le_inf'_iff _ _).1 hw (i + 2) (mem_univ _)
      -- Harris' inequality at the root `i`
      have h5 : 0 ≤ (P i - w) * (P (i + 1) + P (i + 2) - w) :=
        mul_nonneg (sub_nonneg.2 h2) (by linarith)
      linarith
    · rintro ⟨h1, h2⟩
      have h3 : w = starHeight P := by
        rw [hS]
        exact le_antisymm ((le_inf'_iff _ _).1 h2 i (mem_univ i)) h1
      exact bondClosure_subset_cubicRegion ((lawOver_mem_bondClosure_iff_of_notMem hP hP').2 h3)

/-- **Roads and ferries.** The laws of networks with hyperedges on three terminals are the laws over
the base of the body whose height lies between the floor of the body and the least connection
probability. -/
theorem hyperLaws_eq_setOf_floor : hyperLaws (Fin 3) =
    {μ | ∃ P ∈ bodyBase, ∃ w ∈ Set.Icc (bodyFloor P) (univ.inf' univ_nonempty P),
      μ = lawOver P w} := by
  rw [hyperLaws_fin_three]
  ext μ
  constructor
  · intro h
    have hsum := (mem_cubicRegion_iff.1 h).2.1
    have hP := pairProb_mem_bodyBase_of_mem_cubicRegion h
    exact ⟨_, hP, _, (lawOver_mem_cubicRegion_iff hP).1 (by rwa [lawOver_pairProb hsum]),
      (lawOver_pairProb hsum).symm⟩
  · rintro ⟨P, hP, w, hw, rfl⟩
    exact (lawOver_mem_cubicRegion_iff hP).2 hw

/-- **With hyperedges the roof is higher everywhere.** Over every point of the open base every
height above the roof of the body, up to the least connection probability, belongs to a network with
hyperedges and to no limit of bond networks; and there are such heights. -/
theorem exists_lawOver_mem_hyperLaws_notMem_bondClosure (hP : P ∈ openBodyBase) :
    bodyRoof P < univ.inf' univ_nonempty P ∧
      ∀ w ∈ Set.Ioc (bodyRoof P) (univ.inf' univ_nonempty P),
        lawOver P w ∈ hyperLaws (Fin 3) ∧ lawOver P w ∉ bondClosure (Fin 3) := by
  have hP' := openBodyBase_subset_bodyBase hP
  refine ⟨(lt_inf'_iff _).2 fun i _ => bodyRoof_lt_pairProb hP i, fun w hw => ⟨?_, fun h => ?_⟩⟩
  · rw [hyperLaws_fin_three, lawOver_mem_cubicRegion_iff hP']
    exact ⟨((isLeast_bodyFloor hP').2 (isGreatest_bodyRoof hP').1).trans hw.1.le, hw.2⟩
  · exact hw.1.not_ge ((isGreatest_bodyRoof hP').2 h)

end Percolation
