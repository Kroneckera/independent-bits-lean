/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic

/-!
# Hit probabilities of suppressed edges

For the list of suppressed queries we track the total weight and, for each mark, the product of
its miss probabilities. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteTrigger

section PortProbs

variable {m : ℕ} {E : Type*}

/-- Sum of rates `p e` of suppressed large queries recorded in `U`. -/
def largeWeightSum (p : E → ℝ) (U : List (E × Fin m)) : ℝ :=
  (U.map fun x => p x.1).sum

/-- The empty suppressed list has weight zero. -/
@[simp]
theorem largeWeightSum_nil (p : E → ℝ) : largeWeightSum p ([] : List (E × Fin m)) = 0 := rfl

/-- A suppressed query contributes its bias to the total weight. -/
@[simp]
theorem largeWeightSum_cons (p : E → ℝ) (e : E) (i : Fin m) (U : List (E × Fin m)) :
    largeWeightSum p ((e, i) :: U) = p e + largeWeightSum p U := rfl

/-- The total suppressed weight is nonnegative. -/
theorem largeWeightSum_nonneg {p : E → ℝ} (hp : IsBias p) (U : List (E × Fin m)) :
    0 ≤ largeWeightSum p U := by
  induction U with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [largeWeightSum_cons]; exact add_nonneg (hp x.1).1 ih

/-- Product `∏_{(e, i) ∈ U} (1 - p e)` of miss probabilities of suppressed edges tagged `i`. -/
def portMissProb (p : E → ℝ) (U : List (E × Fin m)) (i : Fin m) : ℝ :=
  ((U.filter fun x => decide (x.2 = i)).map fun x => 1 - p x.1).prod

/-- Probability `s_i(U) = 1 - portMissProb p U i` that some suppressed edge tagged `i` opens. -/
def portHitProb (p : E → ℝ) (U : List (E × Fin m)) (i : Fin m) : ℝ :=
  1 - portMissProb p U i

/-- Every port is missed by the empty list. -/
@[simp]
theorem portMissProb_nil (p : E → ℝ) (i : Fin m) :
    portMissProb p ([] : List (E × Fin m)) i = 1 := rfl

/-- A query at this port multiplies its miss probability by the failure rate. -/
theorem portMissProb_cons_eq (p : E → ℝ) (e : E) (i : Fin m) (U : List (E × Fin m)) :
    portMissProb p ((e, i) :: U) i = (1 - p e) * portMissProb p U i := by
  simp [portMissProb]

/-- A query at another port does not affect this miss probability. -/
theorem portMissProb_cons_ne (p : E → ℝ) (e : E) {i j : Fin m} (hji : j ≠ i)
    (U : List (E × Fin m)) :
    portMissProb p ((e, j) :: U) i = portMissProb p U i := by
  simp [portMissProb, hji]

/-- The miss probability belongs to the unit interval. -/
theorem portMissProb_mem_Icc {p : E → ℝ} (hp : IsBias p) (U : List (E × Fin m)) (i : Fin m) :
    portMissProb p U i ∈ Set.Icc (0 : ℝ) 1 := by
  induction U with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.2 = i
    · subst h
      rw [portMissProb_cons_eq]
      exact ⟨mul_nonneg (sub_nonneg.2 (hp x.1).2) ih.1,
        (mul_le_of_le_one_left ih.1 (by linarith [(hp x.1).1])).trans ih.2⟩
    · rw [portMissProb_cons_ne p x.1 h]; exact ih

/-- The hit probability belongs to the unit interval. -/
theorem portHitProb_mem_Icc {p : E → ℝ} (hp : IsBias p) (U : List (E × Fin m)) (i : Fin m) :
    portHitProb p U i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := portMissProb_mem_Icc hp U i
  exact ⟨by unfold portHitProb; linarith [h.2], by unfold portHitProb; linarith [h.1]⟩

end PortProbs

/-- The total suppressed weight bounds each port hit probability. -/
theorem portHitProb_le_largeWeightSum {m : ℕ} {E : Type*} {p : E → ℝ} (hp : IsBias p)
    (U : List (E × Fin m)) (i : Fin m) : portHitProb p U i ≤ largeWeightSum p U := by
  induction U with
  | nil => simp [portHitProb]
  | cons x xs ih =>
    unfold portHitProb at ih ⊢
    rw [largeWeightSum_cons]
    by_cases h : x.2 = i
    · subst h
      rw [portMissProb_cons_eq]
      have hm := portMissProb_mem_Icc hp xs x.2
      have hp1 := hp x.1
      nlinarith only [hm.1, hm.2, hp1.1, hp1.2, ih]
    · rw [portMissProb_cons_ne p x.1 h]
      linarith [(hp x.1).1]

end Percolation.SiteTrigger
