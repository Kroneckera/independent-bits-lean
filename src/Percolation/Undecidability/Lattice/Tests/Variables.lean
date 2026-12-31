/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Tests.Defs

/-!
# The labels that occur in the tests

Outline: `GUIDE.md` §10.15.

If all labels of the groups that occur in a list of tests are below `N`, then the residuals use only
the pairs `i < j < N` (`labelPairs N`).
-/

@[expose] public section

namespace Percolation.Lattice

variable {N o o' o₁ o₂ o₃ d m l n : ℕ}

/-! ### The phase test, the anchor and the short pairs -/

/-- The variables of `massForm`. -/
theorem usesOnly_massForm (h : o + 2 ≤ N) : (massForm o d).UsesOnly (labelPairs N) := by
  unfold massForm
  uses_labels

/-- The variables of the scale `w`. -/
theorem usesOnly_scaleForm (h : o + phaseLength d + 3 ≤ N) :
    (scaleForm o d).UsesOnly (labelPairs N) := by
  refine ((usesOnly_massForm (by omega)).mul (RatForm.usesOnly_list_prod
    (List.forall_mem_map.2 fun j hj => ?_))).div (RatForm.usesOnly_const _)
  have hj := List.mem_range.1 hj
  unfold chainStep
  uses_labels

/-- The variables of the residuals of the phase test. -/
theorem usesOnly_phaseTests (h : o + phaseLength d + 3 ≤ N) :
    ∀ r ∈ phaseTests o d, r.UsesOnly (labelPairs N) := by
  refine List.forall_mem_map.2 fun j hj => ?_
  have hj := List.mem_range.1 hj
  have hm : (massForm o d).UsesOnly (labelPairs N) := usesOnly_massForm (by omega)
  unfold boundForm chainStep
  uses_labels

/-- The variables of the residuals of the anchor. -/
theorem usesOnly_anchorTests (h : o + 3 ≤ N) :
    ∀ r ∈ anchorTests o d, r.UsesOnly (labelPairs N) := by
  simp only [anchorTests, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_⟩ <;> uses_labels

/-- The labels of the short pairs are below `N`. -/
theorem lt_of_mem_shortPairs (ho : o + (l + 1) ^ d ≤ N) (ho' : o' + 2 * d ≤ N) :
    ∀ e ∈ shortPairs o o' d l, e.1 < N ∧ e.2 < N := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i hi => ?_,
    List.forall_mem_flatMap.2 fun k hk => List.forall_mem_flatMap.2 fun i hi e he => ?_⟩
  · have hi := List.mem_range.1 hi
    exact ⟨by omega, by omega⟩
  · have hi := List.mem_range.1 hi
    have hk := List.mem_range.1 hk
    split_ifs at he with hl
    · exact absurd he List.not_mem_nil
    · obtain rfl := List.mem_singleton.1 he
      have h₁ := add_pow_lt hk hi (Nat.succ_lt_succ ((digit_le l k i).lt_of_ne hl))
      exact ⟨by omega, by omega⟩

/-- The variables of the residuals of the short pairs. -/
theorem usesOnly_shortTests {q : ℕ} {L : List (ℕ × ℕ)} (h : o + 2 ≤ N)
    (hL : ∀ e ∈ L, e.1 < N ∧ e.2 < N) : ∀ r ∈ shortTests o q L, r.UsesOnly (labelPairs N) := by
  refine List.forall_mem_map.2 fun e he => ?_
  have he := hL e he
  uses_labels

/-! ### Clocks -/

section Clock

/-- The labels of a clock with the first label `o` and the side `m` are below `N`. -/
private theorem sensorLabel_lt (h : o + ((m + 1) ^ d + 2 * d) ≤ N) {i s : ℕ} (hi : i < d)
    (hs : s < 2) : sensorLabel o d m i s < N := by
  unfold sensorLabel
  omega

private theorem two_lt_pow (hd : 0 < d) (hm : 2 ≤ m) : 2 < (m + 1) ^ d :=
  (by omega : 2 < m + 1).trans_le (Nat.le_self_pow hd.ne' _)

/-- The variables of the unit of a clock. -/
theorem usesOnly_unitForm (h : o + ((m + 1) ^ d + 2 * d) ≤ N) (hd : 0 < d) (hm : 2 ≤ m) :
    (unitForm o d m).UsesOnly (labelPairs N) := by
  have h₁ := sensorLabel_lt h hd two_pos
  have h₂ := two_lt_pow hd hm
  unfold unitForm
  uses_labels

/-- The variables of the time of a clock. -/
theorem usesOnly_timeForm (h : o + ((m + 1) ^ d + 2 * d) ≤ N) (hd : 0 < d) (hm : 2 ≤ m) :
    (timeForm o).UsesOnly (labelPairs N) := by
  have h₂ := two_lt_pow hd hm
  unfold timeForm
  uses_labels

/-- The variables of the residuals of a clock. -/
theorem usesOnly_clockTests (h : o + ((m + 1) ^ d + 2 * d) ≤ N) (hd : 0 < d) (hm : 2 ≤ m) :
    ∀ r ∈ clockTests o d m, r.UsesOnly (labelPairs N) := by
  have hu := usesOnly_unitForm h hd hm
  refine List.forall_mem_cons.2 ⟨hu.testPos, List.forall_mem_flatMap.2 fun k hk =>
    List.forall_mem_cons.2 ⟨?_, List.forall_mem_flatMap.2 fun i hi =>
      List.forall_mem_map.2 fun s hs => ?_⟩⟩
  · have hk := List.mem_range.1 hk
    unfold spreadForm
    uses_labels
  · have hk := List.mem_range.1 hk
    have hs := sensorLabel_lt h (List.mem_range.1 hi) (List.mem_range.1 hs)
    unfold sensorForm
    uses_labels

end Clock

/-! ### The order of the scales -/

/-- The variables of the comparison of the first clock with the scale `w`. -/
theorem usesOnly_firstForm {M : ℕ} {w : RatForm (ℕ × ℕ)} (hw : w.UsesOnly (labelPairs N))
    (h : o₁ + ((m + 1) ^ d + 2 * d) ≤ N) (hd : 0 < d) (hm : 2 ≤ m) :
    (firstForm o₁ M w).UsesOnly (labelPairs N) := by
  have ht := usesOnly_timeForm h hd hm
  unfold firstForm
  uses_labels

/-- The variables of the comparisons of the second clock with the probes. -/
theorem usesOnly_orderForms (h₂ : o₂ + ((m + 1) ^ d + 2 * d) ≤ N) (ho : o < N)
    (ho' : o' + 2 * d ≤ N) : ∀ E ∈ orderForms o₂ o o' d m, E.UsesOnly (labelPairs N) := by
  refine List.forall_mem_flatMap.2 fun k hk => List.forall_mem_flatMap.2 fun i hi =>
    List.forall_mem_flatMap.2 fun s hs => List.forall_mem_map.2 fun j hj => ?_
  have hk := List.mem_range.1 hk
  have hj := List.mem_range.1 hj
  have hs := sensorLabel_lt h₂ (List.mem_range.1 hi) (List.mem_range.1 hs)
  uses_labels

/-- The variables of the comparisons with the number `H`. -/
theorem usesOnly_heightForms {M H : ℕ} {w : RatForm (ℕ × ℕ)} (hw : w.UsesOnly (labelPairs N))
    (h₁ : o₁ + ((m + 1) ^ d + 2 * d) ≤ N) (h₂ : o₂ + ((m + 1) ^ d + 2 * d) ≤ N) (hd : 0 < d)
    (hm : 2 ≤ m) : ∀ E ∈ heightForms o₁ o₂ d m M H w, E.UsesOnly (labelPairs N) := by
  refine List.forall_mem_flatMap.2 fun k hk => List.forall_mem_flatMap.2 fun i hi =>
    List.forall_mem_map.2 fun s hs => ?_
  have hk := List.mem_range.1 hk
  have hs := sensorLabel_lt h₁ (List.mem_range.1 hi) (List.mem_range.1 hs)
  have ht := usesOnly_timeForm h₂ hd hm
  uses_labels

/-! ### The readings -/

/-- The variables of the conditions that the grid labels are different. -/
theorem usesOnly_distinctTests (h : o + n ≤ N) :
    ∀ r ∈ distinctTests o n, r.UsesOnly (labelPairs N) := by
  refine List.forall_mem_flatMap.2 fun k hk => List.forall_mem_map.2 fun k' hk' => ?_
  have hk := List.mem_range.1 hk
  have hk' := List.mem_range.1 hk'
  uses_labels

/-- The variables of a reading. -/
theorem usesOnly_ratioForm {i v : ℕ} (h' : o' + 2 * d ≤ N) (hi : i < d) (hv : v < N) :
    (ratioForm o' i v).UsesOnly (labelPairs N) := by
  unfold ratioForm
  uses_labels

/-- The variables of an increment. -/
theorem usesOnly_slopeForm {i j : ℕ} (h' : o' + 2 * d ≤ N) (h : o + (l + 1) ^ d ≤ N)
    (hl : 0 < l) (hi : i < d) (hj : j < d) :
    (slopeForm o o' l i j).UsesOnly (labelPairs N) := by
  have h₁ : (l + 1) ^ j < (l + 1) ^ d := Nat.pow_lt_pow_right (by omega) hj
  exact (usesOnly_ratioForm h' hi (by omega)).sub (usesOnly_ratioForm h' hi (by omega))

/-- The variables of the residuals of the inverse matrix. -/
theorem usesOnly_inverseTests (h₂ : o₂ + ((m + 1) ^ d + 2 * d) ≤ N) (h : o + (l + 1) ^ d ≤ N)
    (h' : o' + 2 * d ≤ N) (hd : 0 < d) (hm : 2 ≤ m) (hl : 0 < l) :
    ∀ r ∈ inverseTests o₂ o o' d l, r.UsesOnly (labelPairs N) :=
  List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ =>
    ((usesOnly_timeForm h₂ hd hm).smul _).testExpMul
      (usesOnly_invForm (fun _ hi _ hj => usesOnly_slopeForm h' h hl hi hj) _ _)

/-- The variables of the residuals of the affine approximation. -/
theorem usesOnly_fitTests (h₂ : o₂ + ((m + 1) ^ d + 2 * d) ≤ N) (h : o + (l + 1) ^ d ≤ N)
    (h' : o' + 2 * d ≤ N) (hd : 0 < d) (hm : 2 ≤ m) (hl : 0 < l) :
    ∀ r ∈ fitTests o₂ o o' d l, r.UsesOnly (labelPairs N) := by
  refine List.forall_mem_flatMap.2 fun k hk => List.forall_mem_map.2 fun i hi => ?_
  have hk := List.mem_range.1 hk
  have hi := List.mem_range.1 hi
  refine ((usesOnly_timeForm h₂ hd hm).smul _).testExpMul (((usesOnly_ratioForm h' hi
    (by omega)).sub (usesOnly_ratioForm h' hi (by omega))).sub (RatForm.usesOnly_list_sum
      (List.forall_mem_map.2 fun j hj => ?_)))
  exact (usesOnly_slopeForm h' h hl hi (List.mem_range.1 hj)).mul (RatForm.usesOnly_const _)

/-- The variables of the comparisons for the unknowns. -/
theorem usesOnly_rangeForms (h₂ : o₂ + ((m + 1) ^ d + 2 * d) ≤ N) (ho : o < N) (h₃ : o₃ + n ≤ N)
    (hd : 0 < d) (hm : 2 ≤ m) : ∀ E ∈ rangeForms o₂ o o₃ d n, E.UsesOnly (labelPairs N) := by
  refine List.forall_mem_map.2 fun j hj => ?_
  have hj := List.mem_range.1 hj
  have ht := usesOnly_timeForm h₂ hd hm
  uses_labels

/-- The variables of the value of an unknown. -/
theorem usesOnly_valueForm {j : ℕ} (h : o + (l + 1) ^ d ≤ N) (h' : o' + 2 * d ≤ N)
    (hj : o₃ + j < N) (hl : 0 < l) : (valueForm o o' o₃ d l j).UsesOnly (labelPairs N) := by
  refine RatForm.usesOnly_list_sum (List.forall_mem_map.2 fun i hi => ?_)
  have hi := List.mem_range.1 hi
  have hpos : 0 < (l + 1) ^ d := Nat.pow_pos l.succ_pos
  exact (usesOnly_invForm (fun _ hi _ hj => usesOnly_slopeForm h' h hl hi hj) _ _).mul
    ((usesOnly_ratioForm h' hi hj).sub (usesOnly_ratioForm h' hi (by omega)))

end Percolation.Lattice
