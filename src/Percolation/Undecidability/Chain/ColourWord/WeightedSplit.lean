/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.CellIncrement

/-!
# Splitting an ordered integral by cells

See `GUIDE.md` §10. Replace one increment by its positive part to extend the ordered
kernel by zero to the square. Distinct cells then contribute only mixed moments. The
diagonal cells retain the first increments that encode the letters of the word.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open Finset MeasureTheory Cell

variable {n k : ℕ} {a : Fin k → Cell n} {x : Fin 4 → ℝ → ℝ}

/-- The expectation of a kernel in two independent cells, taking the positive part in
channel `j` and multiplying it by the weight `F`. -/
noncomputable def pairValue (b c : Cell n) (j : Fin 4)
    (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) : ℝ :=
  lawExp b.wt fun p => lawExp c.wt fun q =>
    max (c.v j q - b.v j p) 0 * F (fun i => b.v i p) (fun i => c.v i q)

private theorem inner_square (hx : ∀ i, IsStepProfile (x i)) (j : Fin 4)
    (F : (Fin 4 → ℝ) → ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ v in u..1, (x j v - x j u) * F (fun i => x i v)) =
    ∫ v in (0 : ℝ)..1, max (x j v - x j u) 0 * F (fun i => x i v) := by
  let G (v) := max (x j v - x j u) 0 * F (fun i => x i v)
  obtain ⟨N, c, z, -, hc0, hc1, hc, hz⟩ := grid_common_refinement x hx
  have hi : IntervalIntegrable G volume 0 1 := by
    rw [← hc1]
    apply grid_intervalIntegrable_prefix hc0
    intro r
    refine grid_intervalIntegrable_of_const (hc Fin.castSucc_lt_succ).le
      (w := max (z j r - x j u) 0 * F (fun i => z i r)) ?_
    intro v hv
    have he (i) := (hz i).2.2 r v hv
    simp only [G, he]
  have hi₁ : IntervalIntegrable G volume 0 u := hi.mono_set (by
    rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hu.2)
  have hi₂ : IntervalIntegrable G volume u 1 := hi.mono_set (by
    rw [Set.uIcc_of_le hu.2, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hu.1 le_rfl)
  have hz' : (∫ v in (0 : ℝ)..u, G v) = 0 := by
    rw [grid_integral_of_const hu.1 (w := 0), mul_zero]
    intro v hv
    have hvu := (hx j).1 ⟨hv.1.le, hv.2.le.trans hu.2⟩ hu hv.2.le
    simp only [G, max_eq_right (sub_nonpos.mpr hvu), zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hz', zero_add]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hu.2]
  intro v hv
  have huv := (hx j).1 hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1
  simp only [G, max_eq_left (sub_nonneg.mpr huv)]

/-- A single increasing factor selects the ordered half of the square. -/
theorem Represents.ordered (ha : Represents a x) (hk : 0 < k)
    (hx : ∀ i, IsStepProfile (x i)) (j : Fin 4) (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    (∫ u in (0 : ℝ)..1, ∫ v in u..1,
      (x j v - x j u) * F (fun i => x i u) (fun i => x i v)) =
      (∑ l, ∑ m, pairValue (a l) (a m) j F) / (k : ℝ) ^ 2 := by
  let H (z : Fin 4 → ℝ) (m : Fin k) := lawExp (a m).wt fun q =>
    max ((a m).v j q - z j) 0 * F z (fun i => (a m).v i q)
  let K (z : Fin 4 → ℝ) := (∑ m, H z m) / (k : ℝ)
  have he : (∫ u in (0 : ℝ)..1, ∫ v in u..1,
      (x j v - x j u) * F (fun i => x i u) (fun i => x i v)) =
      ∫ u in (0 : ℝ)..1, K (fun i => x i u) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu
    dsimp only
    rw [inner_square hx j (F (fun i => x i u)) hu]
    exact ha.integral hk hx (fun z => max (z j - x j u) 0 * F (fun i => x i u) z)
  rw [he, ha.integral hk hx K, sq, ← div_div]
  apply congrArg (· / (k : ℝ))
  rw [sum_div]
  refine sum_congr rfl fun l _ => ?_
  simp only [K, H, pairValue, lawExp_apply, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]

/-- A reversed pair of cells contributes nothing. -/
theorem OrderedCells.backward (h : OrderedCells a) {l m} (hl : m < l) (j : Fin 4)
    (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) : pairValue (a l) (a m) j F = 0 := by
  unfold pairValue
  have he (p q) : max ((a m).v j q - (a l).v j p) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr (h m l hl j q p))
  simp only [he, zero_mul, avg_const]

/-- In a forward pair, the positive part is redundant. -/
theorem OrderedCells.forward (h : OrderedCells a) {l m} (hl : l < m) (j : Fin 4)
    (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) : pairValue (a l) (a m) j F =
      lawExp (a l).wt fun p => lawExp (a m).wt fun q =>
        ((a m).v j q - (a l).v j p) * F (fun i => (a l).v i p) (fun i => (a m).v i q) := by
  unfold pairValue
  have he (p q) : max ((a m).v j q - (a l).v j p) 0 = (a m).v j q - (a l).v j p :=
    max_eq_left (sub_nonneg.mpr (h l m hl j p q))
  simp only [he]

private theorem weighted_cross (ho : OrderedCells a) {l m} (hl : l < m) {e : ℝ}
    (hn : ∀ r, (a r).Near (center r) e) {j : Fin 4} {B : Finset (Fin 4)} (hj : j ∉ B) :
    |pairValue (a l) (a m) j (fun _ z => ∏ i ∈ B, z i) -
      (center m - center l) * center m ^ B.card| ≤ 27 * e := by
  rw [ho.forward hl]
  have hi (q) : (a m).v j q * ∏ i ∈ B, (a m).v i q = (a m).mixed (insert j B) q :=
    (prod_insert (f := fun i => (a m).v i q) hj).symm
  simp only [sub_mul, hi, avg_sub, avg_const_mul, avg_mul_const, avg_const]
  have hp := (hn m).mixed_mean (insert j B)
  rw [card_insert_of_notMem hj, pow_succ'] at hp
  have hb : |lawExp (a m).wt ((a m).mixed B)| ≤ 1 := (abs_lawExp_le (a m).nn _).trans
    ((a m).avg_le fun q => (abs_of_nonneg ((a m).mixed_mem B q).1).le.trans
      ((a m).mixed_mem B q).2)
  have hq := (abs_mul_sub_mul_le_of_abs_le_one (a := (a l).mean j) (d := center m ^ B.card)
    hb ((abs_of_nonneg (center_mem l).1).le.trans (center_mem l).2)).trans
      (add_le_add ((hn l).means j) ((hn m).mixed_mean B))
  change |lawExp (a m).wt ((a m).mixed (insert j B)) -
    (a l).mean j * lawExp (a m).wt ((a m).mixed B) - _| ≤ _
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
    (abs_le.mp hq).1, (abs_le.mp hq).2])

/-- The weighted increment differs from its midpoint value by the weighted diagonal
increments, up to a uniform multiple of the cell tolerance. -/
theorem weighted_approx (ha : Represents a x) (ho : OrderedCells a) (hk : 0 < k)
    (hx : ∀ i, IsStepProfile (x i)) {e : ℝ} (hn : ∀ r, (a r).Near (center r) e)
    (j : Fin 4) {B : Finset (Fin 4)} (hj : j ∉ B) :
    |weightedInc x j B - (midpointWeightedInc B.card (1 / k) +
      (∑ l, (a l).inc j * center l ^ B.card) / (k : ℝ) ^ 2)| ≤ 27 * e := by
  let U (l m : Fin k) := pairValue (a l) (a m) j (fun _ z => ∏ i ∈ B, z i)
  let V (l m : Fin k) := (if l < m then (center m - center l) * center m ^ B.card else 0) +
    (if l = m then (a l).inc j * center l ^ B.card else 0)
  have hp (l m) : |U l m - V l m| ≤ 27 * e := by
    unfold U V
    rcases lt_trichotomy l m with h | rfl | h
    · rw [ite_eq_left h, ite_eq_right h.ne, add_zero]
      exact weighted_cross ho h hn hj
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
      exact ((hn l).weighted j hj).trans (by linarith only [(hn l).nn])
    · rw [ho.backward h, ite_eq_right h.not_gt, ite_eq_right h.ne', add_zero, sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) (hn l).nn
  have hd : B.card ≤ 3 := by
    have h := card_le_univ (insert j B)
    rw [card_insert_of_notMem hj, Fintype.card_fin] at h
    exact Nat.le_of_succ_le_succ h
  have hv : (∑ l, ∑ m, V l m) / (k : ℝ) ^ 2 = midpointWeightedInc B.card (1 / k) +
      (∑ l, (a l).inc j * center l ^ B.card) / (k : ℝ) ^ 2 := by
    simp only [V, sum_add_distrib, Fintype.sum_ite_eq, add_div]
    rw [← sum_ord_midpoint_weighted hk hd]
    rfl
  unfold weightedInc
  rw [ha.ordered hk hx j (fun _ z => ∏ i ∈ B, z i), ← hv]
  have h := mean_error hk (fun l => mean_error hk (hp l))
  simp only [← sum_div, div_div, ← sq] at h
  exact h

end Percolation.BondChain.ColourWord
