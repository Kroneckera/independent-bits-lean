/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.Capacity
public import Percolation.Undecidability.Chain.ColourWord.WeightedSplit

/-!
# Selecting a word by saturation

See `GUIDE.md` §10. In each cell choose the channel with large increment, if there is
one. The unused capacity plus a uniform error bounds the discrepancy of every selected
moment. The sum of the three unweighted readings pays this deficit only once.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open WordCode Finset

variable {k n : ℕ} {a : Fin k → Cell n}

/-- A single letter pays for the errors of all three channels in a cell. -/
theorem choose_letter {l : Fin k} {b : Cell n} {e : ℝ} (h : b.Near (center l) e)
    (hc : ∀ i, b.inc i ≤ capacity l + 2 * e) :
    ∃ c : ℕ, (c = 2 ∨ c = 3 ∨ c = 4) ∧ ∀ j : Fin 4, 1 ≤ j.val →
      |b.inc j - (if c = j.val + 1 then capacity l else 0)| ≤
        capacity l - (b.inc 1 + b.inc 2 + b.inc 3) + 6 * e := by
  have aux (i j r : Fin 4) (ht : b.inc i + b.inc j + b.inc r = b.inc 1 + b.inc 2 + b.inc 3)
      (hi : 1 ≤ i.val) (h₁ : 1 ≤ j.val) (h₂ : 1 ≤ r.val)
      (hj : b.inc j ≤ e) (hr : b.inc r ≤ e) (hij : i ≠ j) (hir : i ≠ r)
      (hjr : j ≠ r) : ∀ z : Fin 4, 1 ≤ z.val →
      |b.inc z - (if i.val + 1 = z.val + 1 then capacity l else 0)| ≤
        capacity l - (b.inc 1 + b.inc 2 + b.inc 3) + 6 * e := by
    intro z hz
    rw [← ht]
    rcases (show z = i ∨ z = j ∨ z = r by omega) with rfl | rfl | rfl
    · rw [ite_eq_left rfl]
      exact abs_le.mpr (by constructor <;> linarith only [hc z, hj, hr, h.nn])
    · rw [ite_eq_right (show i.val + 1 ≠ z.val + 1 by omega), sub_zero,
        abs_of_nonneg (b.inc_mem z).1]
      linarith only [hc i, hj, hr, h.nn]
    · rw [ite_eq_right (show i.val + 1 ≠ z.val + 1 by omega), sub_zero,
        abs_of_nonneg (b.inc_mem z).1]
      linarith only [hc i, hj, hr, h.nn]
  by_cases h₁ : b.inc 1 ≤ e
  · by_cases h₂ : b.inc 2 ≤ e
    · exact ⟨4, .inr (.inr rfl), aux 3 1 2 (by ring) (by decide) (by decide) (by decide) h₁ h₂
        (by decide) (by decide) (by decide)⟩
    · exact ⟨3, .inr (.inl rfl), aux 2 1 3 (by ring) (by decide) (by decide) (by decide) h₁
        ((h.pair 2 3 (by decide)).resolve_left h₂) (by decide) (by decide) (by decide)⟩
  · exact ⟨2, .inl rfl, aux 1 2 3 rfl (by decide) (by decide) (by decide)
      ((h.pair 1 2 (by decide)).resolve_left h₁)
      ((h.pair 1 3 (by decide)).resolve_left h₁) (by decide) (by decide) (by decide)⟩

/-- On the unit interval a change of mesh changes the total reading by at most the
change of mesh itself. -/
theorem total_lip {s b : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |(3 * targetD 1 s + s ^ 2 / 2 - s ^ 3 / 3) -
      (3 * targetD 1 b + b ^ 2 / 2 - b ^ 3 / 3)| ≤ |s - b| := by
  have h := abs_pow_sub_pow_le b s 3
  rw [abs_of_nonneg hs.1, abs_of_nonneg hb.1, abs_sub_comm b s] at h
  have hp := pow_le_one₀ (le_max_of_le_left hb.1) (max_le hb.2 hs.2) (n := 3 - 1)
  have ht := h.trans (mul_le_of_le_one_right (by positivity) hp)
  rw [targetD, targetD, show (3 * ((1 - s ^ 2) / 6) + s ^ 2 / 2 - s ^ 3 / 3) -
      (3 * ((1 - b ^ 2) / 6) + b ^ 2 / 2 - b ^ 3 / 3) = (b ^ 3 - s ^ 3) / 3 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num)]
  exact_mod_cast ht

private theorem deficit_bound (hk : 4 ≤ k) {x : Fin 4 → ℝ → ℝ} {s e : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hsb : |s - 1 / (k : ℝ)| ≤ e)
    (hW : ∀ j, |weightedInc x j ∅ - (targetD 1 (1 / k) +
      (∑ l, (a l).inc j) / (k : ℝ) ^ 2)| ≤ 27 * e)
    (hT : |weightedInc x 1 ∅ + weightedInc x 2 ∅ + weightedInc x 3 ∅ -
      (3 * targetD 1 s + s ^ 2 / 2 - s ^ 3 / 3)| ≤ e) :
    (∑ l, (capacity l - ((a l).inc 1 + (a l).inc 2 + (a l).inc 3) + 6 * e)) /
      (k : ℝ) ^ 2 ≤ 89 * e := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 := zero_lt_one.trans_le hk1
  have he := (abs_nonneg _).trans hsb
  have hdiff := (total_lip hs ⟨by positivity, (div_le_one hk0).mpr hk1⟩).trans hsb
  have hcost : (k : ℝ) * (6 * e) / (k : ℝ) ^ 2 ≤ 6 * e := by
    rw [sq, mul_div_mul_left _ _ hk0.ne']
    exact div_le_self (by positivity) hk1
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, sub_div, capacity_sum hk,
    add_div, add_div]
  linarith only [hcost, (abs_le.mp hdiff).1, (abs_le.mp hT).1, (abs_le.mp (hW 1)).2,
    (abs_le.mp (hW 2)).2, (abs_le.mp (hW 3)).2]

/-- Saturation yields a single word for all avoiding products, including the empty one. -/
theorem word_saturation {x : Fin 4 → ℝ → ℝ} (hx : ∀ i, IsStepProfile (x i))
    (ha : Represents a x) (ho : OrderedCells a) (hk : 4 ≤ k) {s e : ℝ}
    (hn : ∀ l, (a l).Near (center l) e) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hsb : |s - 1 / (k : ℝ)| ≤ e)
    (hT : |weightedInc x 1 ∅ + weightedInc x 2 ∅ + weightedInc x 3 ∅ -
      (3 * targetD 1 s + s ^ 2 / 2 - s ^ 3 / 3)| ≤ e) :
    ∃ w : Fin k → ℕ, IsColourWord w ∧ ∀ j : Fin 4, 1 ≤ j.val →
      ∀ B : Finset (Fin 4), j ∉ B → |weightedInc x j B -
        (midpointWeightedInc B.card (1 / k) + excess w j B.card)| ≤ 116 * e := by
  have hk0 : 0 < k := by omega
  have hw := weighted_approx ha ho hk0 hx hn
  have hempty (j) : |weightedInc x j ∅ - (targetD 1 (1 / k) +
      (∑ l, (a l).inc j) / (k : ℝ) ^ 2)| ≤ 27 * e := by
    simpa only [card_empty, midpointWeightedInc_zero, pow_zero, mul_one] using
      hw j (notMem_empty j)
  have hD := deficit_bound hk hs hsb hempty hT
  choose w hcol herr using fun l => choose_letter (hn l) (inc_le_capacity ho hk hn l)
  refine ⟨w, hcol, fun j hj B hjB => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hw j hjB) ?_).trans_eq
    (show 27 * e + 89 * e = 116 * e by ring))
  rw [add_sub_add_left_eq_sub, excess, ← sub_div, ← sum_sub_distrib, abs_div,
    abs_of_nonneg (sq_nonneg (k : ℝ))]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun l _ => ?_)) (sq_nonneg _)).trans hD
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg (center_mem l).1 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (center_mem l).1
    (center_mem l).2)).trans (herr l j hj)

end Percolation.BondChain.ColourWord
