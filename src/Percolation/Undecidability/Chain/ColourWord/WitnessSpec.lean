/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.WitnessGrid
public import Percolation.Undecidability.Chain.ColourWord.MomentExtract

/-!
# Exact readings of the six-piece witness

See `GUIDE.md` §10. Only one factor of a square-free product can vary within a cell.
Hence the mixed cubic integral reduces to the midpoint sum and each contrast vanishes.
The first increments retain the diagonal signals; binomial translation recovers the word.
-/

@[expose] public section

namespace Percolation.BondChain

open Finset WordCode

namespace ColourWord

open Cell

variable {k : ℕ} {w : Fin k → ℕ}

private theorem triple_average (hk : 4 ≤ k) (w : Fin k → ℕ) (l : Fin k)
    {i j r : Fin 4} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) (X Y Z : ℝ) :
    lawExp (wordCell w l).wt (fun p => (height w l i p - X) *
      ((height w l j p - Y) * (height w l r p - Z))) =
        (center l - X) * ((center l - Y) * (center l - Z)) := by
  have he (a) : lawExp (wordCell w l).wt (height w l a) = center l := wordCell_mean hk w l a
  by_cases hi : w l = i.val + 1
  · have hj : w l ≠ j.val + 1 := by omega
    have hr : w l ≠ r.val + 1 := by omega
    simp only [height_inactive hj, height_inactive hr, avg_mul_const, avg_sub, he, avg_const]
  by_cases hj : w l = j.val + 1
  · have hr : w l ≠ r.val + 1 := by omega
    simp only [height_inactive hi, height_inactive hr, avg_const_mul, avg_mul_const, avg_sub, he,
      avg_const]
  · simp only [height_inactive hi, height_inactive hj, avg_const_mul, avg_sub, he, avg_const]

private theorem triple_pair (hk : 4 ≤ k) (hw : IsProperWord w) {i j r : Fin 4}
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) (l m : Fin k) :
    pairValue (wordCell w l) (wordCell w m) i (fun u v => (v j - u j) * (v r - u r)) =
      if l < m then (center m - center l) ^ 3 else 0 := by
  rcases lt_trichotomy l m with h | rfl | h
  · rw [(ordered_wordCell hw).forward h, ite_eq_left h]
    change lawExp (wordCell w l).wt (fun p => lawExp (wordCell w m).wt fun q =>
      (height w m i q - height w l i p) * ((height w m j q - height w l j p) *
        (height w m r q - height w l r p))) = _
    simp_rw [triple_average hk w m hij hir hjr]
    have ht := triple_average hk w l hij hir hjr (center m) (center m) (center m)
    have neg (x y z c : ℝ) : (c - x) * ((c - y) * (c - z)) =
        -((x - c) * ((y - c) * (z - c))) := by ring
    simp_rw [neg]
    rw [lawExp_apply] at ht ⊢
    simp only [mul_neg, sum_neg_distrib, ht]
    ring
  · rw [ite_eq_right (lt_irrefl _)]
    unfold pairValue
    have hz (p q) : max ((wordCell w l).v i q - (wordCell w l).v i p) 0 *
        (((wordCell w l).v j q - (wordCell w l).v j p) *
          ((wordCell w l).v r q - (wordCell w l).v r p)) = 0 := by
      by_cases hi : w l = i.val + 1
      · have hj : w l ≠ j.val + 1 := by omega
        simp only [wordCell, height_inactive hj, sub_self, zero_mul, mul_zero]
      · simp only [wordCell, height_inactive hi, sub_self, max_self, zero_mul]
    simp only [hz, avg_const]
  · rw [(ordered_wordCell hw).backward h, ite_eq_right h.not_gt]

private theorem triple_integral (hk : 4 ≤ k) (hw : IsProperWord w)
    (hx : ∀ i, IsStepProfile (wordProfiles w i)) {i j r : Fin 4}
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    orderedInc3 (wordProfiles w i) (wordProfiles w j) (wordProfiles w r) =
      targetD 3 (1 / (k : ℝ)) := by
  have hk0 : 0 < k := by omega
  unfold orderedInc3
  simp only [mul_assoc]
  rw [(represents_word hk0 w).ordered hk0 hx i (fun u v => (v j - u j) * (v r - u r))]
  simp_rw [triple_pair hk hw hij hir hjr]
  exact sum_ord_midpoint_cube hk0

private theorem contrast_pair (hk : 4 ≤ k) (hw : IsProperWord w) {j i r : Fin 4}
    (hji : j ≠ i) (hjr : j ≠ r) (l m : Fin k) :
    pairValue (wordCell w l) (wordCell w m) j (fun u v => (u i - u r) * (v i - v r)) = 0 := by
  rcases lt_or_ge m l with h | h
  · exact (ordered_wordCell hw).backward h _ _
  have he (a) : lawExp (wordCell w m).wt (height w m a) = center m := wordCell_mean hk w m a
  have inner (p : Fin 6) : lawExp (wordCell w m).wt (fun q =>
      max (height w m j q - height w l j p) 0 *
        ((height w l i p - height w l r p) * (height w m i q - height w m r q))) = 0 := by
    by_cases hj : w m = j.val + 1
    · have hi : w m ≠ i.val + 1 := by omega
      have hr : w m ≠ r.val + 1 := by omega
      simp only [height_inactive hi, height_inactive hr, sub_self, mul_zero, avg_const]
    · simp only [height_inactive hj, avg_const_mul, avg_sub, he, sub_self, mul_zero]
  exact (congrArg (lawExp (wordCell w l).wt) (funext inner)).trans ((wordCell w l).avg_const 0)

private theorem contrast_integral (hk : 4 ≤ k) (hw : IsProperWord w)
    (hx : ∀ i, IsStepProfile (wordProfiles w i)) {j i r : Fin 4} (hji : j ≠ i) (hjr : j ≠ r) :
    primitiveContrast (wordProfiles w j) (fun t => wordProfiles w i t - wordProfiles w r t) =
      0 := by
  have hk0 : 0 < k := by omega
  have h := (represents_word hk0 w).ordered hk0 hx j (fun u v => (u i - u r) * (v i - v r))
  simp only [contrast_pair hk hw hji hjr, sum_const_zero, zero_div] at h
  unfold primitiveContrast
  rw [neg_eq_zero]
  refine Eq.trans ?_ h
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro v _
  exact mul_comm ..

/-- The mixed readings of a word are exactly the midpoint moments. -/
theorem mixed_word (hk : 4 ≤ k) (hx : ∀ i, IsStepProfile (wordProfiles w i))
    (B : Finset (Fin 4)) :
    (∫ t in (0 : ℝ)..1, ∏ i ∈ B, wordProfiles w i t) = midpointMoment B.card (1 / k) := by
  have hk0 : 0 < k := by omega
  have hd : B.card ≤ 5 := (card_le_univ B).trans (by simp)
  rw [(represents_word hk0 w).integral hk0 hx (fun u => ∏ i ∈ B, u i),
    ← mean_midpoint_pow hk0 hd]
  apply congrArg (· / (k : ℝ))
  refine sum_congr rfl fun l _ => ?_
  have h := (wordCell_near hk w l).mixed_mean B
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- Every avoiding product reads the corresponding excess moment of the word. -/
theorem weighted_word (hk : 4 ≤ k) (hw : IsProperWord w)
    (hx : ∀ i, IsStepProfile (wordProfiles w i)) (j : Fin 4) {B : Finset (Fin 4)} (hj : j ∉ B) :
    weightedInc (wordProfiles w) j B = midpointWeightedInc B.card (1 / k) + excess w j B.card := by
  have hk0 : 0 < k := by omega
  have h := weighted_approx (represents_word hk0 w) (ordered_wordCell hw) hk0 hx
    (wordCell_near hk w) j hj
  simp only [wordCell_inc hk, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  exact h

private theorem signal_total (hw : IsColourWord w) (l : Fin k) :
    signal w 0 l = 0 ∧ signal w 1 l + signal w 2 l + signal w 3 l = capacity l := by
  rcases hw l with h | h | h <;> norm_num [signal, h]

private theorem word_total (hk : 4 ≤ k) (hw : IsProperWord w)
    (hx : ∀ i, IsStepProfile (wordProfiles w i)) :
    weightedInc (wordProfiles w) 0 ∅ = targetD 1 (1 / k) ∧
      weightedInc (wordProfiles w) 1 ∅ + weightedInc (wordProfiles w) 2 ∅ +
        weightedInc (wordProfiles w) 3 ∅ =
          3 * targetD 1 (1 / k) + (1 / (k : ℝ)) ^ 2 / 2 - (1 / (k : ℝ)) ^ 3 / 3 := by
  have he (j : Fin 4) : weightedInc (wordProfiles w) j ∅ =
      targetD 1 (1 / k) + (∑ l, signal w j l) / (k : ℝ) ^ 2 := by
    simpa only [excess, card_empty, midpointWeightedInc_zero, pow_zero, mul_one] using
      weighted_word hk hw hx j (notMem_empty j)
  have hs := capacity_sum hk
  simp_rw [← fun l => (signal_total hw.1 l).2, sum_add_distrib, add_div] at hs
  constructor
  · simp only [he, fun l => (signal_total hw.1 l).1, sum_const_zero, zero_div, add_zero]
  · rw [he, he, he]
    linarith only [hs]

/-- Exact scalar decoding of each channel. -/
theorem scalar_word (hk : 4 ≤ k) (hw : IsProperWord w)
    (hx : ∀ i, IsStepProfile (wordProfiles w i)) (j : Fin 4) {r : ℕ} (hr : r ≤ 3) :
    scalarColourMoment (wordProfiles w) (1 / k) j r = wordMoment w (j.val + 1) r := by
  rw [← translate_excess (by omega : 0 < k), ← one_div_one_div (k : ℝ), translate_eq]
  unfold scalarColourMoment
  rw [one_div_one_div]
  apply congrArg (fun z : ℝ => 6 / (1 / (k : ℝ)) ^ 3 * z)
  refine sum_congr rfl fun d hd => ?_
  have hd3 := (Nat.le_of_lt_succ (mem_range.mp hd)).trans hr
  rw [weighted_word hk hw hx j (not_mem_avoidSubset j d), card_avoidSubset j hd3,
    add_sub_cancel_left]

end ColourWord

open ColourWord

/-- The lifted six-piece array passes all scalar tests exactly and has half mean on each
channel. Its normalised excesses are the integer word moments. -/
theorem colourWordGrid_spec {k : ℕ} (hk : 4 ≤ k) {w : Fin k → ℕ} (hw : IsProperWord w) :
    (∀ i, IsStepProfile (wordProfiles w i)) ∧
    (∀ i, (∑ t, colourWordGrid w i t) / ((6 * k : ℕ) : ℝ) = 1 / 2) ∧
    (∀ B : Finset (Fin 4), (∫ t in (0 : ℝ)..1, ∏ i ∈ B, wordProfiles w i t) =
      midpointMoment B.card (1 / k)) ∧
    (∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      orderedInc3 (wordProfiles w i) (wordProfiles w j) (wordProfiles w l) = targetD 3 (1 / k)) ∧
    (∀ j i l : Fin 4, j ≠ i → j ≠ l →
      primitiveContrast (wordProfiles w j) (fun t => wordProfiles w i t - wordProfiles w l t) = 0) ∧
    weightedInc (wordProfiles w) 0 ∅ = targetD 1 (1 / k) ∧
    weightedInc (wordProfiles w) 1 ∅ + weightedInc (wordProfiles w) 2 ∅ +
      weightedInc (wordProfiles w) 3 ∅ =
        3 * targetD 1 (1 / k) + (1 / (k : ℝ)) ^ 2 / 2 - (1 / (k : ℝ)) ^ 3 / 3 ∧
    ∀ j : Fin 4, ∀ r ≤ 3, scalarColourMoment (wordProfiles w) (1 / k) j r =
      wordMoment w (j.val + 1) r := by
  have hk0 : 0 < k := by omega
  obtain ⟨hx, hprod, -⟩ := stepProfileOfDiscrete_spec (v := colourWordGrid w)
    (fun _ => by positivity) (uniform_mass hk0) (fun i p _ => colourWordGrid_mem_Icc w i p)
    (fun i _ _ _ _ hpq => colourWordGrid_monotone hw i hpq)
  obtain ⟨h₀, ht⟩ := word_total hk hw hx
  refine ⟨hx, ?_, mixed_word hk hx, fun _ _ _ => triple_integral hk hw hx,
    fun _ _ _ => contrast_integral hk hw hx, h₀, ht, fun j _ hr => scalar_word hk hw hx j hr⟩
  intro i
  have h := (hprod {i}).symm.trans (mixed_word hk hx {i})
  simpa only [prod_singleton, card_singleton, midpointMoment_one, ← mul_sum, div_eq_inv_mul] using h

end Percolation.BondChain
