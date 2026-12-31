/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The log-sum inequality

Mathlib-only tool. Outline: `GUIDE.md` §1.9.

* `Real.sum_mul_log_le`: **Jensen's inequality for the logarithm** with weights `w ≥ 0` of any total
  mass `W`: `∑ wᵢ log xᵢ ≤ W log (∑ wᵢ xᵢ / W)`.
* `Real.mul_log_sum_div_le`: the **log-sum inequality**
  `(∑ aᵢ) log (∑ aᵢ / ∑ bᵢ) ≤ ∑ aᵢ log (aᵢ / bᵢ)`.
* `Real.sum_negMulLog_le`: the **entropy bound** `∑ qᵢ log (1 / qᵢ) ≤ M log (#s / M)` for `q ≥ 0` on
  `s` of total mass `M`.
-/

@[expose] public section

open Finset

namespace Real

variable {ι : Type*} (s : Finset ι)

/-- **Jensen's inequality for the logarithm**, weighted form: for weights `w ≥ 0` on `s`, with
`xᵢ > 0` where `wᵢ > 0`, `∑ wᵢ log xᵢ ≤ W log ((∑ wᵢ xᵢ) / W)`, `W = ∑ wᵢ`. -/
theorem sum_mul_log_le {w x : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < w i → 0 < x i) :
    ∑ i ∈ s, w i * log (x i) ≤ (∑ i ∈ s, w i) * log ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) := by
  classical
  rcases (sum_nonneg hw).eq_or_lt with hW | hW
  · have h0 := (sum_eq_zero_iff_of_nonneg hw).1 hW.symm
    rw [← hW, zero_mul, sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]]
  -- drop the terms of weight zero, and normalize the weights
  have hdrop : ∀ g : ι → ℝ, ∑ i ∈ s with 0 < w i, w i * g i = ∑ i ∈ s, w i * g i := fun g =>
    sum_filter_of_ne fun i hi h => (hw i hi).lt_of_ne' (left_ne_zero_of_mul h)
  have hw1 : ∑ i ∈ s with 0 < w i, w i = ∑ i ∈ s, w i := by simpa using hdrop fun _ => 1
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_centerMass (t := {i ∈ s | 0 < w i}) (w := w)
    (p := x) (fun i hi => (mem_filter.1 hi).2.le) (hw1.symm ▸ hW)
    fun i hi => hx i (mem_filter.1 hi).1 (mem_filter.1 hi).2
  simp only [centerMass, smul_eq_mul, Function.comp_apply, hw1, hdrop] at hJ
  rw [inv_mul_le_iff₀ hW] at hJ
  rwa [div_eq_inv_mul]

/-- **The log-sum inequality**: `(∑ aᵢ) log (∑ aᵢ / ∑ bᵢ) ≤ ∑ aᵢ log (aᵢ / bᵢ)` for nonnegative `a`
and `b` with `aᵢ = 0` where `bᵢ = 0`. -/
theorem mul_log_sum_div_le {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i * log (a i / b i) := by
  have hpos : ∀ i ∈ s, 0 < a i → 0 < b i := fun i hi h =>
    (hb i hi).lt_of_ne' fun h0 => h.ne' (hab i hi h0)
  have hJ := sum_mul_log_le s ha fun i hi h => div_pos (hpos i hi h) h
  have hle : ∑ i ∈ s, a i * (b i / a i) ≤ ∑ i ∈ s, b i := sum_le_sum fun i hi => by
    rcases (ha i hi).eq_or_lt with h | h
    · simpa [← h] using hb i hi
    · rw [mul_div_cancel₀ _ h.ne']
  have hswap : ∑ i ∈ s, a i * log (b i / a i) = -∑ i ∈ s, a i * log (a i / b i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [← inv_div, log_inv, mul_neg]
  rcases (sum_nonneg ha).eq_or_lt with hA | hA
  · have h0 := (sum_eq_zero_iff_of_nonneg ha).1 hA.symm
    rw [← hA, zero_mul, sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]]
  · obtain ⟨i, hi, hai⟩ := (sum_pos_iff_of_nonneg ha).1 hA
    have hB : 0 < ∑ i ∈ s, a i * (b i / a i) := sum_pos' (fun j hj =>
      mul_nonneg (ha j hj) (div_nonneg (hb j hj) (ha j hj)))
      ⟨i, hi, mul_pos hai (div_pos (hpos i hi hai) hai)⟩
    have hmono := mul_le_mul_of_nonneg_left (log_le_log (div_pos hB hA)
      (div_le_div_of_nonneg_right hle hA.le)) hA.le
    rw [← inv_div, log_inv]
    linarith

/-- **The entropy bound**: for `q ≥ 0` on `s` of total mass `M`,
`∑ qᵢ log (1 / qᵢ) ≤ M log (#s / M)`. -/
theorem sum_negMulLog_le {q : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∑ i ∈ s, negMulLog (q i) ≤ (∑ i ∈ s, q i) * log (#s / ∑ i ∈ s, q i) := by
  have h := mul_log_sum_div_le s hq (fun _ _ => zero_le_one) fun _ _ h => absurd h one_ne_zero
  simp only [div_one, sum_const, nsmul_eq_mul, mul_one] at h
  rw [← inv_div, log_inv]
  simp only [negMulLog, neg_mul, sum_neg_distrib]
  linarith

end Real
