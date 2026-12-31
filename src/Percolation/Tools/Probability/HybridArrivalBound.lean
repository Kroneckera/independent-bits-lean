/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.HybridArrival

/-!
# A Poisson bound for a single interval under the hybrid law

Before the rate change the count has the corresponding part of the slow Poisson law.
After the change, compare the hybrid and slow sequences conditional on the same initial
block. Adding an independent Poisson count of mean `t * L` to the slow count suffices
for every test whose unit-rate residual average is increasing above the change point.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

private theorem ofReal_poisson_mul_prefixLikelihood {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-L) * L ^ n / n.factorial) *
        ENNReal.ofReal (prefixLikelihood t L n) =
      ENNReal.ofReal (Real.exp (-((1 - t) * L)) * ((1 - t) * L) ^ n / n.factorial) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [prefixLikelihood, show -((1 - t) * L) = -L + t * L by ring, Real.exp_add, mul_pow]
  ring

/-- Below the change point `m`, the count has the slow Poisson weights. Given `n` arrivals,
the residual sequence has exactly `m - n` initial waits of rate `1 - t`. -/
theorem lintegral_hybridExpLaw_countIn_lt {t L : ℝ} (ht : t < 1) (hL : 0 ≤ L) (m : ℕ)
    {Φ : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hΦ : ∀ n, Measurable (Φ n)) :
    ∫⁻ W, (if countIn L W < m then Φ (countIn L W) (shiftAfter L W) else 0)
        ∂hybridExpLaw t m =
      ∑' n : ℕ, if n < m then ENNReal.ofReal (Real.exp (-((1 - t) * L)) *
        ((1 - t) * L) ^ n / n.factorial) * ∫⁻ Y, Φ n Y ∂hybridExpLaw t (m - n) else 0 := by
  have hF : Measurable fun W =>
      if countIn L W < m then Φ (countIn L W) (shiftAfter L W) else 0 :=
    Measurable.ite (measurableSet_lt (measurable_countIn L) measurable_const)
      (measurable_countIn_shiftAfter L hΦ) measurable_const
  let g := fun (n : ℕ) (Y : ℕ → ℝ) => if n < m then ENNReal.ofReal (prefixLikelihood t L n) *
    (Φ n Y * ENNReal.ofReal (prefixLikelihood t (waitSum (m - n) Y) (m - n))) else 0
  have hg : ∀ n, Measurable (g n) := by
    intro n
    unfold g
    split_ifs
    · refine measurable_const.mul ((hΦ n).mul ?_)
      exact ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp (measurable_const.mul (measurable_waitSum _))).mul_const _)
    · exact measurable_const
  have hprod : ∀ W, (if countIn L W < m then Φ (countIn L W) (shiftAfter L W) else 0) *
      ENNReal.ofReal (prefixLikelihood t (waitSum m W) m) = g (countIn L W) (shiftAfter L W) := by
    intro W
    unfold g
    split_ifs with hn
    · have hpos : 0 ≤ prefixLikelihood t L (countIn L W) :=
        mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr ht.le) _)
      rw [prefixLikelihood_eq_mul_shiftAfter t hn, ENNReal.ofReal_mul hpos, mul_left_comm]
    · exact zero_mul _
  rw [lintegral_hybridExpLaw_eq ht m hF, lintegral_congr hprod,
    lintegral_countIn_shiftAfter one_pos hL hg]
  refine tsum_congr fun n => ?_
  by_cases hn : n < m
  · simp only [g, hn, ↓reduceIte, one_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ofReal_poisson_mul_prefixLikelihood hL, lintegral_hybridExpLaw_eq ht _ (hΦ n)]
  · simp only [g, hn, ↓reduceIte, lintegral_zero, mul_zero]

/-- Over the remaining time `s ≤ L`, a slow count plus an independent count of mean `t * L`
dominates a unit-rate count. -/
private theorem poisson_remaining_time_le {t L s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hsL : s ≤ L) {H : ℕ → ℝ≥0∞} (hH : Monotone H) :
    ∑' j : ℕ, ENNReal.ofReal (Real.exp (-s) * s ^ j / j.factorial) * H j ≤
      ∑' a : ℕ, ENNReal.ofReal (Real.exp (-((1 - t) * s)) * ((1 - t) * s) ^ a / a.factorial) *
        ∑' b : ℕ, ENNReal.ofReal (Real.exp (-(t * L)) * (t * L) ^ b / b.factorial) * H (a + b) := by
  have hrate : s ≤ (1 - t) * s + t * L := calc
    s = (1 - t) * s + t * s := by rw [← add_mul, sub_add_cancel, one_mul]
    _ ≤ _ := by gcongr
  have h := tsum_poisson_mono hs hrate hH
  rw [← tsum_poisson_add (mul_nonneg (sub_nonneg.mpr ht') hs) (mul_nonneg ht (hs.trans hsL))]
    at h
  simpa only [mul_assoc, ENNReal.tsum_mul_left] using h

/-- Compare both laws over the same block, before integrating out its completion time. -/
private theorem lintegral_hybridExpLaw_countIn_ge_le {t L : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hL : 0 ≤ L) (m : ℕ) {Φ : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hΦ : ∀ n, Measurable (Φ n))
    (hmono : ∀ a b, m ≤ a → a ≤ b →
      (∫⁻ Y, Φ a Y ∂expSeqLaw 1) ≤ ∫⁻ Y, Φ b Y ∂expSeqLaw 1) :
    ∫⁻ W, (if m ≤ countIn L W then Φ (countIn L W) (shiftAfter L W) else 0)
        ∂hybridExpLaw t m ≤
      ∑' a : ℕ, if m ≤ a then ENNReal.ofReal (Real.exp (-((1 - t) * L)) *
          ((1 - t) * L) ^ a / a.factorial) *
        ∑' b : ℕ, ENNReal.ofReal (Real.exp (-(t * L)) * (t * L) ^ b / b.factorial) *
          ∫⁻ Y, Φ (a + b) Y ∂expSeqLaw 1 else 0 := by
  have hv := sub_pos.mpr ht'
  have : IsProbabilityMeasure (expMeasure (1 - t)) := isProbabilityMeasure_expMeasure hv
  have : IsProbabilityMeasure (expSeqLaw (1 - t)) := isProbabilityMeasure_expSeqLaw hv
  let H := fun n => ∫⁻ Y, Φ n Y ∂expSeqLaw 1
  let K := fun a => ∑' b : ℕ,
    ENNReal.ofReal (Real.exp (-(t * L)) * (t * L) ^ b / b.factorial) * H (a + b)
  have hH : Monotone fun j : ℕ => H (m + j) := fun _ _ h =>
    hmono _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left h m)
  have hset : MeasurableSet {W | m ≤ countIn L W} :=
    measurableSet_le measurable_const (measurable_countIn L)
  have hF : Measurable fun W =>
      if m ≤ countIn L W then Φ (countIn L W) (shiftAfter L W) else 0 :=
    Measurable.ite hset (measurable_countIn_shiftAfter L hΦ) measurable_const
  have hK : Measurable fun W => if m ≤ countIn L W then K (countIn L W) else 0 :=
    Measurable.ite hset ((show Measurable K from Measurable.of_discrete).comp
      (measurable_countIn L)) measurable_const
  calc
    _ ≤ ∫⁻ W, (if m ≤ countIn L W then K (countIn L W) else 0) ∂expSeqLaw (1 - t) := by
      rw [lintegral_hybridExpLaw_split ht' m hF]
      refine le_trans ?_ (lintegral_infinitePi_split (fun _ => expMeasure (1 - t)) m hK).symm.le
      refine lintegral_mono_ae ?_
      have hpos := ae_pi_expMeasure_pos (v := fun _ : range m => 1 - t) (fun _ => hv)
      filter_upwards [hpos] with x hx
      have hslow := lintegral_countIn_shiftAfter_glueBlock hv hL hx
        (Φ := fun n _ => K n) (fun _ => measurable_const)
      refine le_trans ?_ hslow.symm.le
      rw [lintegral_countIn_shiftAfter_glueBlock one_pos hL hx hΦ]
      split_ifs with hS
      · have hs := sub_le_self L (sum_nonneg (s := univ) fun i _ => (hx i).le)
        simp only [one_mul, lintegral_const, measure_univ, mul_one]
        simpa only [K, H, ← Nat.add_assoc] using
          poisson_remaining_time_le ht ht'.le (sub_nonneg.mpr hS) hs hH
      · exact le_rfl
    _ = _ := by
      rw [lintegral_countIn_shiftAfter hv hL
        (g := fun n _ => if m ≤ n then K n else 0) (fun _ => measurable_const)]
      refine tsum_congr fun a => ?_
      rw [lintegral_const, measure_univ, mul_one, mul_ite, mul_zero]

/-- **Single-interval domination for the hybrid law.** Draw independent Poisson counts
`a` and `b` of means `(1 - t) * L` and `t * L`. Use only `a` below `m`, and `a + b` otherwise.
This bounds the hybrid count and residual test provided its unit-rate residual average is
nondecreasing from `m` onwards. No monotonicity is required below `m`. -/
theorem lintegral_hybridExpLaw_countIn_shiftAfter_le {t L : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hL : 0 ≤ L) (rem : ℕ) {Φ : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hΦ : ∀ c, Measurable (Φ c))
    (hmono : ∀ c₁ c₂, rem ≤ c₁ → c₁ ≤ c₂ →
      (∫⁻ W', Φ c₁ W' ∂expSeqLaw 1) ≤ ∫⁻ W', Φ c₂ W' ∂expSeqLaw 1) :
    ∫⁻ W, Φ (countIn L W) (shiftAfter L W) ∂hybridExpLaw t rem ≤
      ∑' c₁ : ℕ, ∑' c₂ : ℕ,
        ENNReal.ofReal (Real.exp (-((1 - t) * L)) * ((1 - t) * L) ^ c₁ / c₁.factorial) *
        ENNReal.ofReal (Real.exp (-(t * L)) * (t * L) ^ c₂ / c₂.factorial) *
        ∫⁻ W', Φ (if c₁ < rem then c₁ else c₁ + c₂) W' ∂hybridExpLaw t (rem - c₁) := by
  have hs : MeasurableSet {W | countIn L W < rem} :=
    measurableSet_lt (measurable_countIn L) measurable_const
  rw [← lintegral_add_compl _ hs, ← lintegral_indicator hs, ← lintegral_indicator hs.compl]
  simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  refine (add_le_add (lintegral_hybridExpLaw_countIn_lt ht1 hL rem hΦ).le
    (lintegral_hybridExpLaw_countIn_ge_le ht0.le ht1 hL rem hΦ hmono)).trans_eq ?_
  rw [← tsum_add]
  refine tsum_congr fun a => ?_
  by_cases ha : a < rem
  · simp only [ha, not_le.mpr ha, ↓reduceIte, add_zero, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_left, tsum_ofReal_poisson_eq_one (mul_nonneg ht0.le hL), mul_one]
  · simp only [ha, not_lt.mp ha, ↓reduceIte, zero_add, Nat.sub_eq_zero_of_le (not_lt.mp ha),
      hybridExpLaw_zero, mul_assoc, ENNReal.tsum_mul_left]

end ProbabilityTheory
