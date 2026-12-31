/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpSequence
public import Percolation.Tools.Probability.PoissonConvolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Arrival counts and residual waiting times

For positive rate and nonnegative horizon the count has Poisson law. The residual
sequence is independent of the count and has the original law.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Number of arrivals in `(0, L]` from inter-arrival sequence `W` (0 if `∑ W_i ≤ L`). -/
noncomputable def countIn (L : ℝ) (W : ℕ → ℝ) : ℕ :=
  open Classical in
  if h : ∃ n : ℕ, L < waitSum (n + 1) W then Nat.find h else 0

/-- The residual inter-arrival sequence after scanning an interval of length `L`: first wait is the
overshoot `T_{N+1} - L`, followed by `W_{N+1}, W_{N+2}, ...`. -/
noncomputable def shiftAfter (L : ℝ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => waitSum (countIn L W + 1) W - L
  | k + 1 => W (countIn L W + 1 + k)

/-- Translation by `L` of the exponential law restricted to `(L, ∞)`. -/
theorem lintegral_expMeasure_indicator_sub {v L : ℝ} (hL : 0 ≤ L)
    (Φ : ℝ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ w, Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w ∂expMeasure v =
      ENNReal.ofReal (Real.exp (-(v * L))) * ∫⁻ u, Φ u ∂expMeasure v := by
  have hdens : Measurable (exponentialPDF v) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal v)
  have hind : Measurable (Set.indicator (Set.Ioi L) (fun w => Φ (w - L))) :=
    Measurable.indicator (hΦ.comp (measurable_id.sub_const L)) measurableSet_Ioi
  have hL1 : ∫⁻ w, Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w ∂expMeasure v =
      ∫⁻ w, exponentialPDF v w * Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w := by
    rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
       lintegral_withDensity_eq_lintegral_mul _ hdens hind]
    rfl
  have hR1 : ∫⁻ u, Φ u ∂expMeasure v = ∫⁻ u, exponentialPDF v u * Φ u := by
    rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
       lintegral_withDensity_eq_lintegral_mul _ hdens hΦ]
    rfl
  have key : ∀ u : ℝ, v * Real.exp (-(v * (u + L))) =
      Real.exp (-(v * L)) * (v * Real.exp (-(v * u))) := fun u => by
    rw [show -(v * (u + L)) = -(v * L) + -(v * u) by ring, Real.exp_add]
    ring
  have hpt : ∀ u : ℝ, exponentialPDF v (u + L) *
      Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) (u + L) =
      ENNReal.ofReal (Real.exp (-(v * L))) *
        (exponentialPDF v u * Set.indicator (Set.Ioi 0) Φ u) := by
    intro u
    by_cases hu : 0 < u
    · have hu' : (0 : ℝ) ≤ u + L := by linarith
      have hmem : u + L ∈ Set.Ioi L := by
        rw [Set.mem_Ioi]
        linarith
      have hmem0 : u ∈ Set.Ioi (0 : ℝ) := hu
      rw [exponentialPDF_of_nonneg hu', exponentialPDF_of_nonneg hu.le]
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem0, add_sub_cancel_right]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, key u]
    · have hnot : u + L ∉ Set.Ioi L := fun h => hu (by
        have := Set.mem_Ioi.1 h
        linarith)
      have hnot0 : u ∉ Set.Ioi (0 : ℝ) := hu
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot0, mul_zero]
  rw [hL1, hR1]
  calc ∫⁻ w, exponentialPDF v w * Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w
      = ∫⁻ u, exponentialPDF v (u + L) *
          Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) (u + L) :=
        (lintegral_add_right_eq_self (fun w => exponentialPDF v w *
          Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w) L).symm
    _ = ∫⁻ u, ENNReal.ofReal (Real.exp (-(v * L))) *
          (exponentialPDF v u * Set.indicator (Set.Ioi 0) Φ u) := lintegral_congr fun u => hpt u
    _ = ENNReal.ofReal (Real.exp (-(v * L))) *
          ∫⁻ u, exponentialPDF v u * Set.indicator (Set.Ioi 0) Φ u :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-(v * L))) * ∫⁻ u, exponentialPDF v u * Φ u := by
        congr 1
        apply lintegral_congr_ae
        filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with u hu
        rcases lt_trichotomy u 0 with h | h | h
        · rw [exponentialPDF_of_neg h, zero_mul, zero_mul]
        · exact absurd (Set.mem_singleton_iff.2 h) hu
        · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from h)]

/-- The one-step integral of the Poisson weight against the exponential density. -/
theorem lintegral_expMeasure_Iic_pow {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L) (n : ℕ) :
    ∫⁻ w, Set.indicator (Set.Iic L) (fun w => ENNReal.ofReal (Real.exp (-(v * (L - w))) *
      (v * (L - w)) ^ n / n.factorial)) w ∂expMeasure v =
      ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ (n + 1) / (n + 1).factorial) := by
  set c : ℝ := Real.exp (-(v * L)) * v ^ (n + 1) / n.factorial with hc
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hv.le _))
    (Nat.cast_nonneg _)
  have hdens : Measurable (exponentialPDF v) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal v)
  have hgI : Measurable (Set.indicator (Set.Iic L) (fun w : ℝ => ENNReal.ofReal
      (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n / n.factorial))) :=
    Measurable.indicator (ENNReal.measurable_ofReal.comp (by fun_prop)) measurableSet_Iic
  have hpt : ∀ w : ℝ, exponentialPDF v w * Set.indicator (Set.Iic L)
      (fun w => ENNReal.ofReal (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n /
        n.factorial)) w = Set.indicator (Set.Icc 0 L)
      (fun w => ENNReal.ofReal (c * (L - w) ^ n)) w := by
    intro w
    by_cases hw : w ∈ Set.Icc (0 : ℝ) L
    · obtain ⟨hw0, hwL⟩ := hw
      rw [Set.indicator_of_mem (show w ∈ Set.Iic L from hwL), exponentialPDF_of_nonneg hw0,
        Set.indicator_of_mem (show w ∈ Set.Icc (0 : ℝ) L from ⟨hw0, hwL⟩),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-(v * L)) = Real.exp (-(v * w)) * Real.exp (-(v * (L - w))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hc, hexp, mul_pow]
      ring
    · by_cases hw0 : 0 ≤ w
      · have hnI : w ∉ Set.Iic L := fun h => hw ⟨hw0, h⟩
        rw [Set.indicator_of_notMem hnI, Set.indicator_of_notMem hw, mul_zero]
      · rw [exponentialPDF_of_neg (lt_of_not_ge hw0), zero_mul,
          Set.indicator_of_notMem hw]
  rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
       lintegral_withDensity_eq_lintegral_mul _ hdens hgI]
  have hint : MeasureTheory.IntegrableOn (fun w : ℝ => c * (L - w) ^ n) (Set.Icc 0 L) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) L)] (fun w : ℝ => c * (L - w) ^ n) :=
    (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun w hw =>
      mul_nonneg hc0 (pow_nonneg (by linarith [hw.2]) _))
  have hval : ∫ w in Set.Icc (0 : ℝ) L, c * (L - w) ^ n = c * (L ^ (n + 1) / (n + 1)) := by
    have h1 : ∫ w in (0 : ℝ)..L, (L - w) ^ n = L ^ (n + 1) / (n + 1) := by
      have h2 := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) (a := 0) (b := L) L
      simp only [sub_self, sub_zero] at h2
      rw [h2, integral_pow]
      simp
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
      intervalIntegral.integral_const_mul, h1]
  have hfact : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  calc ∫⁻ w, exponentialPDF v w * Set.indicator (Set.Iic L) (fun w => ENNReal.ofReal
          (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n / n.factorial)) w
      = ∫⁻ w, Set.indicator (Set.Icc 0 L) (fun w => ENNReal.ofReal (c * (L - w) ^ n)) w :=
        lintegral_congr fun w => hpt w
    _ = ∫⁻ w in Set.Icc (0 : ℝ) L, ENNReal.ofReal (c * (L - w) ^ n) :=
        lintegral_indicator measurableSet_Icc _
    _ = ENNReal.ofReal (∫ w in Set.Icc (0 : ℝ) L, c * (L - w) ^ n) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ (n + 1) / (n + 1).factorial) := by
        congr 1
        rw [hval, hc, hfact]
        push_cast
        field_simp
        ring

private theorem measurable_resid_aux (n : ℕ) (L : ℝ) :
    Measurable fun W : ℕ → ℝ => fun k : ℕ =>
      if k = 0 then waitSum (n + 1) W - L else W (n + k) := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    exact (measurable_waitSum (n + 1)).sub_const L
  · simp only [hk, ↓reduceIte]
    exact measurable_pi_apply (n + k)

private theorem resid_consSeq (n : ℕ) (L w : ℝ) (t : ℕ → ℝ) :
    (fun k : ℕ => if k = 0 then waitSum (n + 1 + 1) (consSeq w t) - L
      else consSeq w t (n + 1 + k)) =
      (fun k : ℕ => if k = 0 then waitSum (n + 1) t - (L - w) else t (n + k)) := by
  funext k
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, waitSum_consSeq_succ]
    ring
  · have h1 : n + 1 + k = (n + k) + 1 := by omega
    simp only [hk, ↓reduceIte, h1, consSeq_succ]

private theorem mem_resid_consSeq (n : ℕ) (L w : ℝ) (t : ℕ → ℝ) :
    (waitSum (n + 1) (consSeq w t) ≤ L ∧ L < waitSum (n + 1 + 1) (consSeq w t)) ↔
      (waitSum n t ≤ L - w ∧ L - w < waitSum (n + 1) t) := by
  rw [waitSum_consSeq_succ, waitSum_consSeq_succ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private theorem indicator_resid_consSeq (F : (ℕ → ℝ) → ℝ≥0∞) (n : ℕ) (L w : ℝ)
    (t : ℕ → ℝ) :
    Set.indicator {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧ L < waitSum (n + 1 + 1) W}
      (fun W => F (fun k => if k = 0 then waitSum (n + 1 + 1) W - L
        else W (n + 1 + k))) (consSeq w t) =
    Set.indicator {t : ℕ → ℝ | waitSum n t ≤ L - w ∧ L - w < waitSum (n + 1) t}
      (fun t => F (fun k => if k = 0 then waitSum (n + 1) t - (L - w) else t (n + k))) t := by
  by_cases h : waitSum n t ≤ L - w ∧ L - w < waitSum (n + 1) t
  · have h' : consSeq w t ∈ {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧
        L < waitSum (n + 1 + 1) W} := (mem_resid_consSeq n L w t).2 h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem (show t ∈ {t : ℕ → ℝ |
      waitSum n t ≤ L - w ∧ L - w < waitSum (n + 1) t} from h), resid_consSeq]
  · have h' : consSeq w t ∉ {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧
        L < waitSum (n + 1 + 1) W} := fun h'' => h ((mem_resid_consSeq n L w t).1 h'')
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem (show t ∉ {t : ℕ → ℝ |
      waitSum n t ≤ L - w ∧ L - w < waitSum (n + 1) t} from h)]

/-- Stopped exponential-wait statistic vanishes for negative levels. -/
private theorem lintegral_resid_neg {v : ℝ} (hv : 0 < v) (F : (ℕ → ℝ) → ℝ≥0∞) (n : ℕ)
    {L : ℝ} (hL : L < 0) :
    ∫⁻ W, Set.indicator {W : ℕ → ℝ | waitSum n W ≤ L ∧ L < waitSum (n + 1) W}
      (fun W => F (fun k => if k = 0 then waitSum (n + 1) W - L else W (n + k))) W
        ∂expSeqLaw v = 0 := by
  calc ∫⁻ W, Set.indicator {W : ℕ → ℝ | waitSum n W ≤ L ∧ L < waitSum (n + 1) W}
        (fun W => F (fun k => if k = 0 then waitSum (n + 1) W - L else W (n + k))) W
          ∂expSeqLaw v = ∫⁻ _, 0 ∂expSeqLaw v := by
        apply lintegral_congr_ae
        filter_upwards [ae_expSeqLaw_pos hv] with W hW
        apply Set.indicator_of_notMem
        rintro ⟨h1, _⟩
        have h0 : 0 ≤ waitSum n W := by
          unfold waitSum
          exact Finset.sum_nonneg fun i _ => (hW i).le
        linarith
    _ = 0 := by simp

private theorem indicator_zero_resid (F : (ℕ → ℝ) → ℝ≥0∞) {L : ℝ} (hL : 0 ≤ L) (W : ℕ → ℝ) :
    Set.indicator {W : ℕ → ℝ | waitSum 0 W ≤ L ∧ L < waitSum (0 + 1) W}
      (fun W => F (fun k => if k = 0 then waitSum (0 + 1) W - L else W (0 + k))) W =
    Set.indicator (Set.Ioi L) (fun w' => F (consSeq (w' - L) (fun k => W (k + 1)))) (W 0) := by
  have hw1 : waitSum (0 + 1) W = W 0 := by simp [waitSum]
  have hw0 : waitSum 0 W = 0 := waitSum_zero W
  have hR : (fun k : ℕ => if k = 0 then waitSum (0 + 1) W - L else W (0 + k)) =
      consSeq (W 0 - L) (fun k => W (k + 1)) := by
    funext k
    cases k with
    | zero => simp [consSeq_zero, hw1]
    | succ j => simp [consSeq_succ]
  by_cases h : L < W 0
  · have hmem : W ∈ {W : ℕ → ℝ | waitSum 0 W ≤ L ∧ L < waitSum (0 + 1) W} :=
      ⟨by rw [hw0]; exact hL, by rw [hw1]; exact h⟩
    simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (show W 0 ∈ Set.Ioi L from h)]
    exact congrArg F hR
  · have hnmem : W ∉ {W : ℕ → ℝ | waitSum 0 W ≤ L ∧ L < waitSum (0 + 1) W} :=
      fun hm => h (by rw [← hw1]; exact hm.2)
    simp only [Set.indicator_of_notMem hnmem,
      Set.indicator_of_notMem (show W 0 ∉ Set.Ioi L from h)]

/-- Closed form of the stopped residual integral: the event `{countIn = n}` at level `L` with
residual `F`, integrated against `expSeqLaw v`, is `e^{-vL} (vL)^n / n!` times `E F`. -/
private theorem lintegral_resid_closed {v : ℝ} (hv : 0 < v) (F : (ℕ → ℝ) → ℝ≥0∞)
    (hF : Measurable F) (n : ℕ) : ∀ L : ℝ, 0 ≤ L →
    ∫⁻ W, Set.indicator {W : ℕ → ℝ | waitSum n W ≤ L ∧ L < waitSum (n + 1) W}
      (fun W => F (fun k => if k = 0 then waitSum (n + 1) W - L else W (n + k))) W
        ∂expSeqLaw v =
      ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ n / n.factorial) *
        ∫⁻ W, F W ∂expSeqLaw v := by
  have hP : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have hPP : IsProbabilityMeasure (expSeqLaw v) := by
    unfold expSeqLaw
    infer_instance
  induction n with
  | zero =>
    intro L hL
    set Φ : ℝ → ℝ≥0∞ := fun u => ∫⁻ t, F (consSeq u t) ∂expSeqLaw v with hΦdef
    have hFc : Measurable (Function.uncurry fun (u : ℝ) (t : ℕ → ℝ) => F (consSeq u t)) :=
      hF.comp measurable_consSeq
    have hΦm : Measurable Φ := hFc.lintegral_prod_right'
    have hGb : Measurable (Function.uncurry fun (w : ℝ) (t : ℕ → ℝ) =>
        Set.indicator (Set.Ioi L) (fun w' => F (consSeq (w' - L) t)) w) := by
      have hs : MeasurableSet {p : ℝ × (ℕ → ℝ) | p.1 ∈ Set.Ioi L} :=
        measurableSet_Ioi.preimage measurable_fst
      have hf : Measurable (fun p : ℝ × (ℕ → ℝ) => F (consSeq (p.1 - L) p.2)) :=
        hF.comp (measurable_consSeq.comp ((measurable_fst.sub_const L).prodMk measurable_snd))
      convert hf.indicator hs using 1
      funext p
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq]
    have hinner : ∀ w : ℝ, ∫⁻ t, Set.indicator (Set.Ioi L) (fun w' => F (consSeq (w' - L) t)) w
        ∂expSeqLaw v = Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w := by
      intro w
      by_cases hw : w ∈ Set.Ioi L
      · exact (lintegral_congr fun t => Set.indicator_of_mem hw _).trans
          (Set.indicator_of_mem hw (fun w => Φ (w - L))).symm
      · calc ∫⁻ t, Set.indicator (Set.Ioi L) (fun w' => F (consSeq (w' - L) t)) w
              ∂expSeqLaw v = ∫⁻ _, (0 : ℝ≥0∞) ∂expSeqLaw v :=
                lintegral_congr fun t => Set.indicator_of_notMem hw _
          _ = 0 := by simp
          _ = Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w :=
                (Set.indicator_of_notMem hw _).symm
    have hΦint : ∫⁻ u, Φ u ∂expMeasure v = ∫⁻ W, F W ∂expSeqLaw v := by
      calc ∫⁻ u, Φ u ∂expMeasure v = ∫⁻ u, ∫⁻ t, F (consSeq u t) ∂expSeqLaw v ∂expMeasure v :=
            rfl
        _ = ∫⁻ W, F (consSeq (W 0) (fun k => W (k + 1))) ∂expSeqLaw v :=
            (lintegral_expSeqLaw_cons hv hFc).symm
        _ = ∫⁻ W, F W ∂expSeqLaw v := lintegral_congr fun W => by rw [consSeq_self]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    calc ∫⁻ W, Set.indicator {W : ℕ → ℝ | waitSum 0 W ≤ L ∧ L < waitSum (0 + 1) W}
          (fun W => F (fun k => if k = 0 then waitSum (0 + 1) W - L else W (0 + k))) W
            ∂expSeqLaw v
        = ∫⁻ W, (fun (w : ℝ) (t : ℕ → ℝ) => Set.indicator (Set.Ioi L)
            (fun w' => F (consSeq (w' - L) t)) w) (W 0) (fun k => W (k + 1)) ∂expSeqLaw v :=
          lintegral_congr fun W => indicator_zero_resid F hL W
      _ = ∫⁻ w, ∫⁻ t, Set.indicator (Set.Ioi L) (fun w' => F (consSeq (w' - L) t)) w
            ∂expSeqLaw v ∂expMeasure v := lintegral_expSeqLaw_cons hv hGb
      _ = ∫⁻ w, Set.indicator (Set.Ioi L) (fun w => Φ (w - L)) w ∂expMeasure v :=
          lintegral_congr fun w => hinner w
      _ = ENNReal.ofReal (Real.exp (-(v * L))) * ∫⁻ u, Φ u ∂expMeasure v :=
          lintegral_expMeasure_indicator_sub hL Φ hΦm
      _ = ENNReal.ofReal (Real.exp (-(v * L))) * ∫⁻ W, F W ∂expSeqLaw v := by
          rw [hΦint]
  | succ n ih =>
    intro L hL
    have hSm : MeasurableSet {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧ L < waitSum (n + 1 + 1) W} :=
      (measurableSet_le (measurable_waitSum (n + 1)) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_waitSum (n + 1 + 1)))
    have hFm : Measurable (fun W : ℕ → ℝ => F (fun k => if k = 0 then waitSum (n + 1 + 1) W - L
        else W (n + 1 + k))) :=
      hF.comp (measurable_resid_aux (n + 1) L)
    have hGm : Measurable (Function.uncurry fun (w : ℝ) (t : ℕ → ℝ) =>
        Set.indicator {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧ L < waitSum (n + 1 + 1) W}
          (fun W => F (fun k => if k = 0 then waitSum (n + 1 + 1) W - L
            else W (n + 1 + k))) (consSeq w t)) :=
      (hFm.indicator hSm).comp measurable_consSeq
    have hgI : Measurable (Set.indicator (Set.Iic L) (fun w : ℝ => ENNReal.ofReal
        (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n / n.factorial))) :=
      Measurable.indicator (ENNReal.measurable_ofReal.comp (by fun_prop)) measurableSet_Iic
    have hstep : ∀ w : ℝ, ∫⁻ t, Set.indicator {t : ℕ → ℝ | waitSum n t ≤ L - w ∧
        L - w < waitSum (n + 1) t}
          (fun t => F (fun k => if k = 0 then waitSum (n + 1) t - (L - w) else t (n + k))) t
            ∂expSeqLaw v = Set.indicator (Set.Iic L) (fun w : ℝ => ENNReal.ofReal
              (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n / n.factorial)) w *
              ∫⁻ W, F W ∂expSeqLaw v := by
      intro w
      by_cases hw : w ∈ Set.Iic L
      · rw [Set.indicator_of_mem hw]
        exact ih (L - w) (by linarith [Set.mem_Iic.1 hw])
      · rw [Set.indicator_of_notMem hw, zero_mul]
        exact lintegral_resid_neg hv F n (by linarith [not_le.1 (show ¬ w ≤ L from hw)])
    calc ∫⁻ W, Set.indicator {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧ L < waitSum (n + 1 + 1) W}
          (fun W => F (fun k => if k = 0 then waitSum (n + 1 + 1) W - L else W (n + 1 + k))) W
            ∂expSeqLaw v
        = ∫⁻ W, (fun (w : ℝ) (t : ℕ → ℝ) => Set.indicator
            {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧ L < waitSum (n + 1 + 1) W}
            (fun W => F (fun k => if k = 0 then waitSum (n + 1 + 1) W - L else W (n + 1 + k)))
            (consSeq w t)) (W 0) (fun k => W (k + 1)) ∂expSeqLaw v :=
          lintegral_congr fun W => by simp only [consSeq_self]
      _ = ∫⁻ w, ∫⁻ t, Set.indicator {W : ℕ → ℝ | waitSum (n + 1) W ≤ L ∧
            L < waitSum (n + 1 + 1) W}
            (fun W => F (fun k => if k = 0 then waitSum (n + 1 + 1) W - L else W (n + 1 + k)))
            (consSeq w t) ∂expSeqLaw v ∂expMeasure v := lintegral_expSeqLaw_cons hv hGm
      _ = ∫⁻ w, ∫⁻ t, Set.indicator {t : ℕ → ℝ | waitSum n t ≤ L - w ∧
            L - w < waitSum (n + 1) t}
            (fun t => F (fun k => if k = 0 then waitSum (n + 1) t - (L - w) else t (n + k))) t
              ∂expSeqLaw v ∂expMeasure v :=
          lintegral_congr fun w => lintegral_congr fun t => indicator_resid_consSeq F n L w t
      _ = ∫⁻ w, Set.indicator (Set.Iic L) (fun w : ℝ => ENNReal.ofReal
            (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n / n.factorial)) w *
            ∫⁻ W, F W ∂expSeqLaw v ∂expMeasure v := lintegral_congr hstep
      _ = (∫⁻ w, Set.indicator (Set.Iic L) (fun w : ℝ => ENNReal.ofReal
            (Real.exp (-(v * (L - w))) * (v * (L - w)) ^ n / n.factorial)) w
              ∂expMeasure v) * ∫⁻ W, F W ∂expSeqLaw v := lintegral_mul_const _ hgI
      _ = ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ (n + 1) / (n + 1).factorial) *
            ∫⁻ W, F W ∂expSeqLaw v := by
          rw [lintegral_expMeasure_Iic_pow hv hL n]

/-- The count on the half-open interval between successive arrivals. -/
theorem countIn_eq_of_mem {L : ℝ} {W : ℕ → ℝ} (hW : ∀ k, 0 < W k)
    {n : ℕ} (hn : waitSum n W ≤ L ∧ L < waitSum (n + 1) W) : countIn L W = n := by
  have hex : ∃ m : ℕ, L < waitSum (m + 1) W := ⟨n, hn.2⟩
  unfold countIn
  rw [dite_eq_left hex]
  refine (Nat.find_eq_iff hex).2 ⟨hn.2, fun m hm => ?_⟩
  have h1 : waitSum (m + 1) W ≤ waitSum n W := waitSum_mono_of_nonneg (fun k => (hW k).le) hm
  exact not_lt.2 (le_trans h1 hn.1)

/-- Given the count, the remaining waits start with the overshoot. -/
theorem shiftAfter_eq_of_count {L : ℝ} {W : ℕ → ℝ} {n : ℕ} (hc : countIn L W = n) :
    shiftAfter L W = fun k : ℕ => if k = 0 then waitSum (n + 1) W - L else W (n + k) := by
  funext k
  cases k with
  | zero => simp [shiftAfter, hc]
  | succ j =>
    have h : n + 1 + j = n + (j + 1) := by omega
    simp only [shiftAfter, hc, h, Nat.add_one_ne_zero, ↓reduceIte]

/-- **Single-interval memorylessness**: under `expSeqLaw v` (`v > 0`) and `L ≥ 0`, `countIn L W`
has law `Poisson(v * L)` independently of `shiftAfter L W`, which has law `expSeqLaw v`. -/
theorem lintegral_countIn_shiftAfter {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L)
    {g : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) :
    ∫⁻ W, g (countIn L W) (shiftAfter L W) ∂expSeqLaw v =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ n / n.factorial) *
        ∫⁻ W', g n W' ∂expSeqLaw v := by
  have hP : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have hPP : IsProbabilityMeasure (expSeqLaw v) := by
    unfold expSeqLaw
    infer_instance
  set A : ℕ → Set (ℕ → ℝ) := fun n =>
    {W : ℕ → ℝ | waitSum n W ≤ L ∧ L < waitSum (n + 1) W} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_le (measurable_waitSum n) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_waitSum (n + 1)))
  have hPosm : MeasurableSet {W : ℕ → ℝ | ∀ k, 0 < W k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)
  have hpos := ae_expSeqLaw_pos hv
  have huniq : ∀ W : ℕ → ℝ, (∀ k, 0 < W k) → ∀ n m, W ∈ A n → W ∈ A m → n = m := by
    intro W hW n m hn hm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := waitSum_mono_of_nonneg (fun k => (hW k).le) (show n + 1 ≤ m from h)
      have h2 : waitSum m W ≤ L := hm.1
      have h3 : L < waitSum (n + 1) W := hn.2
      linarith
    · have h1 := waitSum_mono_of_nonneg (fun k => (hW k).le) (show m + 1 ≤ n from h)
      have h2 : waitSum n W ≤ L := hn.1
      have h3 : L < waitSum (m + 1) W := hm.2
      linarith
  have hμA : ∀ n, expSeqLaw v (A n) =
      ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ n / n.factorial) := by
    intro n
    have h := lintegral_resid_closed hv (fun _ => (1 : ℝ≥0∞)) measurable_const n L hL
    calc expSeqLaw v (A n) = ∫⁻ W, Set.indicator (A n) (fun _ => (1 : ℝ≥0∞)) W ∂expSeqLaw v :=
          (lintegral_indicator_one (hAm n)).symm
      _ = ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ n / n.factorial) *
            ∫⁻ W, (fun _ => (1 : ℝ≥0∞)) W ∂expSeqLaw v := h
      _ = ENNReal.ofReal (Real.exp (-(v * L)) * (v * L) ^ n / n.factorial) := by simp
  have hPosdisj : Pairwise (Function.onFun Disjoint fun n => A n ∩ {W : ℕ → ℝ | ∀ k, 0 < W k}) := by
    intro n m hnm
    exact Set.disjoint_left.2 fun W hn hm => hnm (huniq W hn.2 n m hn.1 hm.1)
  have hcov : ∀ᵐ W ∂expSeqLaw v, W ∈ ⋃ n, A n := by
    have hmeasU : expSeqLaw v (⋃ n, A n ∩ {W : ℕ → ℝ | ∀ k, 0 < W k}) = 1 := by
      rw [measure_iUnion hPosdisj fun n => (hAm n).inter hPosm]
      have hinter : ∀ n, expSeqLaw v (A n ∩ {W : ℕ → ℝ | ∀ k, 0 < W k}) = expSeqLaw v (A n) :=
        fun n => measure_inter_conull (ae_iff.1 hpos)
      simp only [hinter, hμA]
      exact tsum_ofReal_poisson_eq_one (mul_nonneg hv.le hL)
    have hBm : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hAm
    have hsub : (⋃ n, A n ∩ {W : ℕ → ℝ | ∀ k, 0 < W k}) ⊆ ⋃ n, A n :=
      Set.iUnion_mono fun n => Set.inter_subset_left
    have h1 : expSeqLaw v (⋃ n, A n) = 1 :=
      le_antisymm prob_le_one (hmeasU ▸ measure_mono hsub)
    exact ae_iff.2 ((prob_compl_eq_zero_iff hBm).2 h1)
  have hterm : ∀ n, Measurable (fun W : ℕ → ℝ => Set.indicator (A n)
      (fun W => g n (fun k => if k = 0 then waitSum (n + 1) W - L else W (n + k))) W) :=
    fun n => Measurable.indicator ((hg n).comp (measurable_resid_aux n L)) (hAm n)
  have hfin : ∫⁻ W, g (countIn L W) (shiftAfter L W) ∂expSeqLaw v =
      ∫⁻ W, ∑' n, Set.indicator (A n)
        (fun W => g n (fun k => if k = 0 then waitSum (n + 1) W - L else W (n + k))) W
          ∂expSeqLaw v := by
    apply lintegral_congr_ae
    filter_upwards [hpos, hcov] with W hpW hcW
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hcW
    rw [tsum_eq_single n]
    · have hc := countIn_eq_of_mem hpW hn
      rw [Set.indicator_of_mem hn, hc, shiftAfter_eq_of_count hc]
    · intro m hm
      apply Set.indicator_of_notMem
      intro hmW
      exact hm (huniq W hpW m n hmW hn)
  rw [hfin, lintegral_tsum fun n => (hterm n).aemeasurable]
  exact tsum_congr fun n => lintegral_resid_closed hv (g n) (hg n) n L hL

end ProbabilityTheory
