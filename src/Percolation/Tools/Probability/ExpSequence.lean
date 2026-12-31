/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Independent exponential waits

The first wait is independent of the tail. Scaling by the rate transforms the
sequence to unit rate, and the partial sums give the arrival times.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The law of an infinite sequence of independent `Exp(v)` inter-arrival times on `ℕ → ℝ`. -/
noncomputable def expSeqLaw (v : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure v

/-- The wait law is a probability measure for positive rates. -/
theorem isProbabilityMeasure_expSeqLaw {v : ℝ} (hv : 0 < v) :
    IsProbabilityMeasure (expSeqLaw v) := by
  have : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  unfold expSeqLaw
  infer_instance

/-- The unit-rate sequence law is a probability measure. -/
instance isProbabilityMeasure_expSeqLaw_one : IsProbabilityMeasure (expSeqLaw 1) :=
  isProbabilityMeasure_expSeqLaw one_pos

/-- The `k`-th arrival time `T_k = ∑_{i < k} W_i`. -/
def waitSum (k : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, W i

/-- `T_0 = 0`. -/
@[simp]
theorem waitSum_zero (W : ℕ → ℝ) : waitSum 0 W = 0 := by
  simp [waitSum]

/-- `T_{k+1} = T_k + W_k`. -/
theorem waitSum_succ (k : ℕ) (W : ℕ → ℝ) : waitSum (k + 1) W = waitSum k W + W k :=
  Finset.sum_range_succ _ _

/-- Prepend `a` to the sequence `t`: index `0` carries `a`, index `k + 1` carries `t k`. -/
def consSeq (a : ℝ) (t : ℕ → ℝ) : ℕ → ℝ := fun k => if k = 0 then a else t (k - 1)

/-- The first wait is the prepended value. -/
@[simp]
theorem consSeq_zero (a : ℝ) (t : ℕ → ℝ) : consSeq a t 0 = a := by
  simp [consSeq]

/-- The remaining waits come from the original sequence. -/
@[simp]
theorem consSeq_succ (a : ℝ) (t : ℕ → ℝ) (k : ℕ) : consSeq a t (k + 1) = t k := by
  simp [consSeq]

/-- Arrival times shift by the prepended wait. -/
theorem waitSum_consSeq_succ (a : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    waitSum (n + 1) (consSeq a t) = a + waitSum n t := by
  induction n with
  | zero => simp [waitSum, consSeq_zero]
  | succ m ih =>
    rw [waitSum_succ (m + 1) (consSeq a t), ih, consSeq_succ, waitSum_succ m t]
    ring

/-- Splitting and rejoining a sequence leaves it unchanged. -/
theorem consSeq_self (W : ℕ → ℝ) : consSeq (W 0) (fun k => W (k + 1)) = W := by
  funext k
  cases k with
  | zero => exact consSeq_zero _ _
  | succ j => exact consSeq_succ _ _ j

/-- Prepending a wait is jointly measurable. -/
theorem measurable_consSeq : Measurable fun p : ℝ × (ℕ → ℝ) => consSeq p.1 p.2 := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | zero => simpa only [consSeq_zero] using measurable_fst
  | succ j =>
    simp only [consSeq_succ]
    exact (measurable_pi_apply j).comp measurable_snd

private theorem expMeasure_Iic_zero (v : ℝ) : expMeasure v (Set.Iic 0) = 0 := by
  rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
     withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr Iio_ae_eq_Iic.symm]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

/-- At positive rate every wait is almost surely positive. -/
theorem ae_expSeqLaw_pos {v : ℝ} (hv : 0 < v) : ∀ᵐ W ∂expSeqLaw v, ∀ k, 0 < W k := by
  have hP : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have h1 : (expSeqLaw v).map (fun W : ℕ → ℝ => W k) = expMeasure v :=
    Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure v) k
  have hset : {W : ℕ → ℝ | ¬ 0 < W k} = (fun W : ℕ → ℝ => W k) ⁻¹' Set.Iic 0 := by
    ext W
    simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply k) measurableSet_Iic, h1,
    expMeasure_Iic_zero]

/-- Integrate out the first wait independently of the remaining sequence. -/
theorem lintegral_expSeqLaw_cons {v : ℝ} (hv : 0 < v) {G : ℝ → (ℕ → ℝ) → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    ∫⁻ W, G (W 0) (fun k => W (k + 1)) ∂expSeqLaw v =
      ∫⁻ w, ∫⁻ t, G w t ∂expSeqLaw v ∂expMeasure v := by
  have hP : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  have hPP : IsProbabilityMeasure (expSeqLaw v) := by
    unfold expSeqLaw
    infer_instance
  have hiid : iIndepFun (fun (i : ℕ) (W : ℕ → ℝ) => W i) (expSeqLaw v) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure v) (X := fun _ : ℕ => (id : ℝ → ℝ))
      (fun _ => measurable_id)
  have hind : iIndep (fun i : ℕ => MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance)
      (expSeqLaw v) :=
    (iIndepFun_iff_iIndep (fun _ : ℕ => (inferInstance : MeasurableSpace ℝ))
      (fun (i : ℕ) (W : ℕ → ℝ) => W i) (expSeqLaw v)).1 hiid
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance ≤
      MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ioi 0) :=
    Set.disjoint_singleton_left.2 (lt_irrefl 0)
  have hI := indep_iSup_of_disjoint hle hind hdisj
  have hX : Measurable[⨆ i ∈ ({0} : Set ℕ),
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance] (fun W : ℕ → ℝ => W 0) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) =>
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) 0 rfl)
  have hY : Measurable[⨆ i ∈ Set.Ioi (0 : ℕ),
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance]
      (fun W : ℕ → ℝ => fun k => W (k + 1)) := by
    refine @Measurable.of_eval (ℕ → ℝ) ℕ (fun _ => ℝ)
      (⨆ i ∈ Set.Ioi (0 : ℕ), MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance)
      (fun _ => inferInstance) _ fun k => ?_
    exact Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ Set.Ioi (0 : ℕ)) =>
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) (k + 1) (Nat.succ_pos k))
  have hindep : IndepFun (fun W : ℕ → ℝ => W 0) (fun W : ℕ → ℝ => fun k => W (k + 1))
      (expSeqLaw v) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hX.comap_le) hY.comap_le
  have hm0 : Measurable (fun W : ℕ → ℝ => W 0) := measurable_pi_apply 0
  have hmT : Measurable (fun W : ℕ → ℝ => fun k => W (k + 1)) :=
    Measurable.of_eval fun k => measurable_pi_apply (k + 1)
  have hjoint := (indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hmT.aemeasurable).1
    hindep
  have hmap0 : (expSeqLaw v).map (fun W : ℕ → ℝ => W 0) = expMeasure v :=
    Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure v) 0
  have hmapT : (expSeqLaw v).map (fun W : ℕ → ℝ => fun k => W (k + 1)) = expSeqLaw v :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => expMeasure v)
      (f := fun k : ℕ => k + 1) (add_left_injective 1)
  rw [hmap0, hmapT] at hjoint
  have hpair : Measurable (fun W : ℕ → ℝ => (W 0, fun k => W (k + 1))) := hm0.prodMk hmT
  calc ∫⁻ W, G (W 0) (fun k => W (k + 1)) ∂expSeqLaw v
      = ∫⁻ p, Function.uncurry G p ∂((expSeqLaw v).map
          (fun W : ℕ → ℝ => (W 0, fun k => W (k + 1)))) := (lintegral_map hG hpair).symm
    _ = ∫⁻ p, Function.uncurry G p ∂((expMeasure v).prod (expSeqLaw v)) := by rw [hjoint]
    _ = ∫⁻ w, ∫⁻ t, G w t ∂expSeqLaw v ∂expMeasure v := lintegral_prod _ hG.aemeasurable

/-- An arrival time is measurable. -/
theorem measurable_waitSum (k : ℕ) : Measurable fun W : ℕ → ℝ => waitSum k W :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- Nonnegative waits give nondecreasing arrival times. -/
theorem waitSum_mono_of_nonneg {W : ℕ → ℝ} (hW : ∀ k, 0 ≤ W k) {a b : ℕ} (h : a ≤ b) :
    waitSum a W ≤ waitSum b W := by
  unfold waitSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ => hW i
/-- Scaling a single `Exp(v)` coordinate by `v > 0` yields `Exp(1)`. -/
theorem map_mul_expMeasure {v : ℝ} (hv : 0 < v) :
    (expMeasure v).map (fun x : ℝ => v * x) = expMeasure 1 := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_const_mul v) hs]
  have h1 : expMeasure v ((fun x => v * x) ⁻¹' s) =
      ∫⁻ x in (fun x => v * x) ⁻¹' s, exponentialPDF v x := by
    change (volume.withDensity (exponentialPDF v)) _ = _
    rw [withDensity_apply _ ((measurable_const_mul v) hs)]
  have h2 : expMeasure 1 s = ∫⁻ y in s, exponentialPDF 1 y := by
    change (volume.withDensity (exponentialPDF 1)) s = _
    rw [withDensity_apply _ hs]
  rw [h1, h2, ← lintegral_indicator ((measurable_const_mul v) hs), ← lintegral_indicator hs]
  have hpt : ∀ x : ℝ, ((fun x => v * x) ⁻¹' s).indicator (exponentialPDF v) x =
      ENNReal.ofReal v * s.indicator (exponentialPDF 1) (v * x) := by
    intro x
    by_cases hx : v * x ∈ s
    · simp only [Set.mem_preimage, hx, Set.indicator_of_mem]
      rcases lt_or_ge x 0 with hx0 | hx0
      · have hvx : v * x < 0 := mul_neg_of_pos_of_neg hv hx0
        rw [exponentialPDF_of_neg hx0, exponentialPDF_of_neg hvx, mul_zero]
      · have hvx : 0 ≤ v * x := mul_nonneg hv.le hx0
        rw [exponentialPDF_of_nonneg hx0, exponentialPDF_of_nonneg hvx,
          ← ENNReal.ofReal_mul hv.le]
        congr 1; ring_nf
    · simp only [Set.mem_preimage, hx, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hnorm : ENNReal.ofReal v * ENNReal.ofReal |v|⁻¹ = 1 := by
    rw [abs_of_pos hv, ← ENNReal.ofReal_mul hv.le, mul_inv_cancel₀ hv.ne', ENNReal.ofReal_one]
  have hmap_v : ∫⁻ x, s.indicator (exponentialPDF 1) (v * x) =
      ENNReal.ofReal |v|⁻¹ * ∫⁻ y, s.indicator (exponentialPDF 1) y := by
    have hm1 : Measurable (s.indicator (exponentialPDF 1)) :=
      (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)).indicator hs
    rw [← lintegral_map hm1 (measurable_const_mul v), Real.map_volume_mul_left hv.ne',
      lintegral_smul_measure, smul_eq_mul, abs_inv]
  rw [hmap_v, ← mul_assoc, hnorm, one_mul]

/-- Scaling every coordinate of `expSeqLaw v` (`v > 0`) by `v` yields `expSeqLaw 1`. -/
theorem map_scale_expSeqLaw {v : ℝ} (hv : 0 < v) :
    (expSeqLaw v).map (fun W k => v * W k) = expSeqLaw 1 := by
  unfold expSeqLaw
  refine (Measure.infinitePi_map_pi (μ := fun _ : ℕ => expMeasure v)
    (hμ := fun _ => isProbabilityMeasure_expMeasure hv)
    (f := fun _ (x : ℝ) => v * x) (fun _ => measurable_const_mul v)).trans ?_
  congr 1
  funext _
  exact map_mul_expMeasure hv

/-- The marginal of each wait is exponential with the specified rate. -/
theorem map_eval_expSeqLaw {v : ℝ} (hv : 0 < v) (i : ℕ) :
    (expSeqLaw v).map (fun W => W i) = expMeasure v := by
  have : IsProbabilityMeasure (expMeasure v) := isProbabilityMeasure_expMeasure hv
  exact Measure.infinitePi_map_eval (fun _ => expMeasure v) i

end ProbabilityTheory
