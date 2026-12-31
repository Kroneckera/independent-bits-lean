/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpSequence
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Differentiating a finite product of exponential laws

The finite product density has a locally integrable derivative bound and its score
has an explicit second moment.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The density of `Exp(v)` on `[0, ∞)`, as a real number. -/
private theorem expProduct_toReal_exponentialPDF {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (exponentialPDF v t).toReal =
      (Set.Ici (0 : ℝ)).indicator (fun t => v * Real.exp (-(v * t))) t := by
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 ht), exponentialPDF_of_nonneg ht,
      ENNReal.toReal_ofReal (mul_nonneg hv.le (Real.exp_pos _).le)]
  · rw [Set.indicator_of_notMem (fun h => ht (Set.mem_Ici.1 h)),
      exponentialPDF_of_neg (not_le.1 ht), ENNReal.toReal_zero]

/-- Integrals against `Exp(v)` are integrals over `(0, ∞)` of `v exp(-v t) f t`. -/
private theorem expProduct_integral_expMeasure {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    ∫ t, f t ∂(expMeasure v) = ∫ t in Set.Ioi 0, v * Real.exp (-(v * t)) * f t := by
  have hm : Measurable (exponentialPDF v) := (measurable_exponentialPDFReal v).ennreal_ofReal
  have key : ∀ t, (exponentialPDF v t).toReal • f t =
      (Set.Ici (0 : ℝ)).indicator (fun t => v * Real.exp (-(v * t)) * f t) t := by
    intro t
    rw [expProduct_toReal_exponentialPDF hv t, smul_eq_mul]
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
  rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp_rw [key]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- Integrability against `Exp(v)` from integrability of `v exp(-v t) f t` on `(0, ∞)`. -/
private theorem expProduct_integrable_expMeasure {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hI : IntegrableOn (fun t => v * Real.exp (-(v * t)) * f t) (Set.Ioi 0)) :
    Integrable f (expMeasure v) := by
  have hm : Measurable (exponentialPDF v) := (measurable_exponentialPDFReal v).ennreal_ofReal
  have key : (fun t => (exponentialPDF v t).toReal • f t) =
      (Set.Ici (0 : ℝ)).indicator (fun t => v * Real.exp (-(v * t)) * f t) := by
    funext t
    rw [expProduct_toReal_exponentialPDF hv t, smul_eq_mul]
    by_cases ht : t ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
  rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
    integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    key, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact hI

/-- The integrand `v exp(-v t) t ^ k` is integrable on `(0, ∞)`. -/
private theorem expProduct_integrableOn_pow {v : ℝ} (hv : 0 < v) (k : ℕ) :
    IntegrableOn (fun t => v * Real.exp (-(v * t)) * t ^ k) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := v)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) one_pos hv
  have h2 : IntegrableOn (fun t => v * (t ^ (k : ℝ) * Real.exp (-v * t ^ (1 : ℝ))))
      (Set.Ioi 0) := Integrable.const_mul h v
  refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one, Real.rpow_natCast, neg_mul]
  ring

/-- Mean of `Exp(v)`. -/
private theorem expProduct_mean_expMeasure {v : ℝ} (hv : 0 < v) :
    ∫ t, t ∂(expMeasure v) = 1 / v := by
  have h2 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(v * t)) = 1 / v ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := v) (by norm_num) hv
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [h, hG2, Real.rpow_two]
    ring
  rw [expProduct_integral_expMeasure hv]
  have e : ∫ t in Set.Ioi (0 : ℝ), v * Real.exp (-(v * t)) * t =
      v * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(v * t)) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  rw [e, h2]
  field_simp

/-- Second moment of `Exp(v)`. -/
private theorem expProduct_sq_expMeasure {v : ℝ} (hv : 0 < v) :
    ∫ t, t ^ 2 ∂(expMeasure v) = 2 / v ^ 2 := by
  have hG : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h3 : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(v * t)) = 2 / v ^ 3 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := v) (by norm_num) hv
    simp only [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
    rw [h, hG, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [expProduct_integral_expMeasure hv]
  have e : ∫ t in Set.Ioi (0 : ℝ), v * Real.exp (-(v * t)) * t ^ 2 =
      v * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(v * t)) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  rw [e, h3]
  field_simp

/-- The identity function is square integrable under `Exp(v)`. -/
private theorem expProduct_memLp_expMeasure {v : ℝ} (hv : 0 < v) :
    MemLp (fun t : ℝ => t) 2 (expMeasure v) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  exact expProduct_integrable_expMeasure hv (expProduct_integrableOn_pow hv 2)

/-- `Exp(v)` has exponential moments of every rate `c < v`. -/
private theorem expProduct_integrable_exp {v c : ℝ} (hv : 0 < v) (hc : c < v) :
    Integrable (fun t : ℝ => Real.exp (c * t)) (expMeasure v) := by
  refine expProduct_integrable_expMeasure hv ?_
  have h : IntegrableOn (fun t => v * Real.exp (-(v - c) * t)) (Set.Ioi 0) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 (sub_pos.2 hc : (0 : ℝ) < v - c)) v
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [mul_assoc, ← Real.exp_add, show -(v - c) * t = -(v * t) + c * t by ring]

/-- Almost surely all coordinates of the product of exponential laws are positive. -/
private theorem expProduct_ae_pos {ι : Type*} [Fintype ι] {v : ℝ}
    [IsProbabilityMeasure (expMeasure v)] :
    ∀ᵐ x ∂(Measure.pi fun _ : ι => expMeasure v), ∀ i, 0 < x i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have h0 : expMeasure v (Set.Iic 0) = 0 := by
    rw [show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
      withDensity_apply _ measurableSet_Iic, setLIntegral_congr Iio_ae_eq_Iic.symm]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hset : {x : ι → ℝ | ¬ 0 < x i} = Function.eval i ⁻¹' Set.Iic 0 := by
    ext x
    simp
  rw [hset, (measurePreserving_eval (fun _ : ι => expMeasure v) i).measure_preimage
    measurableSet_Iic.nullMeasurableSet, h0]

/-- Product of `withDensity` measures: the density of the product is the product of densities. -/
private theorem expProduct_pi_withDensity {ι : Type*} [Fintype ι] {ν ρ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, SigmaFinite (ρ i)] {h : ι → ℝ → ENNReal}
    (hh : ∀ i, Measurable (h i)) (hρ : ∀ i, ρ i = (ν i).withDensity (h i)) :
    Measure.pi ρ = (Measure.pi ν).withDensity (fun x => ∏ i, h i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hsm : ∀ i, Measurable fun x : ι → ℝ => (s i).indicator (h i) (x i) := fun i =>
    ((hh i).indicator (hs i)).comp (measurable_pi_apply i)
  have hX : iIndepFun (fun i (x : ι → ℝ) => (s i).indicator (h i) (x i)) (Measure.pi ν) :=
    iIndepFun_pi (X := fun i => (s i).indicator (h i))
      fun i => ((hh i).indicator (hs i)).aemeasurable
  have hmarg : ∀ i, ∫⁻ x, (s i).indicator (h i) (x i) ∂(Measure.pi ν) =
      ∫⁻ x, (s i).indicator (h i) x ∂(ν i) := fun i => by
    have hmap : Measure.map (fun x : ι → ℝ => x i) (Measure.pi ν) = ν i :=
      (measurePreserving_eval ν i).map_eq
    rw [← lintegral_map ((hh i).indicator (hs i)) (measurable_pi_apply i), hmap]
  have key : (Set.univ.pi s).indicator (fun x : ι → ℝ => ∏ i, h i (x i)) =
      fun x => ∏ i, (s i).indicator (h i) (x i) := by
    funext x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 hx)]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i) _).symm
    · obtain ⟨j, hj⟩ := not_forall.1 hx
      rw [Set.indicator_of_notMem (fun hm => hj (Set.mem_univ_pi.1 hm j))]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  have hR : ∀ i, ρ i (s i) = ∫⁻ x, (s i).indicator (h i) x ∂(ν i) := fun i => by
    rw [hρ i, withDensity_apply _ (hs i), lintegral_indicator (hs i)]
  have hP := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi ν) Finset.univ
    (fun i (x : ι → ℝ) => (s i).indicator (h i) (x i)) hX hsm
  simp only [hmarg] at hP
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs), key]
  simp only [hR]
  exact hP

/-- The density `(u / v) ^ n exp(-(u - v) S)` of `Measure.pi (Exp u)` with respect to
`Measure.pi (Exp v)`, where `n` is the cardinality and `S = ∑ i, x i`. -/
noncomputable def expProductDensity {ι : Type*} [Fintype ι] (u v : ℝ) (x : ι → ℝ) : ℝ :=
  (u / v) ^ Fintype.card ι * Real.exp (-((u - v) * ∑ i, x i))

private theorem expProductDensity_nonneg {ι : Type*} [Fintype ι] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (x : ι → ℝ) : 0 ≤ expProductDensity u v x := by
  unfold expProductDensity
  positivity

private theorem expProductDensity_self {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v) (x : ι → ℝ) :
    expProductDensity v v x = 1 := by
  unfold expProductDensity
  rw [div_self hv.ne', one_pow, sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul]

private theorem expProductDensity_measurable {ι : Type*} [Fintype ι] (u v : ℝ) :
    Measurable (expProductDensity (ι := ι) u v) := by
  unfold expProductDensity
  fun_prop

private theorem expProduct_prod_eq {ι : Type*} [Fintype ι] (u v : ℝ) (x : ι → ℝ) :
    ∏ i, (u / v) * Real.exp (-((u - v) * x i)) = expProductDensity u v x := by
  have hs : -((u - v) * ∑ i, x i) = ∑ i, -((u - v) * x i) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  unfold expProductDensity
  rw [hs, Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private theorem expProduct_ofReal_dens {ι : Type*} [Fintype ι] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (x : ι → ℝ) : ENNReal.ofReal (expProductDensity u v x) =
      ∏ i, ENNReal.ofReal ((u / v) * Real.exp (-((u - v) * x i))) := by
  rw [← expProduct_prod_eq u v x, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  positivity

/-- Density of `Exp(u)` with respect to `Exp(v)` on the real line. -/
private theorem expProduct_expMeasure_density {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    expMeasure u = (expMeasure v).withDensity
      (fun t => ENNReal.ofReal ((u / v) * Real.exp (-((u - v) * t)))) := by
  have hm1 : Measurable (exponentialPDF v) := (measurable_exponentialPDFReal v).ennreal_ofReal
  have hm2 : Measurable (fun t : ℝ => ENNReal.ofReal ((u / v) * Real.exp (-((u - v) * t)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [show expMeasure u = volume.withDensity (exponentialPDF u) from rfl,
    show expMeasure v = volume.withDensity (exponentialPDF v) from rfl,
    ← withDensity_mul volume hm1 hm2]
  congr 1
  funext t
  by_cases ht : 0 ≤ t
  · rw [Pi.mul_apply, exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
      ← ENNReal.ofReal_mul (mul_nonneg hv.le (Real.exp_pos _).le)]
    congr 1
    have e : Real.exp (-(v * t)) * Real.exp (-((u - v) * t)) = Real.exp (-(u * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hvu : v * (u / v) = u := by field_simp
    calc u * Real.exp (-(u * t))
        = (v * (u / v)) * (Real.exp (-(v * t)) * Real.exp (-((u - v) * t))) := by
          rw [hvu, e]
      _ = v * Real.exp (-(v * t)) * ((u / v) * Real.exp (-((u - v) * t))) := by ring
  · rw [Pi.mul_apply, exponentialPDF_of_neg (not_le.1 ht), exponentialPDF_of_neg (not_le.1 ht),
      zero_mul]

/-- The density of the product of exponential laws `Exp(u)` with respect to `Exp(v)`. -/
private theorem expProduct_pi_expMeasure {ι : Type*} [Fintype ι] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure u)] [IsProbabilityMeasure (expMeasure v)] :
    Measure.pi (fun _ : ι => expMeasure u) =
      (Measure.pi (fun _ : ι => expMeasure v)).withDensity
        (fun x => ENNReal.ofReal (expProductDensity u v x)) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((u / v) * Real.exp (-((u - v) * t)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [expProduct_pi_withDensity (ν := fun _ : ι => expMeasure v) (ρ := fun _ : ι => expMeasure u)
    (h := fun _ t => ENNReal.ofReal ((u / v) * Real.exp (-((u - v) * t))))
    (fun _ => hm) (fun _ => expProduct_expMeasure_density hu hv)]
  congr 1
  funext x
  rw [expProduct_ofReal_dens hu hv x]

/-- Real-valued form of the density identity for `Measure.pi (Exp u)`. -/
theorem expProduct_real_density {ι : Type*} [Fintype ι] {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure u)] [IsProbabilityMeasure (expMeasure v)]
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    (Measure.pi fun _ : ι => expMeasure u).real B =
      ∫ x, B.indicator (expProductDensity u v) x ∂(Measure.pi fun _ : ι => expMeasure v) := by
  have hf : Measurable fun x : ι → ℝ => ENNReal.ofReal (expProductDensity u v x) :=
    (expProductDensity_measurable (ι := ι) u v).ennreal_ofReal
  rw [expProduct_pi_expMeasure hu hv, withDensity_real_apply_eq_integral hf.aemeasurable
    (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hB.nullMeasurableSet,
    integral_indicator hB]
  exact setIntegral_congr_fun hB fun x _ => ENNReal.toReal_ofReal (expProductDensity_nonneg hu hv x)

/-- Each coordinate of the product of exponential laws has mean `1 / v`. -/
private theorem expProduct_integral_coord {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] (i : ι) :
    ∫ x, x i ∂(Measure.pi fun _ : ι => expMeasure v) = 1 / v := by
  have hmap : Measure.map (fun x : ι → ℝ => x i) (Measure.pi fun _ : ι => expMeasure v) =
      expMeasure v := (measurePreserving_eval (fun _ : ι => expMeasure v) i).map_eq
  have h := integral_map (μ := Measure.pi fun _ : ι => expMeasure v)
    (φ := fun x : ι → ℝ => x i) (f := fun t : ℝ => t)
    (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable
  rw [hmap, expProduct_mean_expMeasure hv] at h
  exact h.symm

/-- Each coordinate of the product of exponential laws is square integrable. -/
theorem expProduct_memLp_coord {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] (i : ι) :
    MemLp (fun x : ι → ℝ => x i) 2 (Measure.pi fun _ : ι => expMeasure v) :=
  (expProduct_memLp_expMeasure hv).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => expMeasure v) i)

/-- The sum of the coordinates of the product of exponential laws has mean `card ι / v`. -/
theorem expProduct_integral_sum {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] :
    ∫ x, ∑ i, x i ∂(Measure.pi fun _ : ι => expMeasure v) = Fintype.card ι / v := by
  rw [integral_finsetSum Finset.univ fun i _ => (expProduct_memLp_coord hv i).integrable one_le_two]
  simp only [expProduct_integral_coord hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Second moment of `card ι / v - ∑ x i`: its integral is `card ι / v ^ 2`. -/
theorem expProduct_integral_sq_dev {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] :
    ∫ x, ((Fintype.card ι : ℝ) / v - ∑ i, x i) ^ 2 ∂(Measure.pi fun _ : ι => expMeasure v) =
      Fintype.card ι / v ^ 2 := by
  have hvar1 : ProbabilityTheory.variance (fun t : ℝ => t) (expMeasure v) = 1 / v ^ 2 := by
    rw [variance_eq_sub (expProduct_memLp_expMeasure hv)]
    simp only [Pi.pow_apply]
    rw [expProduct_sq_expMeasure hv, expProduct_mean_expMeasure hv]
    ring
  have hvarS : ProbabilityTheory.variance (fun x : ι → ℝ => ∑ i, x i)
      (Measure.pi fun _ : ι => expMeasure v) = Fintype.card ι / v ^ 2 := by
    calc ProbabilityTheory.variance (fun x : ι → ℝ => ∑ i, x i)
          (Measure.pi fun _ : ι => expMeasure v)
        = ProbabilityTheory.variance (∑ i, fun x : ι → ℝ => x i)
          (Measure.pi fun _ : ι => expMeasure v) := by
          congr 1
          funext x
          simp [Finset.sum_apply]
      _ = ∑ i, ProbabilityTheory.variance (fun t : ℝ => t) (expMeasure v) :=
          variance_sum_pi (X := fun _ : ι => fun t : ℝ => t)
            (fun _ => expProduct_memLp_expMeasure hv)
      _ = Fintype.card ι / v ^ 2 := by
          simp only [hvar1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hmean := expProduct_integral_sum (ι := ι) hv
  have hvi := ProbabilityTheory.variance_eq_integral
    (μ := Measure.pi fun _ : ι => expMeasure v)
    (Measurable.aemeasurable (f := fun x : ι → ℝ => ∑ i, x i) (by fun_prop))
  rw [hvarS, hmean] at hvi
  calc ∫ x, ((Fintype.card ι : ℝ) / v - ∑ i, x i) ^ 2 ∂(Measure.pi fun _ : ι => expMeasure v)
      = ∫ x, (∑ i, x i - Fintype.card ι / v) ^ 2 ∂(Measure.pi fun _ : ι => expMeasure v) := by
        congr 1
        funext x
        ring
    _ = Fintype.card ι / v ^ 2 := hvi.symm

/-- Derivative in the rate of `w ↦ (w / v) ^ n exp(-(w - v) s)`. -/
private theorem expProduct_hasDerivAt_real (n : ℕ) {u v s : ℝ} (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun w : ℝ => (w / v) ^ n * Real.exp (-((w - v) * s)))
      ((u / v) ^ n * Real.exp (-((u - v) * s)) * ((n : ℝ) / u - s)) u := by
  have h1 : HasDerivAt (fun w : ℝ => w / v) (1 / v) u := by
    simpa using (hasDerivAt_id u).div_const v
  have h2 : HasDerivAt (fun w : ℝ => (w / v) ^ n) (n * (u / v) ^ (n - 1) * (1 / v)) u :=
    h1.fun_pow n
  have hl0 : HasDerivAt (fun w : ℝ => (w - v) * s) s u := by
    simpa using ((hasDerivAt_id' u).sub_const v).mul_const s
  have hl : HasDerivAt (fun w : ℝ => -((w - v) * s)) (-s) u := hl0.neg
  have h3 : HasDerivAt (fun w : ℝ => Real.exp (-((w - v) * s)))
      (Real.exp (-((u - v) * s)) * (-s)) u := hl.exp
  convert h2.mul h3 using 1
  have hu' : u ≠ 0 := hu.ne'
  have hv' : v ≠ 0 := hv.ne'
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
    field_simp
    ring

/-- Derivative in the rate of the density `expProductDensity`. -/
private theorem expProduct_hasDerivAt_dens {ι : Type*} [Fintype ι] {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v)
    (x : ι → ℝ) :
    HasDerivAt (fun w => expProductDensity w v x)
      (expProductDensity u v x * ((Fintype.card ι : ℝ) / u - ∑ i, x i)) u :=
  expProduct_hasDerivAt_real (Fintype.card ι) hu hv

/-- Elementary inequality `exp (v s / 2) (2 n / v + s) ≤ (2 n + 4) / v · exp (3 v s / 4)`. -/
private theorem expProduct_exp_aux (n : ℕ) {v s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) :
    Real.exp ((v / 2) * s) * ((2 * n) / v + s) ≤
      ((2 * n + 4) / v) * Real.exp ((3 * v / 4) * s) := by
  have hv0 : v ≠ 0 := hv.ne'
  set y := (v / 4) * s with hy
  have hy0 : 0 ≤ y := mul_nonneg (by positivity) hs
  have hE1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hE1' : 1 ≤ Real.exp y := Real.one_le_exp hy0
  have hE2 : 0 ≤ Real.exp (2 * y) := (Real.exp_pos _).le
  have e2 : Real.exp ((v / 2) * s) = Real.exp (2 * y) := by
    congr 1
    rw [hy]
    ring
  have e3 : Real.exp ((3 * v / 4) * s) = Real.exp (2 * y) * Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    rw [hy]
    ring
  have ha : (0 : ℝ) ≤ (2 * n) / v := by positivity
  have hb : (0 : ℝ) ≤ 4 / v := by positivity
  have hsy : s = (4 / v) * y := by
    rw [hy]
    field_simp
  rw [e2, e3, add_div, hsy]
  nlinarith [mul_le_mul_of_nonneg_left hE1' (mul_nonneg hE2 ha),
    mul_le_mul_of_nonneg_left hE1 (mul_nonneg hE2 hb)]

/-- Pointwise domination of the derivative of the density for `u` near `v` and `s ≥ 0`. -/
private theorem expProduct_bound_real (n : ℕ) {v u s : ℝ} (hv : 0 < v) (hu1 : v / 2 < u)
    (hu2 : u < 3 * v / 2) (hs : 0 ≤ s) :
    |(u / v) ^ n * Real.exp (-((u - v) * s)) * ((n : ℝ) / u - s)| ≤
      (3 / 2) ^ n * ((2 * n + 4) / v) * Real.exp ((3 * v / 4) * s) := by
  have hu0 : 0 < u := by linarith
  have hr0 : 0 ≤ u / v := (div_pos hu0 hv).le
  have hr1 : u / v ≤ 3 / 2 := by
    rw [div_le_iff₀ hv]
    linarith
  have hpow : (u / v) ^ n ≤ (3 / 2) ^ n := pow_le_pow_left₀ hr0 hr1 n
  have hE : Real.exp (-((u - v) * s)) ≤ Real.exp ((v / 2) * s) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u - v / 2) hs]
  have hT : |(n : ℝ) / u - s| ≤ (2 * n) / v + s := by
    have ha : (n : ℝ) / u ≤ (2 * n) / v := by
      rw [div_le_div_iff₀ hu0 hv]
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ 2 * u - v)]
    have ha0 : (0 : ℝ) ≤ (n : ℝ) / u := by positivity
    have hb0 : (0 : ℝ) ≤ (2 * n) / v := by positivity
    rw [abs_sub_le_iff]
    constructor <;> linarith
  calc |(u / v) ^ n * Real.exp (-((u - v) * s)) * ((n : ℝ) / u - s)|
      = (u / v) ^ n * Real.exp (-((u - v) * s)) * |(n : ℝ) / u - s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 n), abs_of_pos (Real.exp_pos _)]
    _ ≤ (3 / 2) ^ n * Real.exp ((v / 2) * s) * ((2 * n) / v + s) :=
        mul_le_mul (mul_le_mul hpow hE (Real.exp_pos _).le (pow_nonneg (by norm_num) n)) hT
          (abs_nonneg _) (by positivity)
    _ = (3 / 2) ^ n * (Real.exp ((v / 2) * s) * ((2 * n) / v + s)) := by ring
    _ ≤ (3 / 2) ^ n * (((2 * n + 4) / v) * Real.exp ((3 * v / 4) * s)) :=
        mul_le_mul_of_nonneg_left (expProduct_exp_aux n hv hs) (by positivity)
    _ = (3 / 2) ^ n * ((2 * n + 4) / v) * Real.exp ((3 * v / 4) * s) := by ring

/-- Exponential moments of the sum of the coordinates, for rates `c < v`. -/
private theorem expProduct_exp_sum_integrable {ι : Type*} [Fintype ι] {v c : ℝ} (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] (hc : c < v) :
    Integrable (fun x : ι → ℝ => Real.exp (c * ∑ i, x i))
      (Measure.pi fun _ : ι => expMeasure v) := by
  have e : (fun x : ι → ℝ => Real.exp (c * ∑ i, x i)) =
      fun x => ∏ i, Real.exp (c * x i) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
  rw [e]
  exact Integrable.fintype_prod (f := fun _ t => Real.exp (c * t))
    (fun _ => expProduct_integrable_exp hv hc)

/-- Differentiation under the integral of the density at the rate `v`. -/
theorem expProduct_hasDerivAt_integral {ι : Type*} [Fintype ι] {v : ℝ} (hv : 0 < v)
    [IsProbabilityMeasure (expMeasure v)] {B : Set (ι → ℝ)} (hB : MeasurableSet B) :
    HasDerivAt (fun u => ∫ x, B.indicator (expProductDensity u v) x
      ∂(Measure.pi fun _ : ι => expMeasure v))
      (∫ x, B.indicator (fun x => (Fintype.card ι : ℝ) / v - ∑ i, x i) x
        ∂(Measure.pi fun _ : ι => expMeasure v)) v := by
  set μ := Measure.pi fun _ : ι => expMeasure v with hμ
  have hC0 : (0 : ℝ) ≤ (3 / 2) ^ Fintype.card ι * ((2 * Fintype.card ι + 4) / v) := by
    positivity
  have hs : Set.Ioo (v / 2) (3 * v / 2) ∈ nhds v := Ioo_mem_nhds (by linarith) (by linarith)
  have e0 : (fun x : ι → ℝ => B.indicator (expProductDensity v v) x) =
      B.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, expProductDensity_self hv]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hF_int : Integrable (fun x => B.indicator (expProductDensity v v) x) μ := by
    rw [e0]
    exact (integrable_const (1 : ℝ)).indicator hB
  have hmeasT : Measurable fun x : ι → ℝ => (Fintype.card ι : ℝ) / v - ∑ i, x i := by
    fun_prop
  have hF'_meas : AEStronglyMeasurable (fun x => B.indicator
      (fun x => expProductDensity v v x * ((Fintype.card ι : ℝ) / v - ∑ i, x i)) x) μ :=
    (((expProductDensity_measurable (ι := ι) v v).mul hmeasT).indicator hB).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo (v / 2) (3 * v / 2),
      ‖B.indicator (fun x => expProductDensity u v x * ((Fintype.card ι : ℝ) / u - ∑ i, x i)) x‖ ≤
        (3 / 2) ^ Fintype.card ι * ((2 * Fintype.card ι + 4) / v) *
          Real.exp ((3 * v / 4) * ∑ i, x i) := by
    filter_upwards [expProduct_ae_pos (ι := ι) (v := v)] with x hx
    intro u hu
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Real.norm_eq_abs]
      unfold expProductDensity
      exact expProduct_bound_real _ hv hu.1 hu.2 (Finset.sum_nonneg fun i _ => (hx i).le)
    · rw [Set.indicator_of_notMem hxB, norm_zero]
      exact mul_nonneg hC0 (Real.exp_pos _).le
  have hbi : Integrable (fun x : ι → ℝ => (3 / 2) ^ Fintype.card ι *
      ((2 * Fintype.card ι + 4) / v) * Real.exp ((3 * v / 4) * ∑ i, x i)) μ :=
    (expProduct_exp_sum_integrable hv (by linarith : 3 * v / 4 < v)).const_mul _
  have hdiff : ∀ᵐ x ∂μ, ∀ u ∈ Set.Ioo (v / 2) (3 * v / 2),
      HasDerivAt (fun u => B.indicator (expProductDensity u v) x)
        (B.indicator (fun x => expProductDensity u v x
          * ((Fintype.card ι : ℝ) / u - ∑ i, x i)) x) u := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem hxB]
      exact expProduct_hasDerivAt_dens hu0 hv x
    · simp only [Set.indicator_of_notMem hxB]
      exact hasDerivAt_const u 0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun u x => B.indicator (expProductDensity u v) x)
    (F' := fun u x => B.indicator
      (fun x => expProductDensity u v x * ((Fintype.card ι : ℝ) / u - ∑ i, x i)) x)
    (bound := fun x => (3 / 2) ^ Fintype.card ι * ((2 * Fintype.card ι + 4) / v) *
      Real.exp ((3 * v / 4) * ∑ i, x i)) (x₀ := v) hs
    (Filter.Eventually.of_forall fun u =>
      ((expProductDensity_measurable (ι := ι) u v).indicator hB).aestronglyMeasurable)
    hF_int hF'_meas hbound hbi hdiff
  refine key.2.congr_deriv ?_
  congr 1
  funext a
  by_cases ha : a ∈ B
  · simp only [Set.indicator_of_mem ha, expProductDensity_self hv, one_mul]
  · simp only [Set.indicator_of_notMem ha]

end ProbabilityTheory
