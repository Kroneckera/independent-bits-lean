/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpChernoff
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Weighted sums of centered unit-rate waits

The joint exponential moment factors over the finite support. The logarithm bound
then yields a quadratic majorant.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The exponential density at scale `1` as an indicator of `[0,∞)` times `e^{-x}`. -/
private theorem expWait_pdf_toReal (x : ℝ) :
    (exponentialPDF 1 x).toReal = if 0 ≤ x then Real.exp (-x) else 0 := by
  rw [exponentialPDF_eq]
  split_ifs with hx
  · rw [ENNReal.toReal_ofReal (by positivity)]
    simp
  · simp

private theorem expWait_integrand_eq (θ x : ℝ) :
    (exponentialPDF 1 x).toReal • Real.exp (θ * (1 - x)) =
      Set.indicator (Set.Ici (0 : ℝ)) (fun y => Real.exp θ * Real.exp (-(1 + θ) * y)) x := by
  rw [expWait_pdf_toReal, smul_eq_mul]
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · simp only [hx, ↓reduceIte, zero_mul]
    rw [Set.indicator_of_notMem (fun h => hx (Set.mem_Ici.1 h))]

private theorem expWait_expMeasure_integrable {θ : ℝ} (hθ : -1 < θ) :
    Integrable (fun x : ℝ => Real.exp (θ * (1 - x))) (expMeasure 1) := by
  have hdens : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF 1 x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [show expMeasure 1 = volume.withDensity (exponentialPDF 1) from rfl,
    integrable_withDensity_iff_integrable_smul' hdens hfin]
  simp_rw [expWait_integrand_eq]
  refine (integrable_indicator_iff measurableSet_Ici).2 ?_
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-(1 + θ) * y)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  exact ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hint).const_mul _

private theorem expWait_expMeasure_integral {θ : ℝ} (hθ : -1 < θ) :
    ∫ x, Real.exp (θ * (1 - x)) ∂(expMeasure 1) = Real.exp θ / (1 + θ) := by
  have hdens : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF 1 x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [show expMeasure 1 = volume.withDensity (exponentialPDF 1) from rfl,
    integral_withDensity_eq_integral_toReal_smul hdens hfin]
  simp_rw [expWait_integrand_eq]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(1 + θ) < 0) 0]
  have hne : (1 + θ) ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp

/-- Product formula under the exponential-wait law: the coordinates in `s` are independent. -/
theorem expWait_prod_expSeq (s : Finset ℕ) (θ : ℕ → ℝ) (hθ : ∀ k ∈ s, -1 < θ k) :
    Integrable (fun W : ℕ → ℝ => ∏ k ∈ s, Real.exp (θ k * (1 - W k))) (expSeqLaw 1) ∧
      ∫ W, ∏ k ∈ s, Real.exp (θ k * (1 - W k)) ∂(expSeqLaw 1) =
        ∏ k ∈ s, Real.exp (θ k) / (1 + θ k) := by
  have hP1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨R, hR⟩ : ∃ R : (ℕ → ℝ) → (s → ℝ), R = fun W i => W i := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (s → ℝ) → ℝ, f = fun x => ∏ i : s, Real.exp (θ i * (1 - x i)) :=
    ⟨_, rfl⟩
  have hRm : Measurable R := by
    rw [hR]
    exact measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hfm : Measurable f := by
    rw [hf]
    fun_prop
  have hF : ∀ W : ℕ → ℝ, ∏ k ∈ s, Real.exp (θ k * (1 - W k)) = f (R W) := by
    intro W
    rw [hf, hR]
    exact (Finset.prod_coe_sort s (fun k => Real.exp (θ k * (1 - W k)))).symm
  have hmap : Measure.map R (expSeqLaw 1) = Measure.pi fun i : s => expMeasure 1 := by
    rw [hR]
    exact Measure.infinitePi_map_restrict (fun _ : ℕ => expMeasure 1)
      (hμ := fun _ => hP1)
  have hint : Integrable f (Measure.pi fun i : s => expMeasure 1) := by
    rw [hf]
    have hg : ∀ i : s, Integrable (fun x : ℝ => Real.exp (θ i * (1 - x))) (expMeasure 1) :=
      fun i => expWait_expMeasure_integrable (hθ i i.property)
    exact Integrable.fintype_prod (f := fun (i : s) (x : ℝ) => Real.exp (θ i * (1 - x)))
      (μ := fun _ : s => expMeasure 1) hg
  have hfun : (fun W : ℕ → ℝ => ∏ k ∈ s, Real.exp (θ k * (1 - W k))) = fun W => f (R W) :=
    funext hF
  rw [hfun]
  constructor
  · exact (integrable_map_measure hfm.aestronglyMeasurable hRm.aemeasurable).1
      (by rw [hmap]; exact hint)
  · rw [← integral_map hRm.aemeasurable hfm.aestronglyMeasurable, hmap, hf]
    dsimp only
    rw [integral_fintype_prod_eq_prod (fun (i : s) (x : ℝ) => Real.exp (θ i * (1 - x)))]
    rw [← Finset.prod_coe_sort s (fun k => Real.exp (θ k) / (1 + θ k))]
    exact Finset.prod_congr rfl fun i _ => expWait_expMeasure_integral (hθ i.val i.property)

/-- Single-coordinate sub-Gaussian bound: `e^θ / (1 + θ) ≤ e^{θ²/2}` for `θ ≥ 0`. -/
private theorem expWait_single_le {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp θ / (1 + θ) ≤ Real.exp (θ ^ 2 / 2) := by
  have h1 := sub_half_sq_le_log_one_add hθ
  have h2 : Real.exp (θ - θ ^ 2 / 2) ≤ 1 + θ := by
    calc Real.exp (θ - θ ^ 2 / 2) ≤ Real.exp (Real.log (1 + θ)) := Real.exp_le_exp.2 h1
      _ = 1 + θ := Real.exp_log (by linarith)
  rw [div_le_iff₀ (by linarith)]
  calc Real.exp θ = Real.exp (θ - θ ^ 2 / 2) * Real.exp (θ ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ (1 + θ) * Real.exp (θ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (θ ^ 2 / 2) * (1 + θ) := mul_comm _ _

/-- Moment generating function of the scaled linear form `X = ∑ a_k (1 - W_k)`:
`E exp(λ X) ≤ exp(λ² S / 2)` with `S = ∑ a_k²`, for `a_k ≥ 0` and `λ ≥ 0`. -/
theorem expWait_mgf_le (N : ℕ) (abar : ℕ → ℝ) (hab : ∀ k, 0 ≤ abar k) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    ∫ W, Real.exp (lam * ∑ k ∈ Finset.range N, abar k * (1 - W k)) ∂(expSeqLaw 1) ≤
      Real.exp (lam ^ 2 / 2 * ∑ k ∈ Finset.range N, abar k ^ 2) := by
  have hθ : ∀ k ∈ Finset.range N, -1 < lam * abar k := fun k _ => by
    have := mul_nonneg hlam (hab k)
    linarith
  have hP := (expWait_prod_expSeq (Finset.range N) (fun k => lam * abar k) hθ).2
  have hfun : (fun W : ℕ → ℝ => Real.exp (lam * ∑ k ∈ Finset.range N, abar k * (1 - W k))) =
      fun W => ∏ k ∈ Finset.range N, Real.exp ((lam * abar k) * (1 - W k)) := by
    funext W
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => congrArg Real.exp (by ring)
  rw [hfun, hP]
  have hexp : Real.exp (lam ^ 2 / 2 * ∑ k ∈ Finset.range N, abar k ^ 2) =
      ∏ k ∈ Finset.range N, Real.exp ((lam * abar k) ^ 2 / 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexp]
  refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
  · have := mul_nonneg hlam (hab k)
    exact div_nonneg (Real.exp_pos _).le (by linarith)
  · exact expWait_single_le (mul_nonneg hlam (hab k))

/-- Absolute value bound: `|t| ≤ e^t + e^{-t}`. -/
private theorem expWait_abs_le_exp_add (t : ℝ) : |t| ≤ Real.exp t + Real.exp (-t) := by
  have h := (le_mul_of_one_le_left (abs_nonneg t) (Real.one_le_exp_iff.2 zero_le_one)).trans
    (Real.exp_one_mul_le_exp (x := |t|))
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h ⊢
    exact h.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos ht] at h ⊢
    exact h.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- The linear form `∑_{k∈s} a_k (1 - W_k)` is integrable for `0 ≤ a_k ≤ 1/2`. -/
theorem expWait_X_integrable (s : Finset ℕ) (abar : ℕ → ℝ) (h0 : ∀ k ∈ s, 0 ≤ abar k)
    (h1 : ∀ k ∈ s, abar k ≤ 1 / 2) :
    Integrable (fun W : ℕ → ℝ => ∑ k ∈ s, abar k * (1 - W k)) (expSeqLaw 1) := by
  have hpos := (expWait_prod_expSeq s abar fun k hk => by linarith [h0 k hk]).1
  have hneg := (expWait_prod_expSeq s (fun k => -abar k) fun k hk => by linarith [h1 k hk]).1
  have hexp1 : Integrable (fun W : ℕ → ℝ => Real.exp (∑ k ∈ s, abar k * (1 - W k)))
      (expSeqLaw 1) := by
    simp only [Real.exp_sum]
    exact hpos
  have hexp2 : Integrable (fun W : ℕ → ℝ => Real.exp (-(∑ k ∈ s, abar k * (1 - W k))))
      (expSeqLaw 1) := by
    have hfun : (fun W : ℕ → ℝ => Real.exp (-(∑ k ∈ s, abar k * (1 - W k)))) =
        fun W => ∏ k ∈ s, Real.exp (-abar k * (1 - W k)) := by
      funext W
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfun]
    exact hneg
  refine Integrable.mono' (hexp1.add hexp2) ?_ ?_
  · exact (by fun_prop : Measurable fun W : ℕ → ℝ =>
      ∑ k ∈ s, abar k * (1 - W k)).aestronglyMeasurable
  · exact ae_of_all _ fun W => by
      rw [Real.norm_eq_abs]
      exact expWait_abs_le_exp_add _

/-- Each centred coordinate `1 - W_k` is integrable under the exponential-wait law. -/
theorem expWait_one_sub_integrable (k : ℕ) :
    Integrable (fun W : ℕ → ℝ => 1 - W k) (expSeqLaw 1) := by
  have h := (expWait_X_integrable {k} (fun _ => 1 / 2) (fun _ _ => by norm_num)
    (fun _ _ => le_refl _)).const_mul 2
  refine h.congr (ae_of_all _ fun W => ?_)
  simp only [Finset.sum_singleton]
  ring

/-- Summability of a probability family. -/
theorem expWait_summable_of_tsum_eq_one {ι : Type*} (ρ : ι → ℝ) (h : ∑' i, ρ i = 1) :
    Summable ρ := by
  by_contra hns
  rw [tsum_eq_zero_of_not_summable hns] at h
  norm_num at h

/-- Exchange of the mixture sum and the integral against an integrable function. -/
theorem expWait_exchange {ι : Type*} [Countable ι] (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρs : Summable ρ) (Φ : ι → (ℕ → ℝ) → ℝ) (hΦm : ∀ i, Measurable (Φ i)) {C : ℝ}
    (hΦ0 : ∀ i W, 0 ≤ Φ i W) (hΦC : ∀ i W, Φ i W ≤ C) (g : (ℕ → ℝ) → ℝ)
    (hg : Integrable g (expSeqLaw 1)) :
    ∑' i, ρ i * ∫ W, Φ i W * g W ∂(expSeqLaw 1) =
      ∫ W, (∑' i, ρ i * Φ i W) * g W ∂(expSeqLaw 1) := by
  have hbd : ∀ i, Integrable (fun W => Φ i W * g W) (expSeqLaw 1) := fun i =>
    hg.bdd_mul (hΦm i).aestronglyMeasurable (ae_of_all _ fun W => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 i W)]
      exact hΦC i W)
  have hF_int : ∀ i, Integrable (fun W => ρ i * (Φ i W * g W)) (expSeqLaw 1) :=
    fun i => (hbd i).const_mul (ρ i)
  have hF_sum : Summable fun i => ∫ W, ‖ρ i * (Φ i W * g W)‖ ∂(expSeqLaw 1) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun W => norm_nonneg _)
      (fun i => ?_) (hρs.mul_right (C * ∫ W, ‖g W‖ ∂(expSeqLaw 1)))
    calc ∫ W, ‖ρ i * (Φ i W * g W)‖ ∂(expSeqLaw 1)
        ≤ ∫ W, ρ i * (C * ‖g W‖) ∂(expSeqLaw 1) := by
          refine integral_mono (hF_int i).norm ((hg.norm.const_mul C).const_mul (ρ i))
            (fun W => ?_)
          rw [norm_mul, norm_mul, Real.norm_eq_abs (ρ i), abs_of_nonneg (hρ i),
            Real.norm_eq_abs (Φ i W), abs_of_nonneg (hΦ0 i W)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΦC i W) (norm_nonneg _))
            (hρ i)
      _ = ρ i * (C * ∫ W, ‖g W‖ ∂(expSeqLaw 1)) := by
          rw [integral_const_mul, integral_const_mul]
  calc ∑' i, ρ i * ∫ W, Φ i W * g W ∂(expSeqLaw 1)
      = ∑' i, ∫ W, ρ i * (Φ i W * g W) ∂(expSeqLaw 1) :=
        tsum_congr fun i => by rw [integral_const_mul]
    _ = ∫ W, ∑' i, ρ i * (Φ i W * g W) ∂(expSeqLaw 1) :=
        integral_tsum_of_summable_integral_norm hF_int hF_sum
    _ = ∫ W, (∑' i, ρ i * Φ i W) * g W ∂(expSeqLaw 1) := by
        congr 1
        funext W
        rw [← tsum_mul_right]
        exact tsum_congr fun i => by ring

/-- Exponential form of the penalised linear functional. -/
private theorem expWait_Psi_eq (β : ℝ) (N : ℕ) (a : ℕ → ℝ) (W : ℕ → ℝ) :
    Real.exp (-β - ∑ k ∈ Finset.range N, a k * (1 - W k)) =
      Real.exp (-β) * ∏ k ∈ Finset.range N, Real.exp (-a k * (1 - W k)) := by
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hs : ∑ k ∈ Finset.range N, -a k * (1 - W k) = -∑ k ∈ Finset.range N, a k * (1 - W k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs]
  ring

/-- Integrability of the penalised kernel `exp(-β - ∑ a_k (1 - W_k))` for `a_k ≤ 1/2`. -/
theorem expWait_Psi_integrable (β : ℝ) (N : ℕ) (a : ℕ → ℝ) (ha1 : ∀ k, a k ≤ 1 / 2) :
    Integrable (fun W : ℕ → ℝ => Real.exp (-β - ∑ k ∈ Finset.range N, a k * (1 - W k)))
      (expSeqLaw 1) := by
  have hint := (expWait_prod_expSeq (Finset.range N) (fun k => -a k)
    (fun k _ => by linarith [ha1 k])).1
  have hfun : (fun W : ℕ → ℝ => Real.exp (-β - ∑ k ∈ Finset.range N, a k * (1 - W k))) =
      fun W => Real.exp (-β) * ∏ k ∈ Finset.range N, Real.exp (-a k * (1 - W k)) :=
    funext fun W => expWait_Psi_eq β N a W
  rw [hfun]
  exact hint.const_mul _

/-- The penalised kernel has expectation at most `2^N` when `β ≥ 0` and `0 ≤ a_k ≤ 1/2`. -/
theorem expWait_Psi_integral_le (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k ≤ 1 / 2) :
    ∫ W, Real.exp (-β - ∑ k ∈ Finset.range N, a k * (1 - W k)) ∂(expSeqLaw 1) ≤ 2 ^ N := by
  have hint := (expWait_prod_expSeq (Finset.range N) (fun k => -a k)
    (fun k _ => by linarith [ha1 k])).2
  have hfun : (fun W : ℕ → ℝ => Real.exp (-β - ∑ k ∈ Finset.range N, a k * (1 - W k))) =
      fun W => Real.exp (-β) * ∏ k ∈ Finset.range N, Real.exp (-a k * (1 - W k)) :=
    funext fun W => expWait_Psi_eq β N a W
  rw [hfun, integral_const_mul]
  have hP : ∫ W, ∏ k ∈ Finset.range N, Real.exp (-a k * (1 - W k)) ∂(expSeqLaw 1) ≤ 2 ^ N := by
    rw [hint]
    calc ∏ k ∈ Finset.range N, Real.exp (-a k) / (1 + -a k)
        ≤ ∏ _k ∈ Finset.range N, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
          · exact div_nonneg (Real.exp_pos _).le (by linarith [ha1 k])
          · rw [div_le_iff₀ (by linarith [ha1 k])]
            have h1 : Real.exp (-a k) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ha0 k])
            nlinarith [ha1 k, ha0 k]
      _ = 2 ^ N := by rw [Finset.prod_const, Finset.card_range]
  have hexp : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hnn : 0 ≤ ∫ W, ∏ k ∈ Finset.range N, Real.exp (-a k * (1 - W k)) ∂(expSeqLaw 1) := by
    rw [hint]
    exact Finset.prod_nonneg fun k _ => div_nonneg (Real.exp_pos _).le (by linarith [ha1 k])
  calc Real.exp (-β) * ∫ W, ∏ k ∈ Finset.range N, Real.exp (-a k * (1 - W k)) ∂(expSeqLaw 1)
      ≤ 1 * 2 ^ N := mul_le_mul hexp hP hnn zero_le_one
    _ = 2 ^ N := one_mul _

end ProbabilityTheory
