/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Measure
public import BernoulliCube.Tools.Analysis.ExpBounds
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Exponential moments on the Bernoulli cube

See `GUIDE.md`, section 20.

* `bernExp_exp_mul_le`: **Hoeffding's lemma**, from Mathlib's sub-Gaussian bound for bounded random
  variables: a centered `Y` with `|Y| ≤ K` has `E e^{z Y} ≤ e^{z ^ 2 K ^ 2 / 2}`.
* `bernExp_indicator_le_of_exp_le`: **transport to an event**. If `E e^{z W} ≤ e^{z ^ 2 σ ^ 2 / 2}`
  for every `z > 0` and `P(A) = w > 0`, then `E[W; A] ≤ w √(2 σ ^ 2 log (1 / w))`.
-/

@[expose] public section

open Real

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- **Hoeffding's lemma** on the cube: a centered `Y` with `|Y| ≤ K` has
`E e^{z Y} ≤ e^{z ^ 2 K ^ 2 / 2}`. -/
theorem bernExp_exp_mul_le (hp : IsBias p) {Y : (ι → Bool) → ℝ} {K : ℝ} (hY : ∀ x, |Y x| ≤ K)
    (h0 : bernExp p Y = 0) (z : ℝ) :
    bernExp p (fun x => exp (z * Y x)) ≤ exp (z ^ 2 * K ^ 2 / 2) := by
  have hint := bernExp_eq_integral fun i => (⟨p i, hp i⟩ : unitInterval)
  rw [hint] at h0 ⊢
  refine ((ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite Y).aemeasurable
    (Filter.Eventually.of_forall fun x => abs_le.1 (hY x)) h0).mgf_le z).trans_eq ?_
  have hc : (((‖K - -K‖₊ / 2) ^ 2 : NNReal) : ℝ) = K ^ 2 := by
    push_cast
    rw [norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hc, mul_comm (K ^ 2)]

/-- **Transport to an event.** If `E e^{z W} ≤ e^{z ^ 2 σ ^ 2 / 2}` for every `z > 0` and the event
`A` has probability `w > 0`, then `E[W; A] ≤ w √(2 σ ^ 2 log (1 / w))`. -/
theorem bernExp_indicator_le_of_exp_le (hp : IsBias p) {W : (ι → Bool) → ℝ} {σ : ℝ}
    (hW : ∀ z, 0 < z → bernExp p (fun x => exp (z * W x)) ≤ exp (z ^ 2 * σ ^ 2 / 2))
    {A : Set (ι → Bool)} (hA : 0 < bernProb p A) :
    bernExp p (A.indicator W) ≤ bernProb p A * √(2 * σ ^ 2 * log (bernProb p A)⁻¹) := by
  obtain ⟨m, hm⟩ : ∃ m, bernExp p (A.indicator W) = bernProb p A * m :=
    ⟨_, (mul_div_cancel₀ _ hA.ne').symm⟩
  -- the tangent of the exponential at `z m` bounds `m` for each `z > 0`
  have key : ∀ z, 0 < z → m ≤ σ ^ 2 / 2 * z + log (bernProb p A)⁻¹ / z := fun z hz => by
    have h1 : exp (z * m) * bernProb p A ≤ exp (z ^ 2 * σ ^ 2 / 2) :=
      calc exp (z * m) * bernProb p A
          = bernExp p fun x => exp (z * m) *
              ((1 - z * m) * A.indicator 1 x + z * A.indicator W x) := by
            rw [bernExp_const_mul, bernExp_add, bernExp_const_mul, bernExp_const_mul, hm,
              ← bernProb_def]
            ring
        _ ≤ bernExp p fun x => exp (z * W x) := bernExp_mono hp fun x => by
            by_cases hx : x ∈ A
            · calc _ = exp (z * m) * (z * W x - z * m + 1) := by simp [hx]; ring
                _ ≤ exp (z * m) * exp (z * W x - z * m) := by gcongr; exact add_one_le_exp _
                _ = exp (z * W x) := by rw [← exp_add]; ring_nf
            · simpa [hx] using (exp_pos _).le
        _ ≤ _ := hW z hz
    have h2 := log_le_log (by positivity) h1
    rw [log_mul (exp_pos _).ne' hA.ne', log_exp, log_exp] at h2
    rw [log_inv, ← mul_le_mul_iff_right₀ hz, mul_add, mul_div_cancel₀ _ hz.ne']
    linarith
  have hlog : 0 ≤ log (bernProb p A)⁻¹ := by
    rw [log_inv]
    exact neg_nonneg.2 (log_nonpos hA.le (bernProb_le_one hp A))
  rw [hm]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  rw [show 2 * σ ^ 2 * log (bernProb p A)⁻¹ = 2 ^ 2 * (σ ^ 2 / 2 * log (bernProb p A)⁻¹) by ring,
    sqrt_mul (by positivity), sqrt_sq zero_le_two]
  exact le_two_mul_sqrt_of_forall_pos (by positivity) hlog key

end BernoulliCube
