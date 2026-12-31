/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.Gaussian.Coefficient

/-!
# The two leading amplitudes of a Gaussian expansion

Outline: `GUIDE.md` §12.14a.

The leading amplitude `A₀ (s)` is the Gaussian integral of `A (s, 0)`, and the amplitude `A₁ (s)` of
order `1 / n` is the Gaussian integral of the second Taylor coefficient of the rescaled integrand.
Both are holomorphic in `s`, real for real `s`, and bounded by fixed powers of the parameters.

* `Percolation.Expansion.gaussianLead`, `Percolation.Expansion.gaussianSublead`: the functions `A₀`
  and `A₁`.
* `Percolation.Expansion.GaussianData.contDiffOn_gaussianLead`,
  `Percolation.Expansion.GaussianData.contDiffOn_gaussianSublead`: smoothness.
* `Percolation.Expansion.GaussianData.norm_gaussianLead_le`,
  `Percolation.Expansion.GaussianData.norm_gaussianSublead_le`: upper bounds.
* `Percolation.Expansion.GaussianData.le_re_gaussianLead`: the lower bound of `A₀` for real `s`.
* `Percolation.Expansion.GaussianData.lead_and_sublead_props`: these facts in one statement.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Percolation.Expansion

variable {m : ℕ}

/-- The leading amplitude `A₀ (s) = (2 π) ^ (-m) A (s, 0) ∫ exp (-Q (s) [u, u] / 2) du`. -/
noncomputable def gaussianLead
    (A : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ)
    (s : Fin m → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * A (s, 0) * ∫ u : Fin m → ℝ, gaussianWeight Q s u

/-- The amplitude `A₁ (s) = (2 π) ^ (-m) ∫ ψ₂ (s, u) exp (-Q (s) [u, u] / 2) du` of order
`1 / n`. -/
noncomputable def gaussianSublead
    (A φ : (Fin m → ℂ) × (Fin m → ℂ) → ℂ)
    (Q : (Fin m → ℂ) → (Fin m → ℂ) → (Fin m → ℂ) → ℂ)
    (s : Fin m → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ *
    ∫ u : Fin m → ℝ, gaussianCoeff A φ Q 2 s u * gaussianWeight Q s u

/-- The norm of a multiple of an integral over `Fin m → ℝ` by `(2 π) ^ (-m)`. -/
theorem norm_inv_two_pi_pow_mul (m : ℕ) (z : ℂ) :
    ‖((2 * Real.pi : ℝ) ^ m : ℂ)⁻¹ * z‖ = ((2 * Real.pi) ^ m)⁻¹ * ‖z‖ := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The constant `(2 π) ^ (-n) √(π / (CQ / 2)) ^ n` is the power `(2 π CQ) ^ (-n / 2)`. -/
private theorem inv_two_pi_pow_mul_sqrt_eq (n : ℕ) {CQ : ℝ} (hCQ : 0 < CQ) :
    ((2 * Real.pi) ^ n)⁻¹ * √(Real.pi / (CQ / 2)) ^ n = (2 * Real.pi * CQ) ^ (-(n : ℝ) / 2) := by
  have hq : Real.pi / (CQ / 2) = 2 * Real.pi / CQ := by
    rw [div_div_eq_mul_div]; ring
  have hbase : √(2 * Real.pi / CQ) / (2 * Real.pi) = (2 * Real.pi * CQ) ^ (-(1 : ℝ) / 2) := by
    have h1 : √(2 * Real.pi / CQ) / (2 * Real.pi) = √((2 * Real.pi * CQ)⁻¹) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
        Real.sq_sqrt (by positivity)]
      field_simp
    rw [h1, Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  rw [hq]
  calc ((2 * Real.pi) ^ n)⁻¹ * √(2 * Real.pi / CQ) ^ n
      = (√(2 * Real.pi / CQ) / (2 * Real.pi)) ^ n := by rw [div_pow]; ring
    _ = ((2 * Real.pi * CQ) ^ (-(1 : ℝ) / 2)) ^ n := by rw [hbase]
    _ = (2 * Real.pi * CQ) ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; ring

namespace GaussianData

variable {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-! ### Integrability -/

/-- The decay of the Gaussian factor beats the growth of the coefficients. -/
theorem norm_gaussianCoeff_mul_weight_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (u : Fin m → ℝ)
    (k : ℕ) :
    ‖gaussianCoeff D.A D.φ D.Q k s u * gaussianWeight D.Q s u‖ ≤
      D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k * Real.exp (-(D.cQ / 4 * euclidSq u)) := by
  have hexp : Real.exp (D.cQ / 8 * euclidSq u) * Real.exp (-(D.cQ / 2 * euclidSq u)) ≤
      Real.exp (-(D.cQ / 4 * euclidSq u)) := by
    rw [← Real.exp_add]
    gcongr
    nlinarith [mul_nonneg D.hcQ.le (euclidSq_nonneg u)]
  have hA := D.mA_pos
  have hr := D.radius_pos
  rw [norm_mul]
  calc ‖gaussianCoeff D.A D.φ D.Q k s u‖ * ‖gaussianWeight D.Q s u‖
      ≤ D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k * Real.exp (D.cQ / 8 * euclidSq u) *
          Real.exp (-(D.cQ / 2 * euclidSq u)) := by
        gcongr
        · exact D.norm_gaussianCoeff_le hs u k
        · exact D.norm_gaussianWeight_le hs u
    _ ≤ D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k * Real.exp (-(D.cQ / 4 * euclidSq u)) := by
        rw [mul_assoc _ (Real.exp _)]
        gcongr

/-- The Gaussian factor is integrable. -/
theorem integrable_gaussianWeight {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) :
    Integrable (gaussianWeight D.Q s) :=
  (integrable_exp_neg_mul_euclidSq (half_pos D.hcQ)).mono'
    (D.continuous_gaussianWeight hs).aestronglyMeasurable
    (Eventually.of_forall (D.norm_gaussianWeight_le hs))

/-- The products of the coefficients with the Gaussian factor are integrable. -/
theorem integrable_gaussianCoeff_mul_weight {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) (k : ℕ) :
    Integrable fun u : Fin m → ℝ =>
      gaussianCoeff D.A D.φ D.Q k s u * gaussianWeight D.Q s u := by
  have hr := D.radius_pos
  have hr0 : 0 ≤ D.radius := hr.le
  have hcQ := D.hcQ
  have hb : 0 < D.cQ / 4 / 2 := by positivity
  have hc : 0 ≤ D.mA * (2 / D.radius) ^ k :=
    mul_nonneg D.mA_pos.le (pow_nonneg (div_nonneg zero_le_two hr0) k)
  refine Integrable.mono'
    ((integrable_exp_neg_mul_euclidSq hb).const_mul
      (D.mA * (2 / D.radius) ^ k * (2 ^ k * (1 + k.factorial * (2 / (D.cQ / 4)) ^ k))))
    ((D.continuous_gaussianCoeff hs k).mul (D.continuous_gaussianWeight hs)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have hx := euclidSq_nonneg u
  have h1 : 1 + √(euclidSq u) ≤ 2 * (1 + euclidSq u) := by
    nlinarith [sq_nonneg (√(euclidSq u) - 1 / 4), Real.sq_sqrt hx]
  have h2 : (1 + √(euclidSq u)) / D.radius ≤ 2 / D.radius * (1 + euclidSq u) := by
    calc (1 + √(euclidSq u)) / D.radius ≤ 2 * (1 + euclidSq u) / D.radius := by gcongr
      _ = 2 / D.radius * (1 + euclidSq u) := by ring
  have h3 : ((1 + √(euclidSq u)) / D.radius) ^ k ≤
      (2 / D.radius) ^ k * (1 + euclidSq u) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hr0) h2 k
  have h4 := one_add_pow_mul_exp_neg_le (b := D.cQ / 4) (x := euclidSq u) (by positivity) hx k
  refine (D.norm_gaussianCoeff_mul_weight_le hs u k).trans ?_
  calc D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k * Real.exp (-(D.cQ / 4 * euclidSq u))
      ≤ D.mA * ((2 / D.radius) ^ k * (1 + euclidSq u) ^ k) * Real.exp (-(D.cQ / 4 * euclidSq u)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 D.mA_pos.le) (Real.exp_pos _).le
    _ = D.mA * (2 / D.radius) ^ k * ((1 + euclidSq u) ^ k *
          Real.exp (-(D.cQ / 4 * euclidSq u))) := by ring
    _ ≤ D.mA * (2 / D.radius) ^ k * (2 ^ k * (1 + k.factorial * (2 / (D.cQ / 4)) ^ k) *
          Real.exp (-(D.cQ / 4 / 2 * euclidSq u))) := mul_le_mul_of_nonneg_left h4 hc
    _ = D.mA * (2 / D.radius) ^ k * (2 ^ k * (1 + k.factorial * (2 / (D.cQ / 4)) ^ k)) *
          Real.exp (-(D.cQ / 4 / 2 * euclidSq u)) := by ring

/-- The integrand of `A₁`, dominated by a Gaussian. -/
theorem norm_gaussianCoeff_two_mul_weight_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s)
    (u : Fin m → ℝ) :
    ‖gaussianCoeff D.A D.φ D.Q 2 s u * gaussianWeight D.Q s u‖ ≤
      4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ) * Real.exp (-(D.cQ / 8 * euclidSq u)) := by
  have hx := euclidSq_nonneg u
  have hA := D.mA_pos
  have hcQ := D.hcQ
  have hsq := one_add_sqrt_sq_le hx
  have hc0 : 0 ≤ D.mA * (1 / D.radius) ^ 2 := mul_nonneg hA.le (sq_nonneg _)
  have hexp : (1 + euclidSq u) * Real.exp (-(D.cQ / 4 * euclidSq u)) ≤
      2 * (1 + 8 / D.cQ) * Real.exp (-(D.cQ / 8 * euclidSq u)) := by
    have h := one_add_pow_mul_exp_neg_le (b := D.cQ / 4) (x := euclidSq u) (by positivity) hx 1
    have e : D.cQ / 4 / 2 = D.cQ / 8 := by ring
    rw [e] at h
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
    exact h.trans_eq (by ring)
  refine (D.norm_gaussianCoeff_mul_weight_le hs u 2).trans ?_
  calc D.mA * ((1 + √(euclidSq u)) / D.radius) ^ 2 * Real.exp (-(D.cQ / 4 * euclidSq u))
      = D.mA * (1 / D.radius) ^ 2 *
          ((1 + √(euclidSq u)) ^ 2 * Real.exp (-(D.cQ / 4 * euclidSq u))) := by ring
    _ ≤ D.mA * (1 / D.radius) ^ 2 *
          (2 * (1 + euclidSq u) * Real.exp (-(D.cQ / 4 * euclidSq u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le) hc0
    _ = 2 * (D.mA * (1 / D.radius) ^ 2) *
          ((1 + euclidSq u) * Real.exp (-(D.cQ / 4 * euclidSq u))) := by ring
    _ ≤ 2 * (D.mA * (1 / D.radius) ^ 2) *
          (2 * (1 + 8 / D.cQ) * Real.exp (-(D.cQ / 8 * euclidSq u))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ) * Real.exp (-(D.cQ / 8 * euclidSq u)) := by
        ring

/-! ### Smoothness -/

/-- An integral over `u` of a family, holomorphic in `s` and dominated uniformly on the ball by
a Gaussian, is smooth in `s`. -/
private theorem contDiffOn_integral_gaussian {g : (Fin m → ℂ) → (Fin m → ℝ) → ℂ} {C b : ℝ}
    (hb : 0 < b) (hcont : ∀ s ∈ ball s₀ r_s, Continuous (g s))
    (hsmooth : ∀ u, ContDiffOn ℂ ∞ (fun s => g s u) (ball s₀ r_s))
    (hbound : ∀ s ∈ ball s₀ r_s, ∀ u, ‖g s u‖ ≤ C * Real.exp (-(b * euclidSq u))) :
    ContDiffOn ℂ ∞ (fun s => ∫ u : Fin m → ℝ, g s u) (ball s₀ r_s) := by
  refine contDiffOn_integral_of_holomorphic isOpen_ball
    (fun s hs => (hcont s hs).aestronglyMeasurable) hsmooth fun s₁ hs₁ => ?_
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp isOpen_ball s₁ hs₁
  have hsub : closedBall s₁ (r₁ / 2) ⊆ ball s₀ r_s :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hball
  exact ⟨r₁ / 2, half_pos hr₁, hsub, fun u => C * Real.exp (-(b * euclidSq u)),
    (integrable_exp_neg_mul_euclidSq hb).const_mul C, fun s hs u => hbound s (hsub hs) u⟩

/-- The amplitude `A₀` is smooth on the ball. -/
theorem contDiffOn_gaussianLead : ContDiffOn ℂ ∞ (gaussianLead D.A D.Q) (ball s₀ r_s) := by
  have hA0 : ContDiffOn ℂ ∞ (fun s => D.A (s, 0)) (ball s₀ r_s) :=
    (D.hA_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun s hs => ⟨hs, mem_ball_self D.hr_θ⟩).of_le le_top
  have hint := contDiffOn_integral_gaussian (g := fun s u => gaussianWeight D.Q s u) (C := 1)
    (half_pos D.hcQ) (fun s hs => D.continuous_gaussianWeight hs)
    (fun u => D.contDiffOn_gaussianWeight u)
    (fun s hs u => by rw [one_mul]; exact D.norm_gaussianWeight_le hs u)
  exact (contDiffOn_const.mul hA0).mul hint

/-- The amplitude `A₁` is smooth on the ball. -/
theorem contDiffOn_gaussianSublead :
    ContDiffOn ℂ ∞ (gaussianSublead D.A D.φ D.Q) (ball s₀ r_s) := by
  have hint := contDiffOn_integral_gaussian
    (g := fun s u => gaussianCoeff D.A D.φ D.Q 2 s u * gaussianWeight D.Q s u)
    (C := 4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ)) (b := D.cQ / 8)
    (by have := D.hcQ; positivity)
    (fun s hs => (D.continuous_gaussianCoeff hs 2).mul (D.continuous_gaussianWeight hs))
    (fun u => (D.contDiffOn_gaussianCoeff u 2).mul (D.contDiffOn_gaussianWeight u))
    (fun s hs u => D.norm_gaussianCoeff_two_mul_weight_le hs u)
  exact contDiffOn_const.mul hint

/-! ### Upper bounds -/

/-- The upper bound of `A₀`. -/
theorem norm_gaussianLead_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) :
    ‖gaussianLead D.A D.Q s‖ ≤ D.mA * (1 / D.cQ + 1) ^ m := by
  have hb : 0 < D.cQ / 2 := half_pos D.hcQ
  have hS : 1 / (32 * (D.cQ / 2)) + 1 ≤ 1 / D.cQ + 1 := by
    have := one_div_le_one_div_of_le D.hcQ (by linarith [D.hcQ] : D.cQ ≤ 32 * (D.cQ / 2))
    linarith
  have hint := inv_two_pi_pow_mul_norm_setIntegral_le (D := Set.univ) MeasurableSet.univ
    (f := gaussianWeight D.Q s) (K := 1) (b := D.cQ / 2) (S := 1 / D.cQ + 1) zero_le_one hb hS
    (fun u _ => by rw [one_mul]; exact D.norm_gaussianWeight_le hs u)
  rw [setIntegral_univ] at hint
  have hA : ‖D.A (s, 0)‖ ≤ D.mA := D.hA_bound s hs 0 (mem_ball_self D.hr_θ)
  rw [gaussianLead, mul_assoc, norm_inv_two_pi_pow_mul, norm_mul]
  calc ((2 * Real.pi) ^ m)⁻¹ * (‖D.A (s, 0)‖ * ‖∫ u : Fin m → ℝ, gaussianWeight D.Q s u‖)
      = ‖D.A (s, 0)‖ * (((2 * Real.pi) ^ m)⁻¹ * ‖∫ u : Fin m → ℝ, gaussianWeight D.Q s u‖) := by
        ring
    _ ≤ D.mA * (1 * (1 / D.cQ + 1) ^ m) :=
        mul_le_mul hA hint (by positivity) D.mA_pos.le
    _ = D.mA * (1 / D.cQ + 1) ^ m := by ring

/-- The bound of `A₁` by a fixed power of each parameter. -/
theorem norm_gaussianSublead_le_scale {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) :
    ‖gaussianSublead D.A D.φ D.Q s‖ ≤ 2 ^ 11 * D.mA * D.mφ ^ 2 * D.scale₁ ^ (m + 3) := by
  have hS1 := D.one_le_scale₁
  have hS0 : 0 ≤ D.scale₁ := by linarith
  have hcQ := D.hcQ
  have hmA := D.mA_pos
  have hb : 0 < D.cQ / 8 := by positivity
  have hS : 1 / (32 * (D.cQ / 8)) + 1 ≤ D.scale₁ := by
    have := one_div_le_one_div_of_le D.hcQ (by linarith [D.hcQ] : D.cQ ≤ 32 * (D.cQ / 8))
    linarith [D.inv_cQ_add_one_le_scale₁]
  have hint := inv_two_pi_pow_mul_norm_setIntegral_le (D := Set.univ) MeasurableSet.univ
    (f := fun u => gaussianCoeff D.A D.φ D.Q 2 s u * gaussianWeight D.Q s u)
    (K := 4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ)) (b := D.cQ / 8) (S := D.scale₁)
    (by positivity) hb hS
    (fun u _ => D.norm_gaussianCoeff_two_mul_weight_le hs u)
  rw [setIntegral_univ] at hint
  rw [gaussianSublead, norm_inv_two_pi_pow_mul]
  have hr0 : 0 ≤ 1 / D.radius := one_div_nonneg.2 D.radius_pos.le
  have hr1 : (1 / D.radius) ^ 2 ≤ 64 * D.mφ ^ 2 * D.scale₁ ^ 2 := by
    calc (1 / D.radius) ^ 2 ≤ (8 * D.mφ * D.scale₁) ^ 2 :=
          pow_le_pow_left₀ hr0 D.one_div_radius_le 2
      _ = 64 * D.mφ ^ 2 * D.scale₁ ^ 2 := by ring
  have h8 : 8 / D.cQ = 8 * (1 / D.cQ) := by ring
  have hc : 1 + 8 / D.cQ ≤ 8 * D.scale₁ := by
    linarith [D.inv_cQ_add_one_le_scale₁]
  have hA := D.hMA
  have hK : 4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ) ≤
      2 ^ 11 * D.mA * D.mφ ^ 2 * D.scale₁ ^ 3 := by
    calc 4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ)
        ≤ 4 * D.mA * (64 * D.mφ ^ 2 * D.scale₁ ^ 2) * (8 * D.scale₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hc
            (by have := D.hcQ; positivity) (by positivity)
      _ = 2 ^ 11 * D.mA * D.mφ ^ 2 * D.scale₁ ^ 3 := by ring
  calc ((2 * Real.pi) ^ m)⁻¹ *
        ‖∫ u : Fin m → ℝ, gaussianCoeff D.A D.φ D.Q 2 s u * gaussianWeight D.Q s u‖
      ≤ 4 * D.mA * (1 / D.radius) ^ 2 * (1 + 8 / D.cQ) * D.scale₁ ^ m := hint
    _ ≤ 2 ^ 11 * D.mA * D.mφ ^ 2 * D.scale₁ ^ 3 * D.scale₁ ^ m :=
        mul_le_mul_of_nonneg_right hK (pow_nonneg hS0 m)
    _ = 2 ^ 11 * D.mA * D.mφ ^ 2 * D.scale₁ ^ (m + 3) := by ring

/-- The upper bound of `A₁` as a single power. -/
theorem norm_gaussianSublead_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) :
    ‖gaussianSublead D.A D.φ D.Q s‖ ≤
      (4 * D.mA * D.mφ * (1 / D.cQ + 1 / D.δ + 1 / r_θ + 1)) ^ (m + 8) := by
  change _ ≤ (4 * D.mA * D.mφ * D.scale₁) ^ (m + 8)
  have hA := D.hMA
  have hφ := D.hMφ
  have hS := D.one_le_scale₁
  refine (D.norm_gaussianSublead_le_scale hs).trans ?_
  rw [mul_pow, mul_pow, mul_pow]
  have h2 : (2 : ℝ) ^ 11 ≤ 4 ^ (m + 8) := by
    calc (2 : ℝ) ^ 11 ≤ 4 ^ 8 := by norm_num
      _ ≤ 4 ^ (m + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
  gcongr
  · exact le_self_pow₀ hA (by omega)
  · omega
  · omega

/-! ### Real parameters -/

/-- For real `s` the Gaussian factor is real. -/
theorem gaussianWeight_ofReal {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s)
    (u : Fin m → ℝ) :
    gaussianWeight D.Q (fun i => (sr i : ℂ)) u =
      (Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ)) fun i => (u i : ℂ)).re / 2)) :
        ℂ) := by
  have him := D.hreal_Q sr hs u
  have hre : -(1 / 2 : ℂ) * D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
      (fun i => (u i : ℂ)) =
      (((-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ)) (fun i => (u i : ℂ))).re / 2)) :
        ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, him]; ring
    · simp [Complex.mul_im, him]
  rw [gaussianWeight, hre, Complex.ofReal_exp]

/-- For real `s` the second coefficient is real. -/
theorem im_gaussianCoeff_two {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s)
    (u : Fin m → ℝ) : (gaussianCoeff D.A D.φ D.Q 2 (fun i => (sr i : ℂ)) u).im = 0 := by
  have h := D.gaussianCoeff_neg_ofReal hs u 2
  rw [D.gaussianCoeff_neg, neg_one_sq, one_mul] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- For real `s` the leading amplitude is the real number
`(2 π) ^ (-m) Re A (s, 0) ∫ exp (-Re Q / 2)`. -/
private theorem gaussianLead_eq_ofReal {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) :
    gaussianLead D.A D.Q (fun i => (sr i : ℂ)) =
      ((((2 * Real.pi) ^ m)⁻¹ * (D.A (fun i => (sr i : ℂ), 0)).re *
        ∫ u : Fin m → ℝ, Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
          fun i => (u i : ℂ)).re / 2)) : ℝ) : ℂ) := by
  have hA : D.A (fun i => (sr i : ℂ), 0) = ((D.A (fun i => (sr i : ℂ), 0)).re : ℂ) := by
    apply Complex.ext <;> simp [(D.hreal_A0 sr hs).1]
  rw [gaussianLead]
  simp only [D.gaussianWeight_ofReal hs]
  rw [integral_complex_ofReal]
  conv_lhs => rw [hA]
  push_cast
  ring

/-- The amplitude `A₀` is real for real `s`. -/
theorem im_gaussianLead {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) :
    (gaussianLead D.A D.Q fun i => (sr i : ℂ)).im = 0 := by
  rw [D.gaussianLead_eq_ofReal hs, Complex.ofReal_im]

/-- For real `s` the amplitude `A₁` is the real number `(2 π) ^ (-m) ∫ Re ψ₂ exp (-Re Q / 2)`. -/
private theorem gaussianSublead_eq_ofReal {sr : Fin m → ℝ}
    (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) :
    gaussianSublead D.A D.φ D.Q (fun i => (sr i : ℂ)) =
      ((((2 * Real.pi) ^ m)⁻¹ * ∫ u : Fin m → ℝ,
        (gaussianCoeff D.A D.φ D.Q 2 (fun i => (sr i : ℂ)) u).re *
          Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
            (fun i => (u i : ℂ))).re / 2)) : ℝ) : ℂ) := by
  have h : ∀ u : Fin m → ℝ, gaussianCoeff D.A D.φ D.Q 2 (fun i => (sr i : ℂ)) u *
      gaussianWeight D.Q (fun i => (sr i : ℂ)) u =
      (((gaussianCoeff D.A D.φ D.Q 2 (fun i => (sr i : ℂ)) u).re *
        Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
          (fun i => (u i : ℂ))).re / 2)) : ℝ) : ℂ) := fun u => by
    rw [D.gaussianWeight_ofReal hs u]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, D.im_gaussianCoeff_two hs u]
  rw [gaussianSublead]
  simp only [h]
  rw [integral_complex_ofReal]
  push_cast
  ring

/-- The amplitude `A₁` is real for real `s`. -/
theorem im_gaussianSublead {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) :
    (gaussianSublead D.A D.φ D.Q fun i => (sr i : ℂ)).im = 0 := by
  rw [D.gaussianSublead_eq_ofReal hs, Complex.ofReal_im]

/-- **Lower bound of the leading amplitude** for real parameters. -/
theorem le_re_gaussianLead {sr : Fin m → ℝ} (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) :
    D.aMin * (2 * Real.pi * D.CQ) ^ (-(m : ℝ) / 2) ≤
      (gaussianLead D.A D.Q fun i => (sr i : ℂ)).re := by
  have hCQ : 0 < D.CQ := lt_of_lt_of_le D.hcQ D.hCQ
  have hcont : Continuous fun u : Fin m → ℝ =>
      (D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ)) fun i => (u i : ℂ)).re :=
    Complex.continuous_re.comp (D.continuous_Q_diag hs)
  have hhi_int : Integrable fun u : Fin m → ℝ =>
      Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ)) fun i => (u i : ℂ)).re / 2)) := by
    refine (integrable_exp_neg_mul_euclidSq (half_pos D.hcQ)).mono'
      (((hcont.div_const 2).neg).rexp.aestronglyMeasurable) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [D.hQ_re _ hs u])
  have hlow : ∫ u : Fin m → ℝ, Real.exp (-(D.CQ / 2 * euclidSq u)) ≤
      ∫ u : Fin m → ℝ, Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
        fun i => (u i : ℂ)).re / 2)) :=
    integral_mono (integrable_exp_neg_mul_euclidSq (half_pos hCQ)) hhi_int fun u => by
      have hre_le := (Complex.re_le_norm _).trans (D.hQ_bound _ hs u)
      exact Real.exp_le_exp.mpr (by linarith)
  have hI : √(Real.pi / (D.CQ / 2)) ^ m ≤ ∫ u : Fin m → ℝ,
      Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
        fun i => (u i : ℂ)).re / 2)) := by
    rw [← integral_exp_neg_mul_euclidSq (m := m) (D.CQ / 2)]
    exact hlow
  have hA : D.aMin ≤ (D.A (fun i => (sr i : ℂ), 0)).re := (D.hreal_A0 sr hs).2
  have hc : 0 ≤ ((2 * Real.pi) ^ m)⁻¹ := by positivity
  have hnn : 0 ≤ ((2 * Real.pi) ^ m)⁻¹ * (D.A (fun i => (sr i : ℂ), 0)).re :=
    mul_nonneg hc (D.ha_min.le.trans hA)
  rw [D.gaussianLead_eq_ofReal hs, Complex.ofReal_re, ← inv_two_pi_pow_mul_sqrt_eq m hCQ]
  calc D.aMin * (((2 * Real.pi) ^ m)⁻¹ * √(Real.pi / (D.CQ / 2)) ^ m)
      = ((2 * Real.pi) ^ m)⁻¹ * D.aMin * √(Real.pi / (D.CQ / 2)) ^ m := by ring
    _ ≤ ((2 * Real.pi) ^ m)⁻¹ * (D.A (fun i => (sr i : ℂ), 0)).re *
          ∫ u : Fin m → ℝ, Real.exp (-((D.Q (fun i => (sr i : ℂ)) (fun i => (u i : ℂ))
            fun i => (u i : ℂ)).re / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA hc) hI (by positivity) hnn

/-- **The two amplitudes** are holomorphic with explicit bounds, real at real parameters, and the
leading one is bounded below there. -/
theorem lead_and_sublead_props :
    ContDiffOn ℂ 2 (gaussianLead D.A D.Q) (ball s₀ r_s) ∧
    ContDiffOn ℂ 2 (gaussianSublead D.A D.φ D.Q) (ball s₀ r_s) ∧
    (∃ M₀ M₁ : ℝ, 0 < M₀ ∧ 0 < M₁ ∧
      M₀ ≤ D.mA * (1 / D.cQ + 1) ^ m ∧
      M₁ ≤ (4 * D.mA * D.mφ * (1 / D.cQ + 1 / D.δ + 1 / r_θ + 1)) ^ (m + 8) ∧
      (∀ s ∈ ball s₀ r_s, ‖gaussianLead D.A D.Q s‖ ≤ M₀ ∧
        ‖gaussianSublead D.A D.φ D.Q s‖ ≤ M₁)) ∧
    (∀ sr : Fin m → ℝ, (fun i => (sr i : ℂ)) ∈ ball s₀ r_s →
      (gaussianLead D.A D.Q (fun i => (sr i : ℂ))).im = 0 ∧
      (gaussianSublead D.A D.φ D.Q (fun i => (sr i : ℂ))).im = 0 ∧
      D.aMin * (2 * Real.pi * D.CQ) ^ (-(m : ℝ) / 2) ≤
        (gaussianLead D.A D.Q (fun i => (sr i : ℂ))).re) := by
  have hA := D.mA_pos
  have hφ := D.mφ_pos
  have hQ := one_div_pos.2 D.hcQ
  have hS : 0 < 1 / D.cQ + 1 / D.δ + 1 / r_θ + 1 := zero_lt_one.trans_le D.one_le_scale₁
  exact ⟨D.contDiffOn_gaussianLead.of_le (by norm_cast),
    D.contDiffOn_gaussianSublead.of_le (by norm_cast),
    ⟨_, _, by positivity, by positivity, le_rfl, le_rfl, fun s hs =>
      ⟨D.norm_gaussianLead_le hs, D.norm_gaussianSublead_le hs⟩⟩,
    fun sr hs => ⟨D.im_gaussianLead hs, D.im_gaussianSublead hs, D.le_re_gaussianLead hs⟩⟩

end GaussianData

end Percolation.Expansion
