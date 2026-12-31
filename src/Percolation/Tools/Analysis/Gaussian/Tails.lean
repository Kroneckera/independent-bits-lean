/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.Gaussian.Rescaling

/-!
# The error terms of a Gaussian expansion

Outline: `GUIDE.md` §12.14a.

Let `R = radius * n ^ (1 / 2) / 4` and suppose that `R ≥ 1`. The error of the two-term expansion
consists of three integrals: the Taylor remainder over `|u| < R`, the rescaled integrand over
`|u| ≥ R`, and the Taylor polynomial over `|u| ≥ R`. Each is dominated by a Gaussian with a factor
of order `n ^ (-2)`.

* `Percolation.Expansion.GaussianData.norm_setIntegral_remainder_le`: the Taylor remainder.
* `Percolation.Expansion.GaussianData.norm_setIntegral_rescaled_tail_le`: the tail of the integrand.
* `Percolation.Expansion.GaussianData.norm_setIntegral_taylor_tail_le`: the tail of the polynomial.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology

namespace Percolation.Expansion.GaussianData

variable {m : ℕ} {s₀ : Fin m → ℂ} {r_s r_θ : ℝ} (D : GaussianData m s₀ r_s r_θ)

/-- The radius in the rescaled variable that separates the Taylor expansion from the tails. -/
noncomputable def cutoff (n : ℕ) : ℝ := D.radius / 4 * √n

/-- The cutoff is positive. -/
theorem cutoff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < D.cutoff n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (div_pos D.radius_pos four_pos) (Real.sqrt_pos.2 h)

/-- The fourth power of the cutoff in terms of the radius:
`cutoff n ^ 4 = radius ^ 4 * n ^ 2 / 256`. -/
private theorem cutoff_pow_four (n : ℕ) :
    D.cutoff n ^ 4 = D.radius ^ 4 * (n : ℝ) ^ 2 / 256 := by
  have h : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  unfold cutoff
  calc (D.radius / 4 * √(n : ℝ)) ^ 4 = D.radius ^ 4 / 256 * (√(n : ℝ) ^ 2) ^ 2 := by ring
    _ = D.radius ^ 4 * (n : ℝ) ^ 2 / 256 := by rw [h]; ring

/-- The fourth power of the cutoff is of order `n ^ 2`. -/
theorem one_div_cutoff_pow_four_le {n : ℕ} (hn : 1 ≤ n) :
    1 / D.cutoff n ^ 4 ≤ 2 ^ 20 * D.mφ ^ 4 * D.scale ^ 4 / n ^ 2 := by
  have hr : D.radius ≠ 0 := D.radius_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact this.ne'
  have h8 : 1 / D.radius ≤ 8 * D.mφ * D.scale :=
    D.one_div_radius_le.trans (mul_le_mul_of_nonneg_left D.scale₁_le_scale
      (mul_nonneg (by norm_num) D.mφ_pos.le))
  have hpow : (1 / D.radius) ^ 4 ≤ (8 * D.mφ * D.scale) ^ 4 :=
    pow_le_pow_left₀ (one_div_nonneg.2 D.radius_pos.le) h8 4
  calc 1 / D.cutoff n ^ 4 = 256 * (1 / D.radius) ^ 4 / (n : ℝ) ^ 2 := by
        rw [cutoff_pow_four]
        field_simp
    _ ≤ 256 * (8 * D.mφ * D.scale) ^ 4 / (n : ℝ) ^ 2 := by
        gcongr
    _ = 2 ^ 20 * D.mφ ^ 4 * D.scale ^ 4 / n ^ 2 := by ring

/-- The reciprocal of `cQ ^ 2` in terms of `scale`. -/
theorem one_add_div_cQ_sq_le : 1 + 128 / D.cQ ^ 2 ≤ 2 ^ 7 * D.scale ^ 2 := by
  have hQ := one_div_pos.2 D.hcQ
  have h1 : 1 / D.cQ + 1 ≤ D.scale := D.inv_cQ_add_one_le_scale₁.trans D.scale₁_le_scale
  have hsq : (1 / D.cQ + 1) ^ 2 ≤ D.scale ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have key : 1 + 128 / D.cQ ^ 2 ≤ 2 ^ 7 * (1 / D.cQ + 1) ^ 2 := by
    rw [show 128 / D.cQ ^ 2 = 128 * (1 / D.cQ) ^ 2 by ring]
    nlinarith
  exact key.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

/-- The fourth power of `1 + √x` is at most `4 (1 + x) ^ 2`. -/
private theorem one_add_sqrt_pow_four_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + √x) ^ 4 ≤ 4 * (1 + x) ^ 2 := by
  have h := one_add_sqrt_sq_le hx
  calc (1 + √x) ^ 4 = ((1 + √x) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (1 + x)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 * (1 + x) ^ 2 := by ring

/-- The rescaling factor `n ^ (-1 / 2)` times `(1 + √x) / radius` equals
`(1 + √x) / (4 cutoff n)`. -/
private theorem norm_inv_sqrt_mul_div {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ‖(((√(n : ℝ))⁻¹ : ℝ) : ℂ)‖ * ((1 + √x) / D.radius) =
      (1 + √x) / (4 * D.cutoff n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hr : D.radius ≠ 0 := D.radius_pos.ne'
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  unfold cutoff
  field_simp

/-- The rescaling factor is at most half the radius of the circle, inside the cutoff. -/
private theorem norm_inv_sqrt_le_half_circleRadius {n : ℕ} (hn : 1 ≤ n) {u : Fin m → ℝ}
    (hcut : 1 ≤ D.cutoff n) (hu : euclidSq u < D.cutoff n ^ 2) :
    ‖(((√(n : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤ D.circleRadius u / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hc0 := D.cutoff_pos hn
  have hsx : √(euclidSq u) < D.cutoff n := (Real.sqrt_lt' hc0).2 hu
  have h4c : 4 * D.cutoff n = D.radius * √(n : ℝ) := by
    unfold cutoff
    ring
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le), circleRadius, div_div,
    inv_eq_one_div, div_le_div_iff₀ hs (by have := Real.sqrt_nonneg (euclidSq u); positivity)]
  linarith [Real.sqrt_nonneg (euclidSq u)]

/-- Half of the exponent absorbs the factor `(1 + x) ^ 2`, at the cost of a constant. -/
private theorem one_add_sq_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-(D.cQ / 4 * x)) ≤
      4 * (1 + 128 / D.cQ ^ 2) * Real.exp (-(D.cQ / 8 * x)) := by
  have hQ : D.cQ ≠ 0 := D.hcQ.ne'
  have h := one_add_pow_mul_exp_neg_le (b := D.cQ / 4) (div_pos D.hcQ four_pos) hx 2
  have e1 : (2 : ℝ) ^ 2 * (1 + ((Nat.factorial 2 : ℕ) : ℝ) * (2 / (D.cQ / 4)) ^ 2) =
      4 * (1 + 128 / D.cQ ^ 2) := by
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]]
    field_simp
    ring
  have e2 : D.cQ / 4 / 2 = D.cQ / 8 := by ring
  rw [e1, e2] at h
  exact h

/-- The Taylor remainder with the Gaussian factor, dominated by a Gaussian. -/
theorem norm_rescaled_sub_taylor_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n)
    (hcut : 1 ≤ D.cutoff n) {u : Fin m → ℝ} (hu : euclidSq u < D.cutoff n ^ 2) :
    ‖D.rescaled n s u - D.taylor n s u‖ ≤
      D.mA * (1 + 128 / D.cQ ^ 2) / (8 * D.cutoff n ^ 4) * Real.exp (-(D.cQ / 8 * euclidSq u)) := by
  have hA := D.mA_pos
  have hQ := D.hcQ
  have hx0 := euclidSq_nonneg u
  have hW := D.norm_gaussianIntegrand_sub_sum_le hs u
    (D.norm_inv_sqrt_le_half_circleRadius hn hcut hu)
  rw [mul_div_assoc, D.norm_inv_sqrt_mul_div hn] at hW
  have h4 := one_add_sqrt_pow_four_le hx0
  have hexp : Real.exp (D.cQ / 8 * euclidSq u) * Real.exp (-(D.cQ / 2 * euclidSq u)) ≤
      Real.exp (-(D.cQ / 4 * euclidSq u)) := by
    rw [← Real.exp_add]
    gcongr
    nlinarith [mul_nonneg hQ.le hx0]
  have hheq : D.rescaled n s u - D.taylor n s u =
      (gaussianIntegrand D.A D.φ D.Q s u (((√(n : ℝ))⁻¹ : ℝ) : ℂ) -
        ∑ k ∈ range 4, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ k *
          gaussianCoeff D.A D.φ D.Q k s u) * gaussianWeight D.Q s u := by
    unfold rescaled taylor
    ring
  have hK : 0 ≤ D.mA / (128 * D.cutoff n ^ 4) := div_nonneg hA.le (by positivity)
  have hK' : 0 ≤ D.mA / (32 * D.cutoff n ^ 4) := div_nonneg hA.le (by positivity)
  rw [hheq, norm_mul]
  calc _ ≤ 2 * (D.mA * Real.exp (D.cQ / 8 * euclidSq u)) *
          ((1 + √(euclidSq u)) / (4 * D.cutoff n)) ^ 4 *
          Real.exp (-(D.cQ / 2 * euclidSq u)) :=
        mul_le_mul hW (D.norm_gaussianWeight_le hs u) (norm_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hA.le (Real.exp_pos _).le))
            (by positivity))
    _ = D.mA / (128 * D.cutoff n ^ 4) *
          ((1 + √(euclidSq u)) ^ 4 * (Real.exp (D.cQ / 8 * euclidSq u) *
            Real.exp (-(D.cQ / 2 * euclidSq u)))) := by
        ring
    _ ≤ D.mA / (128 * D.cutoff n ^ 4) *
          (4 * (1 + euclidSq u) ^ 2 * Real.exp (-(D.cQ / 4 * euclidSq u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h4 hexp (by positivity) (by positivity)) hK
    _ = D.mA / (32 * D.cutoff n ^ 4) * ((1 + euclidSq u) ^ 2 *
          Real.exp (-(D.cQ / 4 * euclidSq u))) := by
        ring
    _ ≤ D.mA / (32 * D.cutoff n ^ 4) *
          (4 * (1 + 128 / D.cQ ^ 2) * Real.exp (-(D.cQ / 8 * euclidSq u))) :=
        mul_le_mul_of_nonneg_left (D.one_add_sq_mul_exp_neg_le hx0) hK'
    _ = D.mA * (1 + 128 / D.cQ ^ 2) / (8 * D.cutoff n ^ 4) *
          Real.exp (-(D.cQ / 8 * euclidSq u)) := by
        ring

/-- The Taylor polynomial with the Gaussian factor, dominated by a Gaussian. -/
theorem norm_taylor_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n)
    (hcut : 1 ≤ D.cutoff n) (u : Fin m → ℝ) :
    ‖D.taylor n s u‖ ≤
      64 * D.mA * (1 + 128 / D.cQ ^ 2) * Real.exp (-(D.cQ / 8 * euclidSq u)) := by
  have hA := D.mA_pos
  have hx0 := euclidSq_nonneg u
  have hc1 : (1 : ℝ) ≤ 4 * D.cutoff n := by linarith
  have hT : ∀ k ∈ range 4,
      ‖(((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ k * gaussianCoeff D.A D.φ D.Q k s u *
        gaussianWeight D.Q s u‖ ≤
        D.mA * (4 * (1 + euclidSq u) ^ 2) * Real.exp (-(D.cQ / 4 * euclidSq u)) := by
    intro k hk
    have hk4 : k ≤ 4 := (Finset.mem_range.1 hk).le
    have hqk : ((1 + √(euclidSq u)) / (4 * D.cutoff n)) ^ k ≤ 4 * (1 + euclidSq u) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 1 + √(euclidSq u) := by linarith [Real.sqrt_nonneg (euclidSq u)]
      calc ((1 + √(euclidSq u)) / (4 * D.cutoff n)) ^ k ≤ (1 + √(euclidSq u)) ^ k :=
            pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hc1) k
        _ ≤ (1 + √(euclidSq u)) ^ 4 := pow_le_pow_right₀ h1 hk4
        _ ≤ 4 * (1 + euclidSq u) ^ 2 := one_add_sqrt_pow_four_le hx0
    have hc := D.norm_gaussianCoeff_mul_weight_le hs u k
    rw [mul_assoc, norm_mul, norm_pow]
    calc ‖(((√(n : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ k *
          ‖gaussianCoeff D.A D.φ D.Q k s u * gaussianWeight D.Q s u‖
        ≤ ‖(((√(n : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ k *
          (D.mA * ((1 + √(euclidSq u)) / D.radius) ^ k *
            Real.exp (-(D.cQ / 4 * euclidSq u))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = D.mA * ((1 + √(euclidSq u)) / (4 * D.cutoff n)) ^ k *
            Real.exp (-(D.cQ / 4 * euclidSq u)) := by
          rw [← D.norm_inv_sqrt_mul_div hn, mul_pow]
          ring
      _ ≤ D.mA * (4 * (1 + euclidSq u) ^ 2) * Real.exp (-(D.cQ / 4 * euclidSq u)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqk hA.le)
            (Real.exp_pos _).le
  unfold taylor
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    (D.mA * (4 * (1 + euclidSq u) ^ 2) * Real.exp (-(D.cQ / 4 * euclidSq u))) hT).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have h := D.one_add_sq_mul_exp_neg_le hx0
  calc ((4 : ℕ) : ℝ) * (D.mA * (4 * (1 + euclidSq u) ^ 2) *
        Real.exp (-(D.cQ / 4 * euclidSq u)))
      = 16 * D.mA * ((1 + euclidSq u) ^ 2 * Real.exp (-(D.cQ / 4 * euclidSq u))) := by
        push_cast
        ring
    _ ≤ 16 * D.mA * (4 * (1 + 128 / D.cQ ^ 2) * Real.exp (-(D.cQ / 8 * euclidSq u))) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hA.le)
    _ = 64 * D.mA * (1 + 128 / D.cQ ^ 2) * Real.exp (-(D.cQ / 8 * euclidSq u)) := by
        ring

/-- Absorption of the constants: at most two factors `scale ^ 2` and one factor `cutoff ^ (-4)`. -/
private theorem const_div_cutoff_le {n : ℕ} (hn : 1 ≤ n) {K : ℝ} {k : ℕ} (hk : k ≤ 4)
    (hK : K ≤ 2 ^ 22 * D.mA * D.scale ^ k) :
    K * (1 / D.cutoff n ^ 4) * D.scale ^ m ≤
      2 ^ 42 * (D.mA * D.mφ ^ 4 * D.scale ^ (m + 8)) / n ^ 2 := by
  have hA := D.mA_pos
  have hS := D.one_le_scale
  have hcut := pow_pos (D.cutoff_pos hn) 4
  have hK' : K ≤ 2 ^ 22 * D.mA * D.scale ^ 4 := hK.trans (by gcongr)
  calc K * (1 / D.cutoff n ^ 4) * D.scale ^ m
      ≤ 2 ^ 22 * D.mA * D.scale ^ 4 * (2 ^ 20 * D.mφ ^ 4 * D.scale ^ 4 / n ^ 2) * D.scale ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK' (D.one_div_cutoff_pow_four_le hn)
          (by positivity) (by positivity)) (by positivity)
    _ = 2 ^ 42 * (D.mA * D.mφ ^ 4 * D.scale ^ (m + 8)) / n ^ 2 := by ring

/-- **The Taylor remainder** contributes `O (n ^ (-2))`. -/
theorem norm_setIntegral_remainder_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n)
    (hcut : 1 ≤ D.cutoff n) :
    ((2 * Real.pi) ^ m)⁻¹ *
      ‖∫ u in {u : Fin m → ℝ | euclidSq u < D.cutoff n ^ 2}, (D.rescaled n s u - D.taylor n s u)‖ ≤
      2 ^ 42 * (D.mA * D.mφ ^ 4 * D.scale ^ (m + 8)) / n ^ 2 := by
  have hA := D.mA_pos
  have hQ := D.hcQ
  have hcut0 := D.cutoff_pos hn
  have hS := D.one_le_scale
  refine (inv_two_pi_pow_mul_norm_setIntegral_le (b := D.cQ / 8) (S := D.scale)
    (isOpen_lt continuous_euclidSq continuous_const).measurableSet (by positivity) (by positivity)
    ?_ fun u hu => D.norm_rescaled_sub_taylor_le hs hn hcut hu).trans ?_
  · refine le_trans ?_ (D.inv_cQ_add_one_le_scale₁.trans D.scale₁_le_scale)
    gcongr
    linarith
  · refine le_trans (le_of_eq ?_) (D.const_div_cutoff_le hn (k := 2)
      (K := D.mA * (1 + 128 / D.cQ ^ 2) / 8) (by norm_num) ?_)
    · field_simp
    · calc D.mA * (1 + 128 / D.cQ ^ 2) / 8 ≤ D.mA * (2 ^ 7 * D.scale ^ 2) / 8 := by
            gcongr
            exact D.one_add_div_cQ_sq_le
        _ ≤ 2 ^ 22 * D.mA * D.scale ^ 2 := by
            nlinarith [mul_nonneg hA.le (sq_nonneg D.scale)]

/-- **The tail of the rescaled integrand** contributes `O (n ^ (-2))`. -/
theorem norm_setIntegral_rescaled_tail_le {sr : Fin m → ℝ}
    (hs : (fun i => (sr i : ℂ)) ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Real.pi) ^ m)⁻¹ *
      ‖∫ u in {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} ∩ {u | D.cutoff n ^ 2 ≤ euclidSq u},
        D.rescaled n (fun i => (sr i : ℂ)) u‖ ≤
      2 ^ 42 * (D.mA * D.mφ ^ 4 * D.scale ^ (m + 8)) / n ^ 2 := by
  have hA := D.mA_pos
  have hφ := D.hcφ
  have hcut0 := D.cutoff_pos hn
  have hS := D.one_le_scale
  have hle := D.inv_cφ_add_one_le_scale
  have hdom : ∀ u ∈ {u : Fin m → ℝ | euclidSq u ≤ D.δ ^ 2 * n} ∩ {u | D.cutoff n ^ 2 ≤ euclidSq u},
      ‖D.rescaled n (fun i => (sr i : ℂ)) u‖ ≤
        D.mA * (2 * (2 / D.cφ) ^ 2 / D.cutoff n ^ 4) * Real.exp (-(D.cφ / 2 * euclidSq u)) :=
    fun u hu => (D.norm_rescaled_le hs hn hu.1).trans (by
      rw [mul_assoc]
      gcongr
      exact exp_neg_mul_le_of_sq_le hφ hcut0 hu.2)
  refine (inv_two_pi_pow_mul_norm_setIntegral_le (S := D.scale) ((measurableSet_euclidSq_le _).inter
    (isClosed_le continuous_const continuous_euclidSq).measurableSet) (by positivity)
    (by positivity) ?_ hdom).trans ?_
  · refine le_trans ?_ hle
    gcongr
    linarith
  · refine le_trans (le_of_eq ?_) (D.const_div_cutoff_le hn (k := 2)
      (K := 8 * D.mA * (1 / D.cφ) ^ 2) (by norm_num) ?_)
    · field_simp
      ring
    · have h : 1 / D.cφ ≤ D.scale := by linarith
      calc 8 * D.mA * (1 / D.cφ) ^ 2 ≤ 2 ^ 22 * D.mA * D.scale ^ 2 := by
            gcongr
            norm_num

/-- **The tail of the Taylor polynomial** contributes `O (n ^ (-2))`. -/
theorem norm_setIntegral_taylor_tail_le {s : Fin m → ℂ} (hs : s ∈ ball s₀ r_s) {n : ℕ} (hn : 1 ≤ n)
    (hcut : 1 ≤ D.cutoff n) :
    ((2 * Real.pi) ^ m)⁻¹ *
      ‖∫ u in {u : Fin m → ℝ | D.cutoff n ^ 2 ≤ euclidSq u}, D.taylor n s u‖ ≤
      2 ^ 42 * (D.mA * D.mφ ^ 4 * D.scale ^ (m + 8)) / n ^ 2 := by
  have hA := D.mA_pos
  have hQ := D.hcQ
  have hcut0 := D.cutoff_pos hn
  have hS := D.one_le_scale
  have hle := D.inv_cQ_add_one_le_scale₁.trans D.scale₁_le_scale
  have hdom : ∀ u ∈ {u : Fin m → ℝ | D.cutoff n ^ 2 ≤ euclidSq u}, ‖D.taylor n s u‖ ≤
      64 * D.mA * (1 + 128 / D.cQ ^ 2) * (2 * (2 / (D.cQ / 8)) ^ 2 / D.cutoff n ^ 4) *
        Real.exp (-(D.cQ / 8 / 2 * euclidSq u)) :=
    fun u hu => (D.norm_taylor_le hs hn hcut u).trans (by
      rw [mul_assoc _ (2 * (2 / (D.cQ / 8)) ^ 2 / D.cutoff n ^ 4)]
      gcongr
      exact exp_neg_mul_le_of_sq_le (by positivity) hcut0 hu)
  refine (inv_two_pi_pow_mul_norm_setIntegral_le (S := D.scale)
    (isClosed_le continuous_const continuous_euclidSq).measurableSet (by positivity)
    (by positivity) ?_ hdom).trans ?_
  · refine le_trans ?_ hle
    gcongr
    linarith
  · refine le_trans (le_of_eq ?_) (D.const_div_cutoff_le hn (k := 4)
      (K := 2 ^ 15 * D.mA * (1 + 128 / D.cQ ^ 2) * (1 / D.cQ) ^ 2) (by norm_num) ?_)
    · field_simp
      ring
    · have h : 1 / D.cQ ≤ D.scale := by linarith
      calc 2 ^ 15 * D.mA * (1 + 128 / D.cQ ^ 2) * (1 / D.cQ) ^ 2
          ≤ 2 ^ 15 * D.mA * (2 ^ 7 * D.scale ^ 2) * D.scale ^ 2 := by
            gcongr
            exact D.one_add_div_cQ_sq_le
        _ = 2 ^ 22 * D.mA * D.scale ^ 4 := by ring

end Percolation.Expansion.GaussianData
