/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Percolation.Tools.Renewal.FourierInversion

/-!
# Contour shifts for periodic functions

Outline: `GUIDE.md` §12.14a.

For a `2πi`-periodic function `h` the integrals of `h` along the two horizontal sides of a rectangle
`[a, b] × [-π, π]` cancel, so that the integral over a vertical period does not depend on the
abscissa as long as no pole is crossed. A simple zero `z₀` of `1 - F` between the two abscissas
contributes the residue of `G / (1 - F) * exp (-n z)` at `z₀`. The pole is removed by subtraction of
the periodic kernel `1 / (1 - exp (z₀ - z))`, whose integrals are computed from the geometric
series.

* `Percolation.Expansion.periodic_vertical_shift_holo`: the shift without poles.
* `Percolation.Expansion.setIntegral_periodicPole_left` and
  `Percolation.Expansion.setIntegral_periodicPole_right`: the integrals of the periodic kernel on
  the two sides of its pole.
* `Percolation.Expansion.periodic_vertical_shift_pole`: the shift across one simple pole.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Asymptotics Topology

namespace Percolation.Expansion

/-- The closed rectangle `[a, b] × [-π, π]` in `ℂ`. -/
def periodRect (a b : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ -Real.pi ≤ z.im ∧ z.im ≤ Real.pi}

/-- Membership in the rectangle, by the real and imaginary parts. -/
theorem mem_periodRect {a b : ℝ} {z : ℂ} :
    z ∈ periodRect a b ↔ a ≤ z.re ∧ z.re ≤ b ∧ -Real.pi ≤ z.im ∧ z.im ≤ Real.pi :=
  Iff.rfl

/-! ### Shifts without poles -/

/-- The vertical integrals of `h` agree if `h` takes equal values on the two horizontal sides. -/
private theorem setIntegral_vertical_eq {h : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hside : ∀ x ∈ Set.Icc a b, h (x + Real.pi * Complex.I) = h (x + (-Real.pi : ℝ) * Complex.I))
    (hdiff : DifferentiableOn ℂ h (periodRect a b)) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, h (a + θ * Complex.I) =
      ∫ θ in Set.Icc (-Real.pi) Real.pi, h (b + θ * Complex.I) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let z : ℂ := (a : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (Real.pi : ℂ) * Complex.I
  have hzre : z.re = a := by simp [z]
  have hzim : z.im = -Real.pi := by simp [z]
  have hwre : w.re = b := by simp [w]
  have hwim : w.im = Real.pi := by simp [w]
  have hrect : Complex.reProdIm (Set.uIcc z.re w.re) (Set.uIcc z.im w.im) ⊆ periodRect a b := by
    intro u hu
    rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le hab, Set.uIcc_of_le hpi] at hu
    exact ⟨hu.1.1, hu.1.2, hu.2.1, hu.2.2⟩
  have hbdry := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h z w (hdiff.mono hrect)
  rw [hzre, hwre, hzim, hwim] at hbdry
  have hhoriz : (∫ x : ℝ in a..b, h ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) =
      ∫ x : ℝ in a..b, h ((x : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    exact (hside x hx).symm
  rw [hhoriz, sub_self, zero_add, sub_eq_zero] at hbdry
  simp only [smul_eq_mul] at hbdry
  have hvert := mul_left_cancel₀ Complex.I_ne_zero hbdry
  rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hvert
  exact hvert.symm

/-- **Shift of a vertical period.** If `h` is `2πi`-periodic and complex differentiable on
`periodRect a b`, then its integrals over a period along `Re z = a` and `Re z = b` agree. -/
theorem periodic_vertical_shift_holo {h : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hper : ∀ z : ℂ, h (z + 2 * Real.pi * Complex.I) = h z)
    (hdiff : DifferentiableOn ℂ h (periodRect a b)) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, h (a + θ * Complex.I) =
      ∫ θ in Set.Icc (-Real.pi) Real.pi, h (b + θ * Complex.I) := by
  refine setIntegral_vertical_eq hab (fun x _ => ?_) hdiff
  rw [← hper (x + (-Real.pi : ℝ) * Complex.I)]
  congr 1
  push_cast
  ring

/-! ### The periodic kernel -/

/-- Term-by-term integration of an absolutely convergent Fourier series over a period. -/
private theorem setIntegral_Icc_tsum_mul_exp {c : ℕ → ℂ} {m : ℕ → ℤ}
    (hc : Summable fun k => ‖c k‖) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi,
      (∑' k : ℕ, c k * Complex.exp ((θ : ℂ) * (m k : ℂ) * Complex.I)) =
      ∑' k : ℕ, c k * (if m k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
  have hnorm : ∀ (θ : ℝ) (k : ℕ),
      ‖c k * Complex.exp ((θ : ℂ) * (m k : ℂ) * Complex.I)‖ = ‖c k‖ := fun θ k => by
    rw [norm_mul, Complex.norm_exp]
    have hre : ((θ : ℂ) * (m k : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one]
  have hint : ∀ k : ℕ, Integrable
      (fun θ : ℝ => c k * Complex.exp ((θ : ℂ) * (m k : ℂ) * Complex.I))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := fun k =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
  have hsum := hasSum_integral_of_summable_integral_norm hint (by
    simp_rw [hnorm, integral_const]
    exact hc.const_smul _)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [integral_const_mul, Percolation.Renewal.setIntegral_Icc_exp_int_mul]

/-- The modulus of `exp (θ k i)` is `1` for real `θ` and integer `k`. -/
private theorem norm_exp_real_int_mul_I (θ : ℝ) (k : ℤ) :
    ‖Complex.exp (θ * k * Complex.I)‖ = 1 := by
  have hre : ((θ : ℂ) * (k : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- A character divided by `1 - r * exp (i s θ)`, integrated by the geometric series. -/
private theorem setIntegral_exp_div_one_sub {r : ℂ} (hr : ‖r‖ < 1) (l s : ℤ) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (θ * l * Complex.I) / (1 - r * Complex.exp (θ * s * Complex.I)) =
      ∑' k : ℕ, r ^ k * if l + k * s = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  have hpt : ∀ θ : ℝ, Complex.exp (θ * l * Complex.I) /
      (1 - r * Complex.exp (θ * s * Complex.I)) =
      ∑' k : ℕ, r ^ k * Complex.exp ((θ : ℂ) * ((l + (k : ℤ) * s : ℤ) : ℂ) * Complex.I) := by
    intro θ
    have hw : ‖r * Complex.exp (θ * s * Complex.I)‖ < 1 := by
      rw [norm_mul, norm_exp_real_int_mul_I, mul_one]; exact hr
    rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hw, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [mul_pow, ← Complex.exp_natCast_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hc : Summable fun k : ℕ => ‖r ^ k‖ := by
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg r) hr
  simp_rw [hpt]
  exact setIntegral_Icc_tsum_mul_exp hc

/-- The kernel `1 / (1 - (q v)⁻¹)` in terms of the convergent geometric series in `q v`. -/
private theorem mul_div_one_sub_inv {A X q v : ℂ} (hw : q * v ≠ 0) (hw1 : 1 - q * v ≠ 0) :
    A * X / (1 - (q * v)⁻¹) = -(A * q) * (v * X / (1 - q * v)) := by
  have hw' : (q * v)⁻¹ * (q * v) = 1 := inv_mul_cancel₀ hw
  have hden : 1 - (q * v)⁻¹ = -(1 - q * v) * (q * v)⁻¹ := by
    linear_combination (-1 : ℂ) * hw'
  rw [hden]
  field_simp

/-- **Left vertical integral of the periodic pole kernel**: for `n ≥ 1` and `a < z₀.re`,
`∫_{-π}^π exp (-n (a + i θ)) / (1 - exp (z₀ - (a + i θ))) dθ = -2 π exp (-n z₀)`. -/
theorem setIntegral_periodicPole_left {z₀ : ℂ} {a : ℝ} (ha : a < z₀.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (-((n : ℂ) * (a + θ * Complex.I))) /
        (1 - Complex.exp (z₀ - (a + θ * Complex.I))) =
      -((2 * Real.pi : ℝ) : ℂ) * Complex.exp (-((n : ℂ) * z₀)) := by
  have hr : ‖Complex.exp ((a : ℂ) - z₀)‖ < 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
  have hfun : ∀ θ : ℝ, Complex.exp (-((n : ℂ) * (a + θ * Complex.I))) /
        (1 - Complex.exp (z₀ - (a + θ * Complex.I))) =
      -(Complex.exp (-((n : ℂ) * a)) * Complex.exp ((a : ℂ) - z₀)) *
        (Complex.exp (θ * ((1 - (n : ℤ) : ℤ) : ℂ) * Complex.I) /
          (1 - Complex.exp ((a : ℂ) - z₀) *
            Complex.exp (θ * ((1 : ℤ) : ℂ) * Complex.I))) := by
    intro θ
    have e1 : Complex.exp (-((n : ℂ) * (a + θ * Complex.I))) =
        Complex.exp (-((n : ℂ) * a)) * Complex.exp (-((n : ℂ) * (θ * Complex.I))) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.exp (z₀ - (a + θ * Complex.I)) =
        (Complex.exp ((a : ℂ) - z₀) *
          Complex.exp (θ * ((1 : ℤ) : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
    have e3 : Complex.exp (θ * ((1 - (n : ℤ) : ℤ) : ℂ) * Complex.I) =
        Complex.exp (θ * ((1 : ℤ) : ℂ) * Complex.I) *
          Complex.exp (-((n : ℂ) * (θ * Complex.I))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hwn : ‖Complex.exp ((a : ℂ) - z₀) *
        Complex.exp (θ * ((1 : ℤ) : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, norm_exp_real_int_mul_I, mul_one]; exact hr
    have hw : Complex.exp ((a : ℂ) - z₀) *
        Complex.exp (θ * ((1 : ℤ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hw1 : 1 - Complex.exp ((a : ℂ) - z₀) *
        Complex.exp (θ * ((1 : ℤ) : ℂ) * Complex.I) ≠ 0 :=
      sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hwn; exact lt_irrefl _ hwn
    rw [e1, e2, e3]
    exact mul_div_one_sub_inv hw hw1
  have hzero : ∀ k : ℕ, k ≠ n - 1 →
      Complex.exp ((a : ℂ) - z₀) ^ k *
        (if 1 - (n : ℤ) + (k : ℤ) * 1 = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) = 0 :=
    fun k hk => by
    have hk' : ¬ (1 - (n : ℤ) + (k : ℤ) * 1 = 0) := by omega
    simp only [hk', ↓reduceIte, mul_zero]
  simp_rw [hfun]
  have hc : 1 - (n : ℤ) + ((n - 1 : ℕ) : ℤ) * 1 = 0 := by omega
  rw [integral_const_mul, setIntegral_exp_div_one_sub hr (1 - (n : ℤ)) 1,
    tsum_eq_single (n - 1) hzero]
  simp only [hc, ↓reduceIte]
  have hpow : Complex.exp ((a : ℂ) - z₀) ^ (n - 1) * Complex.exp ((a : ℂ) - z₀) =
      Complex.exp (n * (a - z₀)) := by
    rw [← pow_succ, Nat.sub_add_cancel hn, Complex.exp_natCast_mul]
  have key : Complex.exp (-((n : ℂ) * a)) *
      (Complex.exp ((a : ℂ) - z₀) ^ (n - 1) * Complex.exp ((a : ℂ) - z₀)) =
      Complex.exp (-((n : ℂ) * z₀)) := by
    rw [hpow, ← Complex.exp_add]; congr 1; ring
  linear_combination (-((2 * Real.pi : ℝ) : ℂ)) * key

/-- **Right vertical integral of the periodic pole kernel**: for `n ≥ 1` and `z₀.re < b`,
`∫_{-π}^π exp (-n (b + i θ)) / (1 - exp (z₀ - (b + i θ))) dθ = 0`. -/
theorem setIntegral_periodicPole_right {z₀ : ℂ} {b : ℝ} (hb : z₀.re < b) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi,
      Complex.exp (-((n : ℂ) * (b + θ * Complex.I))) /
        (1 - Complex.exp (z₀ - (b + θ * Complex.I))) = 0 := by
  have hr : ‖Complex.exp (z₀ - (b : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
  have hfun : ∀ θ : ℝ, Complex.exp (-((n : ℂ) * (b + θ * Complex.I))) /
        (1 - Complex.exp (z₀ - (b + θ * Complex.I))) =
      Complex.exp (-((n : ℂ) * b)) * (Complex.exp (θ * ((-(n : ℤ) : ℤ) : ℂ) * Complex.I) /
        (1 - Complex.exp (z₀ - b) * Complex.exp (θ * ((-1 : ℤ) : ℂ) * Complex.I))) := by
    intro θ
    have e1 : Complex.exp (-((n : ℂ) * (b + θ * Complex.I))) =
        Complex.exp (-((n : ℂ) * b)) *
          Complex.exp (θ * ((-(n : ℤ) : ℤ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (z₀ - (b + θ * Complex.I)) =
        Complex.exp (z₀ - b) * Complex.exp (θ * ((-1 : ℤ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2, mul_div_assoc]
  simp_rw [hfun]
  rw [integral_const_mul, setIntegral_exp_div_one_sub hr (-(n : ℤ)) (-1)]
  have hz : ∀ k : ℕ, Complex.exp (z₀ - b) ^ k *
      (if -(n : ℤ) + (k : ℤ) * (-1) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) = 0 :=
    fun k => by
    have hk : ¬ (-(n : ℤ) + (k : ℤ) * (-1) = 0) := by omega
    simp only [hk, ↓reduceIte, mul_zero]
  simp only [hz, tsum_zero, mul_zero]

/-! ### Shift across a simple pole -/

/-- Away from `z₀`, `exp (z₀ - z) ≠ 1` whenever `|z.im - z₀.im| < 2π`. -/
private theorem exp_sub_ne_one_of_im_lt {z₀ z : ℂ} (hne : z ≠ z₀)
    (him : |z.im - z₀.im| < 2 * Real.pi) : Complex.exp (z₀ - z) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk_im : z₀.im - z.im = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp [Complex.mul_im] at this
    linarith
  have hk_abs : |(k : ℝ)| < 1 := by
    have h1 : |z.im - z₀.im| = 2 * Real.pi * |(k : ℝ)| := by
      rw [show z.im - z₀.im = -((k : ℝ) * (2 * Real.pi)) by linarith, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      ring
    have h2 : 2 * Real.pi * |(k : ℝ)| < 2 * Real.pi * 1 := by linarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  have hk0 : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast hk_abs
    have h2 := abs_lt.mp h1
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact hne (sub_eq_zero.mp hk).symm

/-- The periodic kernel cancels the simple pole of `G / (1 - F)` at `z₀`: the sum is
`o ((z - z₀)⁻¹)`, the condition of the theorem on removable singularities. -/
private theorem isLittleO_pole_cancel {G F : ℂ → ℂ} {z₀ : ℂ} (n : ℕ)
    (hG : DifferentiableAt ℂ G z₀) (hF : DifferentiableAt ℂ F z₀)
    (hFz₀ : F z₀ = 1) (hF'z₀ : deriv F z₀ ≠ 0) :
    let f₀ : ℂ → ℂ := fun z =>
      (G z / (1 - F z) + G z₀ / deriv F z₀ / (1 - Complex.exp (z₀ - z))) *
        Complex.exp (-((n : ℂ) * z))
    (fun z => f₀ z - f₀ z₀) =o[𝓝[≠] z₀] fun z => (z - z₀)⁻¹ := by
  intro f₀
  have hslopeF : Tendsto (slope F z₀) (𝓝[≠] z₀) (𝓝 (deriv F z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt
  have he_deriv : HasDerivAt (fun z : ℂ => Complex.exp (z₀ - z)) (-1) z₀ := by
    have h1 := ((hasDerivAt_id' z₀).const_sub z₀).cexp
    rwa [sub_self, Complex.exp_zero, one_mul] at h1
  have hslopeE : Tendsto (slope (fun z : ℂ => Complex.exp (z₀ - z)) z₀) (𝓝[≠] z₀)
      (𝓝 (-1)) :=
    hasDerivAt_iff_tendsto_slope.mp he_deriv
  have hterm1 : Tendsto (fun z => G z / (-slope F z₀ z)) (𝓝[≠] z₀)
      (𝓝 (-(G z₀ / deriv F z₀))) := by
    have h1 := Tendsto.div hG.continuousAt.continuousWithinAt hslopeF.neg
      (neg_ne_zero.mpr hF'z₀)
    rwa [div_neg] at h1
  have hterm2 : Tendsto (fun z => G z₀ / deriv F z₀ /
      (-slope (fun z : ℂ => Complex.exp (z₀ - z)) z₀ z)) (𝓝[≠] z₀)
      (𝓝 (G z₀ / deriv F z₀)) := by
    have h2 := Tendsto.div (tendsto_const_nhds (x := G z₀ / deriv F z₀)) hslopeE.neg
      (by norm_num)
    rwa [neg_neg, div_one] at h2
  have hexp_tend : Tendsto (fun z => Complex.exp (-((n : ℂ) * z))) (𝓝[≠] z₀)
      (𝓝 (Complex.exp (-((n : ℂ) * z₀)))) :=
    (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  have hprod := ((hterm1.add hterm2).mul hexp_tend)
  rw [neg_add_cancel, zero_mul] at hprod
  have htend : Tendsto (fun z => (z - z₀) * f₀ z) (𝓝[≠] z₀) (𝓝 0) := by
    refine hprod.congr' (eventually_nhdsWithin_of_forall fun z _ => ?_)
    have h1 : G z / (-slope F z₀ z) = (z - z₀) * (G z / (1 - F z)) := by
      rw [slope_def_field, hFz₀, ← neg_div, neg_sub, div_div_eq_mul_div, mul_comm (G z),
        mul_div_assoc]
    have h2 : G z₀ / deriv F z₀ / (-slope (fun w : ℂ => Complex.exp (z₀ - w)) z₀ z) =
        (z - z₀) * (G z₀ / deriv F z₀ / (1 - Complex.exp (z₀ - z))) := by
      rw [slope_def_field, sub_self, Complex.exp_zero, ← neg_div, neg_sub, div_div_eq_mul_div,
        mul_comm (G z₀ / deriv F z₀), mul_div_assoc]
    rw [h1, h2, ← mul_add, mul_assoc]
  refine (Asymptotics.isLittleO_iff_tendsto'
    (eventually_nhdsWithin_of_forall fun z hz hinv =>
      (inv_ne_zero (sub_ne_zero.mpr hz) hinv).elim)).mpr ?_
  have hconst : Tendsto (fun z => (z - z₀) * f₀ z₀) (𝓝[≠] z₀) (𝓝 0) := by
    have hc : Continuous fun z : ℂ => (z - z₀) * f₀ z₀ := by fun_prop
    have h1 := ((hc.continuousAt (x := z₀)).continuousWithinAt (s := {z₀}ᶜ)).tendsto
    rwa [sub_self, zero_mul] at h1
  have hsub := htend.sub hconst
  rw [sub_self] at hsub
  refine (hsub.congr fun z => ?_)
  rw [div_inv_eq_mul]
  ring

/-- A point of the rectangle with `|z₀.im| < π` has `|z.im - z₀.im| < 2π`. -/
private theorem abs_im_sub_lt_of_mem {a b : ℝ} {z₀ z : ℂ} (hz : z ∈ periodRect a b)
    (him : |z₀.im| < Real.pi) : |z.im - z₀.im| < 2 * Real.pi := by
  have hzim : |z.im| ≤ Real.pi := abs_le.mpr ⟨hz.2.2.1, hz.2.2.2⟩
  calc |z.im - z₀.im| ≤ |z.im| + |z₀.im| := abs_sub _ _
    _ < Real.pi + Real.pi := add_lt_add_of_le_of_lt hzim him
    _ = 2 * Real.pi := by ring

/-- The function `G / (1 - F) * exp (-n z)` is differentiable where `F z ≠ 1`. -/
private theorem differentiableAt_div_one_sub_mul_exp {G F : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hG : DifferentiableAt ℂ G z) (hF : DifferentiableAt ℂ F z) (h1F : F z ≠ 1) :
    DifferentiableAt ℂ (fun w => G w / (1 - F w) * Complex.exp (-((n : ℂ) * w))) z := by
  have hd : DifferentiableAt ℂ (fun w => 1 - F w) z := (differentiableAt_const _).sub hF
  have hexp : DifferentiableAt ℂ (fun w => Complex.exp (-((n : ℂ) * w))) z :=
    ((differentiableAt_const _ |>.mul differentiableAt_id).neg).cexp
  exact (hG.div hd (sub_ne_zero.mpr h1F.symm)).mul hexp

/-- The kernel `exp (-n z) / (1 - exp (z₀ - z))` is differentiable where
`exp (z₀ - z) ≠ 1`. -/
private theorem differentiableAt_periodicPole {z₀ z : ℂ} (n : ℕ)
    (h1E : Complex.exp (z₀ - z) ≠ 1) :
    DifferentiableAt ℂ
      (fun w => Complex.exp (-((n : ℂ) * w)) / (1 - Complex.exp (z₀ - w))) z := by
  have hE : DifferentiableAt ℂ (fun w => Complex.exp (z₀ - w)) z :=
    (differentiableAt_const z₀ |>.sub differentiableAt_id).cexp
  have hd : DifferentiableAt ℂ (fun w => 1 - Complex.exp (z₀ - w)) z :=
    (differentiableAt_const _).sub hE
  have hexp : DifferentiableAt ℂ (fun w => Complex.exp (-((n : ℂ) * w))) z :=
    ((differentiableAt_const _ |>.mul differentiableAt_id).neg).cexp
  exact hexp.div hd (sub_ne_zero.mpr h1E.symm)

/-- A function differentiable at every point of a vertical segment is continuous along it. -/
private theorem continuousOn_vertical {g : ℂ → ℂ} {x : ℝ} {s : Set ℝ}
    (hg : ∀ θ ∈ s, DifferentiableAt ℂ g ((x : ℂ) + θ * Complex.I)) :
    ContinuousOn (fun θ : ℝ => g ((x : ℂ) + θ * Complex.I)) s := fun θ hθ =>
  ((hg θ hθ).continuousAt.comp (f := fun t : ℝ => (x : ℂ) + t * Complex.I)
    (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + t * Complex.I).continuousAt
    ).continuousWithinAt

/-- The pole-cancelled integrand is `2πi`-periodic. -/
private theorem poleCancelled_add_two_pi_I {G F : ℂ → ℂ} {z₀ : ℂ} (n : ℕ)
    (hGper : ∀ z : ℂ, G (z + 2 * Real.pi * Complex.I) = G z)
    (hFper : ∀ z : ℂ, F (z + 2 * Real.pi * Complex.I) = F z) (z : ℂ) :
    (G (z + 2 * Real.pi * Complex.I) / (1 - F (z + 2 * Real.pi * Complex.I)) +
      G z₀ / deriv F z₀ / (1 - Complex.exp (z₀ - (z + 2 * Real.pi * Complex.I)))) *
        Complex.exp (-((n : ℂ) * (z + 2 * Real.pi * Complex.I))) =
    (G z / (1 - F z) + G z₀ / deriv F z₀ / (1 - Complex.exp (z₀ - z))) *
      Complex.exp (-((n : ℂ) * z)) := by
  have hexp1 : Complex.exp (z₀ - (z + 2 * Real.pi * Complex.I)) = Complex.exp (z₀ - z) := by
    rw [show z₀ - (z + 2 * Real.pi * Complex.I) = (z₀ - z) - 2 * Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hexp2 : Complex.exp (-((n : ℂ) * (z + 2 * Real.pi * Complex.I))) =
      Complex.exp (-((n : ℂ) * z)) := by
    rw [show -((n : ℂ) * (z + 2 * Real.pi * Complex.I)) =
        -((n : ℂ) * z) - (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_sub, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
  rw [hGper, hFper, hexp1, hexp2]

/-- The pole-cancelled integrand is complex differentiable off `z₀` on `periodRect a b`. -/
private theorem differentiableOn_poleCancelled {G F : ℂ → ℂ} {z₀ : ℂ} {a b : ℝ} {n : ℕ}
    (him : |z₀.im| < Real.pi)
    (hpt : ∀ z ∈ periodRect a b, z ≠ z₀ →
      DifferentiableAt ℂ G z ∧ DifferentiableAt ℂ F z)
    (huniq : ∀ z ∈ periodRect a b, z ≠ z₀ → F z ≠ 1) :
    DifferentiableOn ℂ (fun z => (G z / (1 - F z) + G z₀ / deriv F z₀ /
      (1 - Complex.exp (z₀ - z))) * Complex.exp (-((n : ℂ) * z)))
      (periodRect a b \ {z₀}) := by
  intro z hz
  obtain ⟨hG, hF⟩ := hpt z hz.1 hz.2
  have hP := differentiableAt_div_one_sub_mul_exp n hG hF (huniq z hz.1 hz.2)
  have hK := differentiableAt_periodicPole (z₀ := z₀) n
    (exp_sub_ne_one_of_im_lt hz.2 (abs_im_sub_lt_of_mem hz.1 him))
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (hP.add (hK.const_mul (G z₀ / deriv F z₀))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => ?_)
  dsimp only [Pi.add_apply]
  ring

/-- The vertical integral of `h` at an abscissa `x ∈ [a, b]` off `z₀.re` splits into the
integral of `G / (1 - F) * exp (-n z)` and the residue times the periodic kernel. -/
private theorem setIntegral_poleCancelled {G F : ℂ → ℂ} {z₀ : ℂ} {a b x : ℝ} {n : ℕ}
    {h : ℂ → ℂ}
    (hpt : ∀ z ∈ periodRect a b, z ≠ z₀ →
      DifferentiableAt ℂ G z ∧ DifferentiableAt ℂ F z)
    (huniq : ∀ z ∈ periodRect a b, z ≠ z₀ → F z ≠ 1) (him : |z₀.im| < Real.pi)
    (hh : ∀ z ∈ periodRect a b, z ≠ z₀ → h z =
      G z / (1 - F z) * Complex.exp (-((n : ℂ) * z)) +
        G z₀ / deriv F z₀ * (Complex.exp (-((n : ℂ) * z)) / (1 - Complex.exp (z₀ - z))))
    (hx : x ∈ Set.Icc a b) (hxne : x ≠ z₀.re) :
    ∫ θ in Set.Icc (-Real.pi) Real.pi, h ((x : ℂ) + θ * Complex.I) =
      (∫ θ in Set.Icc (-Real.pi) Real.pi,
        G ((x : ℂ) + θ * Complex.I) / (1 - F ((x : ℂ) + θ * Complex.I)) *
          Complex.exp (-((n : ℂ) * ((x : ℂ) + θ * Complex.I)))) +
      G z₀ / deriv F z₀ * ∫ θ in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (-((n : ℂ) * ((x : ℂ) + θ * Complex.I))) /
          (1 - Complex.exp (z₀ - ((x : ℂ) + θ * Complex.I))) := by
  have hmem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (x : ℂ) + θ * Complex.I ∈ periodRect a b :=
    fun θ hθ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hx.1, hx.2, hθ.1, hθ.2]
  have hne : ∀ θ : ℝ, (x : ℂ) + θ * Complex.I ≠ z₀ := fun θ heq =>
    hxne (by simpa using congrArg Complex.re heq)
  have hcongr : ∫ θ in Set.Icc (-Real.pi) Real.pi, h ((x : ℂ) + θ * Complex.I) =
      ∫ θ in Set.Icc (-Real.pi) Real.pi,
        (G ((x : ℂ) + θ * Complex.I) / (1 - F ((x : ℂ) + θ * Complex.I)) *
          Complex.exp (-((n : ℂ) * ((x : ℂ) + θ * Complex.I))) +
        G z₀ / deriv F z₀ * (Complex.exp (-((n : ℂ) * ((x : ℂ) + θ * Complex.I))) /
          (1 - Complex.exp (z₀ - ((x : ℂ) + θ * Complex.I))))) :=
    setIntegral_congr_fun measurableSet_Icc fun θ hθ => hh _ (hmem θ hθ) (hne θ)
  have hP : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      DifferentiableAt ℂ (fun w => G w / (1 - F w) * Complex.exp (-((n : ℂ) * w)))
        ((x : ℂ) + θ * Complex.I) := fun θ hθ =>
    differentiableAt_div_one_sub_mul_exp n (hpt _ (hmem θ hθ) (hne θ)).1
      (hpt _ (hmem θ hθ) (hne θ)).2 (huniq _ (hmem θ hθ) (hne θ))
  have hK : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      DifferentiableAt ℂ (fun w => Complex.exp (-((n : ℂ) * w)) / (1 - Complex.exp (z₀ - w)))
        ((x : ℂ) + θ * Complex.I) := fun θ hθ =>
    differentiableAt_periodicPole n
      (exp_sub_ne_one_of_im_lt (hne θ) (abs_im_sub_lt_of_mem (hmem θ hθ) him))
  have hintP := ContinuousOn.integrableOn_compact (μ := volume) isCompact_Icc
    (continuousOn_vertical hP)
  have hintK := ContinuousOn.integrableOn_compact (μ := volume) isCompact_Icc
    (continuousOn_vertical hK)
  rw [hcongr, integral_add hintP (hintK.const_mul _), integral_const_mul]

/-- A pole inside the open rectangle has the closed rectangle as a neighbourhood. -/
private theorem periodRect_mem_nhds {a b : ℝ} {z₀ : ℂ} (ha : a < z₀.re) (hb : z₀.re < b)
    (him : |z₀.im| < Real.pi) : periodRect a b ∈ 𝓝 z₀ := by
  have hopen_int :
      IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ -Real.pi < z.im ∧ z.im < Real.pi} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  exact Filter.mem_of_superset
    (hopen_int.mem_nhds ⟨ha, hb, (abs_lt.mp him).1, (abs_lt.mp him).2⟩)
    fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

/-- **Periodic simple-pole contour shift.** Let `G, F : ℂ → ℂ` be `2πi`-periodic and holomorphic
on an open neighborhood of `periodRect a b`, with a unique simple zero `z₀` of `1 - F` in
`periodRect a b` lying in the interior (`a < z₀.re < b`, `|z₀.im| < π`, `F z₀ = 1`,
`deriv F z₀ ≠ 0`). Then for every `n ≥ 1`,
`(2 π)⁻¹ ∫_{-π}^π G(a + i θ)/(1 - F(a + i θ)) e^{-n(a + i θ)} dθ =
  (G z₀ / deriv F z₀) e^{-n z₀} +
    (2 π)⁻¹ ∫_{-π}^π G(b + i θ)/(1 - F(b + i θ)) e^{-n(b + i θ)} dθ`. -/
theorem periodic_vertical_shift_pole {G F : ℂ → ℂ} {a b : ℝ} {z₀ : ℂ}
    (ha : a < z₀.re) (hb : z₀.re < b) (him : |z₀.im| < Real.pi)
    (hGper : ∀ z : ℂ, G (z + 2 * Real.pi * Complex.I) = G z)
    (hFper : ∀ z : ℂ, F (z + 2 * Real.pi * Complex.I) = F z)
    (hopen : ∃ U : Set ℂ, IsOpen U ∧ periodRect a b ⊆ U ∧
      DifferentiableOn ℂ G U ∧ DifferentiableOn ℂ F U)
    (hFz₀ : F z₀ = 1) (hF'z₀ : deriv F z₀ ≠ 0)
    (huniq : ∀ z ∈ periodRect a b, z ≠ z₀ → F z ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi,
        G (a + θ * Complex.I) / (1 - F (a + θ * Complex.I)) *
          Complex.exp (-((n : ℂ) * (a + θ * Complex.I))) =
      G z₀ / deriv F z₀ * Complex.exp (-((n : ℂ) * z₀)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi,
          G (b + θ * Complex.I) / (1 - F (b + θ * Complex.I)) *
            Complex.exp (-((n : ℂ) * (b + θ * Complex.I))) := by
  obtain ⟨U, hUopen, hrectU, hGdiff, hFdiff⟩ := hopen
  have hab : a ≤ b := (ha.trans hb).le
  have hz₀_rect : z₀ ∈ periodRect a b :=
    ⟨ha.le, hb.le, (abs_lt.mp him).1.le, (abs_lt.mp him).2.le⟩
  have hpt : ∀ z ∈ periodRect a b, z ≠ z₀ →
      DifferentiableAt ℂ G z ∧ DifferentiableAt ℂ F z :=
    fun z hz _ => ⟨hGdiff.differentiableAt (hUopen.mem_nhds (hrectU hz)),
      hFdiff.differentiableAt (hUopen.mem_nhds (hrectU hz))⟩
  have hG_at : DifferentiableAt ℂ G z₀ :=
    hGdiff.differentiableAt (hUopen.mem_nhds (hrectU hz₀_rect))
  have hF_at : DifferentiableAt ℂ F z₀ :=
    hFdiff.differentiableAt (hUopen.mem_nhds (hrectU hz₀_rect))
  let f₀ : ℂ → ℂ := fun z =>
    (G z / (1 - F z) + G z₀ / deriv F z₀ / (1 - Complex.exp (z₀ - z))) *
      Complex.exp (-((n : ℂ) * z))
  let h : ℂ → ℂ := Function.update f₀ z₀ (limUnder (𝓝[≠] z₀) f₀)
  have hdiff : DifferentiableOn ℂ h (periodRect a b) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO
      (periodRect_mem_nhds ha hb him)
      (differentiableOn_poleCancelled him hpt huniq)
      (isLittleO_pole_cancel n hG_at hF_at hFz₀ hF'z₀)
  have hside : ∀ x ∈ Set.Icc a b,
      h (x + Real.pi * Complex.I) = h (x + (-Real.pi : ℝ) * Complex.I) := by
    intro x _
    have hne1 : (x : ℂ) + Real.pi * Complex.I ≠ z₀ := fun h' => by
      have := congrArg Complex.im h'
      simp at this
      linarith [(abs_lt.mp him).2]
    have hne2 : (x : ℂ) + (-Real.pi : ℝ) * Complex.I ≠ z₀ := fun h' => by
      have := congrArg Complex.im h'
      simp at this
      linarith [(abs_lt.mp him).1]
    have hper := poleCancelled_add_two_pi_I (z₀ := z₀) n hGper hFper
      ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)
    rw [show (x : ℂ) + (-Real.pi : ℝ) * Complex.I + 2 * Real.pi * Complex.I =
      (x : ℂ) + Real.pi * Complex.I by push_cast; ring] at hper
    simp only [h, Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact hper
  have hh : ∀ z ∈ periodRect a b, z ≠ z₀ → h z =
      G z / (1 - F z) * Complex.exp (-((n : ℂ) * z)) +
        G z₀ / deriv F z₀ *
          (Complex.exp (-((n : ℂ) * z)) / (1 - Complex.exp (z₀ - z))) := by
    intro z _ hz
    simp only [h, Function.update_of_ne hz, f₀]
    ring
  have hshift := setIntegral_vertical_eq hab hside hdiff
  rw [setIntegral_poleCancelled (x := a) hpt huniq him hh ⟨le_rfl, hab⟩ ha.ne,
    setIntegral_poleCancelled (x := b) hpt huniq him hh ⟨hab, le_rfl⟩ hb.ne',
    setIntegral_periodicPole_left ha hn, setIntegral_periodicPole_right hb hn, mul_zero,
    add_zero] at hshift
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  linear_combination ((2 * Real.pi : ℝ) : ℂ)⁻¹ * hshift +
    (G z₀ / deriv F z₀ * Complex.exp (-((n : ℂ) * z₀))) * inv_mul_cancel₀ h2pi_ne

end Percolation.Expansion
