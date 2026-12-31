/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.FourierInversion
public import Percolation.Tools.Renewal.GaussianLayer

/-!
# The local limit theorem for renewal sequences with a transverse displacement

Outline: `GUIDE.md` §1.15.

Let `f` be a renewal kernel on `ℕ × (ι → ℤ)` (`Percolation.Renewal.IsRenewalKernel`) with mean
height `μ` and displacement variance `κ`, let `w` be an even kernel with the same moments, and
`F = w + f ⋆ᵣ₊ F`. Put `m = |ι|`, `V = κ / μ` and `A = (∑ w) / μ / (2 π V) ^ (m / 2)`
(`Percolation.Renewal.amplitude`).

* `Percolation.Renewal.IsRenewalKernel.exists_abs_rpow_mul_sub_le`: uniformly in `y`,
  `n ^ (m / 2) F (n, y) = A e ^ (-|y| ^ 2 / (2 V n)) + O(1 / n)`.
* `Percolation.Renewal.IsRenewalKernel.exists_abs_rpow_mul_sub_sub_le`: transverse differences,
  `n ^ (m / 2 + 1) (F (n, 0) - F (n, y)) = A |y| ^ 2 / (2 V) + O((1 + |y| ^ 2) ^ 2 / n)`.

Logarithmic and ratio forms are in `Percolation.Tools.Renewal.Asymptotics`.
-/

@[expose] public section

open DiscreteConvolution Finset MeasureTheory

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- The amplitude `(∑ w) / μ / (2 π V) ^ (m / 2)`, `V = κ / μ`, in the local limit theorem for the
renewal equation `F = w + f ⋆ᵣ₊ F`. -/
noncomputable def amplitude (f w : ℕ × (ι → ℤ) → ℝ) (κ : ℝ) : ℝ :=
  (∑' v, w v) / meanHeight f /
    (2 * Real.pi * (κ / meanHeight f)) ^ ((Fintype.card ι : ℝ) / 2)

/-- `|1 - e ^ (-x) - x| ≤ x ^ 2` for `x ≥ 0`. -/
private theorem abs_one_sub_exp_neg_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |1 - Real.exp (-x) - x| ≤ x ^ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by linarith) (Real.add_one_le_exp x)).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith [pow_nonneg hx 3]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Half-integer powers through the square root. -/
private theorem rpow_card_div_two {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : x ^ ((m : ℝ) / 2) = √x ^ m := by
  rw [Real.rpow_div_two_eq_sqrt _ hx, Real.rpow_natCast]

/-- Collecting the powers in the Gaussian integral. -/
private theorem sqrt_identity {V n : ℝ} (hV : 0 < V) (hn : 0 < n) (m : ℕ) :
    √n ^ m * (((2 * Real.pi) ^ m)⁻¹ * √(Real.pi / (V / 2 * n)) ^ m) =
      (√(2 * Real.pi * V) ^ m)⁻¹ := by
  rw [← inv_pow, ← mul_pow, ← mul_pow, ← inv_pow]
  congr 1
  have h1 : Real.pi / (V / 2 * n) = (2 * Real.pi) ^ 2 * (2 * Real.pi * V)⁻¹ * n⁻¹ := by
    field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_inv, Real.sqrt_inv]
  have h2 : √n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  field_simp

private theorem sqrt_pow_mul_sqrt_div_pow {n : ℝ} (hn : 0 < n) (c : ℝ) (m : ℕ) :
    √n ^ m * √(Real.pi / (c * n)) ^ m = √(Real.pi / c) ^ m := by
  rw [← mul_pow, ← Real.sqrt_mul hn.le, mul_div_assoc', mul_comm n, mul_div_mul_right _ _ hn.ne']

/-- Normalization of a comparison with a Gaussian integral. -/
private theorem abs_sqrt_pow_mul_sub_le {V c n A₀ x e E : ℝ} (hV : 0 < V) (hn : 0 < n) {m : ℕ}
    (h : |(2 * Real.pi) ^ m * x - A₀ * (√(Real.pi / (V / 2 * n)) ^ m * e)| ≤
      E * √(Real.pi / (c * n)) ^ m) :
    |√n ^ m * x - A₀ / √(2 * Real.pi * V) ^ m * e| ≤
      ((2 * Real.pi) ^ m)⁻¹ * √(Real.pi / c) ^ m * E := by
  have hP : 0 ≤ √n ^ m * ((2 * Real.pi) ^ m)⁻¹ := by positivity
  calc _ = √n ^ m * ((2 * Real.pi) ^ m)⁻¹ *
        |(2 * Real.pi) ^ m * x - A₀ * (√(Real.pi / (V / 2 * n)) ^ m * e)| := by
        rw [← abs_of_nonneg hP, ← abs_mul, div_eq_mul_inv, ← sqrt_identity hV hn m]
        congr 1
        field_simp
    _ ≤ √n ^ m * ((2 * Real.pi) ^ m)⁻¹ * (E * √(Real.pi / (c * n)) ^ m) := by gcongr
    _ = ((2 * Real.pi) ^ m)⁻¹ * (√n ^ m * √(Real.pi / (c * n)) ^ m) * E := by ring
    _ = _ := by rw [sqrt_pow_mul_sqrt_div_pow hn]

private theorem norm_exp_neg_phase_mul_I (θ : ι → ℝ) (y : ι → ℤ) :
    ‖Complex.exp (-(phase θ y * Complex.I))‖ = 1 := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- Integration against `1 - cos` in terms of the Fourier integrals. -/
private theorem integral_mul_one_sub_cos {ν : Measure (ι → ℝ)} {g : (ι → ℝ) → ℂ}
    (hg : Integrable g ν) (y : ι → ℤ) :
    ∫ θ, g θ * ((1 - Real.cos (phase θ y) : ℝ) : ℂ) ∂ν =
      ∫ θ, g θ * Complex.exp (-(phase θ 0 * Complex.I)) ∂ν -
        (∫ θ, g θ * Complex.exp (-(phase θ y * Complex.I)) ∂ν +
          ∫ θ, g θ * Complex.exp (-(phase θ (-y) * Complex.I)) ∂ν) / 2 := by
  have hint : ∀ z : ι → ℤ, Integrable
      (fun θ => g θ * Complex.exp (-(phase θ z * Complex.I))) ν := fun z =>
    hg.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun θ => (norm_exp_neg_phase_mul_I θ z).le)
  have hsum : Integrable (fun θ => g θ * Complex.exp (-(phase θ y * Complex.I)) +
      g θ * Complex.exp (-(phase θ (-y) * Complex.I))) ν := (hint y).add (hint (-y))
  rw [← integral_add (hint y) (hint (-y)), ← integral_div,
    ← integral_sub (hint 0) (hsum.div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [phase_zero_right, phase_neg_right, Complex.ofReal_sub, Complex.ofReal_cos,
    Complex.cos, Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, neg_zero,
    Complex.exp_zero, neg_mul, neg_neg]
  ring

/-- The Gaussian integral of `1 - cos`. -/
private theorem integral_gaussian_mul_one_sub_cos {b : ℝ} (hb : 0 < b) (y : ι → ℤ) :
    ∫ θ : ι → ℝ, ((Real.exp (-(b * ∑ i, θ i ^ 2)) : ℝ) : ℂ) *
      ((1 - Real.cos (phase θ y) : ℝ) : ℂ) =
      ((√(Real.pi / b) ^ Fintype.card ι * (1 - Real.exp (-((∑ i, (y i : ℝ) ^ 2) / (4 * b)))) : ℝ) :
        ℂ) := by
  have hg : Integrable fun θ : ι → ℝ => ((Real.exp (-(b * ∑ i, θ i ^ 2)) : ℝ) : ℂ) :=
    (integrable_exp_neg_mul_sum_sq hb).ofReal
  refine (integral_mul_one_sub_cos hg y).trans ?_
  rw [integral_exp_neg_mul_sum_sq_mul_exp_phase hb, integral_exp_neg_mul_sum_sq_mul_exp_phase hb,
    integral_exp_neg_mul_sum_sq_mul_exp_phase hb]
  simp only [Pi.neg_apply, Int.cast_neg, neg_sq, Pi.zero_apply, Int.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, neg_zero, zero_div,
    Real.exp_zero, mul_one, neg_div]
  push_cast
  ring

namespace IsRenewalKernel

variable {f w F : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

private theorem amplitude_eq [Nonempty ι] (hf : IsRenewalKernel f r κ) :
    amplitude f w κ = (∑' v, w v) / meanHeight f /
      √(2 * Real.pi * (κ / meanHeight f)) ^ Fintype.card ι := by
  have hV := hf.variance_div_meanHeight_pos
  rw [amplitude, rpow_card_div_two (by positivity)]

theorem amplitude_pos [Nonempty ι] (hf : IsRenewalKernel f r κ) (hW : 0 < ∑' v, w v) :
    0 < amplitude f w κ := by
  have hμ := hf.meanHeight_pos
  have hκ := hf.variance_pos
  rw [amplitude]
  positivity

/-- The solution is absolutely summable at each height. -/
theorem summable_norm_height (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) (n : ℕ) :
    Summable fun y => ‖F (n, y)‖ := by
  have hz : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
  have h := hf.summable_pow_mul_norm hw hF (z := 2⁻¹) (by rw [hz]; norm_num)
  have h1 : Summable fun y => (2⁻¹ : ℝ) ^ n * ‖F (n, y)‖ := by
    simpa only [hz] using h.prod_factor n
  exact (summable_mul_left_iff (pow_ne_zero n (by norm_num))).1 h1

theorem continuous_layer (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) (n : ℕ) :
    Continuous (layer F n) := by
  refine continuous_tsum (fun y => by fun_prop) (hf.summable_norm_height hw hF n) fun y θ => ?_
  rw [norm_mul_exp_phase, Complex.norm_real]

/-- Fourier inversion for the values at height `n`. -/
theorem setIntegral_layer_mul_exp (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) (n : ℕ)
    (y : ι → ℤ) :
    ∫ θ in Set.Icc (fun _ : ι => -Real.pi) fun _ => Real.pi,
      layer F n θ * Complex.exp (-(phase θ y * Complex.I)) =
      ((2 * Real.pi) ^ Fintype.card ι : ℝ) * (F (n, y) : ℂ) :=
  setIntegral_cube_tsum_mul_exp (a := fun z => (F (n, z) : ℂ))
    (by simpa only [Complex.norm_real] using hf.summable_norm_height hw hF n) y

/-- An even inhomogeneity has an even solution. -/
theorem solution_neg (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) (n : ℕ) (y : ι → ℤ) : F (n, -y) = F (n, y) := by
  have hs := hf.summable_norm_height hw hF n
  have hs' : Summable fun z => ‖((F (n, -z) : ℝ) : ℂ)‖ := by
    simp only [Complex.norm_real]
    exact hs.comp_injective (i := fun z : ι → ℤ => -z) neg_injective
  have h := setIntegral_cube_tsum_mul_exp hs' y
  have hlayer : ∀ θ : ι → ℝ, ∑' z, ((F (n, -z) : ℝ) : ℂ) * Complex.exp (phase θ z * Complex.I) =
      layer F n θ := fun θ => by
    rw [← hf.layer_neg hw hweven hF n θ, layer, ← (Equiv.neg (ι → ℤ)).tsum_eq]
    refine tsum_congr fun z => ?_
    simp [phase]
  simp_rw [hlayer] at h
  rw [hf.setIntegral_layer_mul_exp hw hF n y] at h
  have hpos : (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ^ Fintype.card ι ≠ 0)
  exact_mod_cast (mul_left_cancel₀ hpos h).symm

/-- Integrating the Gaussian bound for the layers against a bounded multiplier. -/
private theorem exists_norm_setIntegral_sub_integral_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ {χ : (ι → ℝ) → ℂ} {M : ℝ} {G : (ι → ℝ) → ℝ},
      Continuous χ → (∀ θ, ‖χ θ‖ ≤ M) → Integrable G →
      (∀ θ : ι → ℝ, C / n * Real.exp (-(c * (n * ∑ i, θ i ^ 2))) * ‖χ θ‖ ≤ G θ) →
      ‖(∫ θ in Set.Icc (fun _ : ι => -Real.pi) fun _ => Real.pi, layer F n θ * χ θ) -
        ((∑' v, w v) / meanHeight f : ℝ) * ∫ θ : ι → ℝ,
          ((Real.exp (-(κ / meanHeight f / 2 * n * ∑ i, θ i ^ 2)) : ℝ) : ℂ) * χ θ‖ ≤
        ∫ θ, G θ := by
  obtain ⟨C, c, hC, hc, hbound⟩ := hf.exists_norm_layer_sub_gaussian_le hw hweven hF
  have hV := hf.variance_div_meanHeight_pos
  set V := κ / meanHeight f
  set A₀ := (∑' v, w v) / meanHeight f
  refine ⟨C, c, hC, hc, fun n hn χ M G hχ hχM hG hle => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Q : Set (ι → ℝ) := Set.Icc (fun _ => -Real.pi) fun _ => Real.pi
  have hQ : MeasurableSet Q := measurableSet_Icc
  have h1 : Integrable (Set.indicator Q fun θ => layer F n θ * χ θ) :=
    (((hf.continuous_layer hw hF n).mul hχ).continuousOn.integrableOn_compact
      isCompact_Icc).integrable_indicator hQ
  have h2 : Integrable fun θ : ι → ℝ =>
      (A₀ : ℂ) * (((Real.exp (-(V / 2 * n * ∑ i, θ i ^ 2)) : ℝ) : ℂ) * χ θ) :=
    ((integrable_exp_neg_mul_sum_sq (by positivity)).ofReal.mul_bdd hχ.aestronglyMeasurable
      (Filter.Eventually.of_forall hχM)).const_mul _
  rw [← integral_indicator hQ, ← integral_const_mul, ← integral_sub h1 h2]
  refine norm_integral_le_of_norm_le hG (Filter.Eventually.of_forall fun θ => ?_)
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_right (hbound θ n hn) (norm_nonneg (χ θ))).trans (hle θ))
  rw [← norm_mul, sub_mul, ← Set.indicator_mul_left, mul_assoc (V / 2), Complex.ofReal_mul,
    mul_assoc (A₀ : ℂ)]

/-- The values at height `n` against the Gaussian integral. -/
private theorem exists_abs_sub_gaussian_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ y : ι → ℤ,
      |(2 * Real.pi) ^ Fintype.card ι * F (n, y) - (∑' v, w v) / meanHeight f *
        (√(Real.pi / (κ / meanHeight f / 2 * n)) ^ Fintype.card ι *
          Real.exp (-(∑ i, (y i : ℝ) ^ 2) / (4 * (κ / meanHeight f / 2 * n))))| ≤
        C / n * √(Real.pi / (c * n)) ^ Fintype.card ι := by
  obtain ⟨C, c, hC, hc, h⟩ := hf.exists_norm_setIntegral_sub_integral_le hw hweven hF
  have hV := hf.variance_div_meanHeight_pos
  refine ⟨C, c, hC, hc, fun n hn y => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmain := h n hn (χ := fun θ => Complex.exp (-(phase θ y * Complex.I))) (by fun_prop)
    (fun θ => (norm_exp_neg_phase_mul_I θ y).le)
    ((integrable_exp_neg_mul_sum_sq (mul_pos hc hn')).const_mul (C / n)) fun θ => by
      rw [norm_exp_neg_phase_mul_I, mul_one, mul_assoc c]
  rwa [hf.setIntegral_layer_mul_exp hw hF n y,
    integral_exp_neg_mul_sum_sq_mul_exp_phase (by positivity) y, integral_const_mul,
    integral_exp_neg_mul_sum_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hmain

/-- The transverse differences at height `n` against the Gaussian integral. -/
private theorem exists_abs_sub_sub_gaussian_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ y : ι → ℤ,
      |(2 * Real.pi) ^ Fintype.card ι * (F (n, 0) - F (n, y)) - (∑' v, w v) / meanHeight f *
        (√(Real.pi / (κ / meanHeight f / 2 * n)) ^ Fintype.card ι *
          (1 - Real.exp (-((∑ i, (y i : ℝ) ^ 2) / (4 * (κ / meanHeight f / 2 * n))))))| ≤
        C * (∑ i, (y i : ℝ) ^ 2) / n ^ 2 * √(Real.pi / (c * n)) ^ Fintype.card ι := by
  obtain ⟨C, c, hC, hc, h⟩ := hf.exists_norm_setIntegral_sub_integral_le hw hweven hF
  have hV := hf.variance_div_meanHeight_pos
  refine ⟨C / c, c / 2, by positivity, by positivity, fun n hn y => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 ≤ ∑ i, (y i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hχ : ∀ θ, ‖((1 - Real.cos (phase θ y) : ℝ) : ℂ)‖ = 1 - Real.cos (phase θ y) := fun θ =>
    Complex.norm_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))
  have hmain := h n hn (χ := fun θ => ((1 - Real.cos (phase θ y) : ℝ) : ℂ)) (M := 2) (by fun_prop)
    (fun θ => by linarith [hχ θ, Real.neg_one_le_cos (phase θ y)])
    ((integrable_exp_neg_mul_sum_sq (mul_pos (half_pos hc) hn')).const_mul
      (C / c * (∑ i, (y i : ℝ) ^ 2) / n ^ 2)) fun θ => by
      rw [hχ, mul_assoc (c / 2)]
      have h1 : 1 - Real.cos (phase θ y) ≤ (∑ i, θ i ^ 2) * (∑ i, (y i : ℝ) ^ 2) / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := phase θ y), sq_phase_le θ y]
      set Y := ∑ i, (y i : ℝ) ^ 2
      set q := ∑ i, θ i ^ 2
      calc C / n * Real.exp (-(c * (n * q))) * (1 - Real.cos (phase θ y))
          ≤ C / n * Real.exp (-(c * (n * q))) * (q * Y / 2) := by gcongr
        _ = C * Y / (2 * n ^ 2) * (n * q * Real.exp (-(c * (n * q)))) := by field_simp
        _ ≤ C * Y / (2 * n ^ 2) * (2 / c * Real.exp (-(c / 2 * (n * q)))) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le hc _) (by positivity)
        _ = _ := by field_simp
  rwa [integral_mul_one_sub_cos
      ((hf.continuous_layer hw hF n).continuousOn.integrableOn_compact isCompact_Icc) y,
    hf.setIntegral_layer_mul_exp hw hF, hf.setIntegral_layer_mul_exp hw hF,
    hf.setIntegral_layer_mul_exp hw hF, hf.solution_neg hw hweven hF, add_self_div_two, ← mul_sub,
    integral_gaussian_mul_one_sub_cos (by positivity) y, integral_const_mul,
    integral_exp_neg_mul_sum_sq, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmain

/-- **Local limit theorem**, uniformly in the displacement:
`n ^ (m / 2) F (n, y) = A e ^ (-|y| ^ 2 / (2 V n)) + O(1 / n)`. -/
theorem exists_abs_rpow_mul_sub_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ y : ι → ℤ,
      |(n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * F (n, y) -
        amplitude f w κ *
          Real.exp (-(∑ i, (y i : ℝ) ^ 2) / (2 * (κ / meanHeight f) * n))| ≤ C / n := by
  obtain ⟨C, c, hC, hc, h⟩ := hf.exists_abs_sub_gaussian_le hw hweven hF
  refine ⟨((2 * Real.pi) ^ Fintype.card ι)⁻¹ * √(Real.pi / c) ^ Fintype.card ι * C, by positivity,
    fun n hn y => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rpow_card_div_two hn'.le, hf.amplitude_eq, mul_div_assoc,
    show 2 * (κ / meanHeight f) * n = 4 * (κ / meanHeight f / 2 * n) by ring]
  exact abs_sqrt_pow_mul_sub_le hf.variance_div_meanHeight_pos hn' (h n hn y)

/-- **Transverse differences** in the local limit theorem:
`n ^ (m / 2 + 1) (F (n, 0) - F (n, y)) = A |y| ^ 2 / (2 V) + O((1 + |y| ^ 2) ^ 2 / n)`. -/
theorem exists_abs_rpow_mul_sub_sub_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ y : ι → ℤ,
      |(n : ℝ) ^ ((Fintype.card ι : ℝ) / 2 + 1) * (F (n, 0) - F (n, y)) -
        amplitude f w κ * ((∑ i, (y i : ℝ) ^ 2) / (2 * (κ / meanHeight f)))| ≤
      C * (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 / n := by
  obtain ⟨C, c, hC, hc, h⟩ := hf.exists_abs_sub_sub_gaussian_le hw hweven hF
  have hV := hf.variance_div_meanHeight_pos
  rw [hf.amplitude_eq]
  set V := κ / meanHeight f
  set A := (∑' v, w v) / meanHeight f / √(2 * Real.pi * V) ^ Fintype.card ι
  set D := ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * √(Real.pi / c) ^ Fintype.card ι
  have hD : 0 < D := by positivity
  refine ⟨D * C + |A| / (4 * V ^ 2), by positivity, fun n hn y => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := abs_sqrt_pow_mul_sub_le hV hn' (h n hn y)
  have hY : 0 ≤ ∑ i, (y i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hYT := sq_norm_le_transverse y
  rw [Real.rpow_add_one hn'.ne', rpow_card_div_two hn'.le]
  set Y := ∑ i, (y i : ℝ) ^ 2
  -- `1 - e ^ (-x)` against `x = |y| ^ 2 / (2 V n)`
  set x := Y / (4 * (V / 2 * n)) with hx
  have h2 := abs_one_sub_exp_neg_sub_le (by positivity : 0 ≤ x)
  have hxY : Y / (2 * V) = n * x := by
    rw [hx]
    field_simp
    norm_num
  calc _ = |n * (√(n : ℝ) ^ Fintype.card ι * (F (n, 0) - F (n, y)) - A * (1 - Real.exp (-x))) +
        A * (n * (1 - Real.exp (-x) - x))| := by
        rw [hxY]
        congr 1
        ring
    _ ≤ n * (D * (C * Y / n ^ 2)) + |A| * (n * x ^ 2) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hn']
          gcongr
        · rw [abs_mul, abs_mul, abs_of_pos hn']
          gcongr
    _ = (D * C * Y + |A| / (4 * V ^ 2) * Y ^ 2) / n := by
        rw [hx]
        field_simp
        ring
    _ ≤ (D * C * (1 + Y) ^ 2 + |A| / (4 * V ^ 2) * (1 + Y) ^ 2) / n := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
    _ = _ := by ring

end IsRenewalKernel

end Percolation.Renewal
