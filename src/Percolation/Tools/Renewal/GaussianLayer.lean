/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.Frequency

/-!
# The layers of a renewal sequence are almost Gaussian

Outline: `GUIDE.md` §1.15.

Let `F = w + f ⋆ᵣ₊ F` with `f` a renewal kernel of mean height `μ` and displacement variance `κ`,
and put `W = ∑ w`, `V = κ / μ`. The estimates at large and at small frequencies combine into one
bound for all frequencies.

* `Percolation.Renewal.IsRenewalKernel.variance_pos`: `0 < κ`.
* `Percolation.Renewal.IsRenewalKernel.exists_norm_layer_sub_gaussian_le`:
  `‖1_{[-π, π] ^ ι} (θ) layer F n θ - W / μ e ^ (-n V |θ| ^ 2 / 2)‖ ≤ C / n e ^ (-c n |θ| ^ 2)`
  for all `θ` and all `n ≥ 1`.
* `Percolation.Renewal.IsRenewalKernel.layer_neg`: for an even `w` the layers of `F` are even in
  the frequency.
-/

@[expose] public section

open DiscreteConvolution Finset Metric

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- `s e ^ (-a s) ≤ (2 / a) e ^ (-a s / 2)`. -/
theorem mul_exp_neg_le {a : ℝ} (ha : 0 < a) (s : ℝ) :
    s * Real.exp (-(a * s)) ≤ 2 / a * Real.exp (-(a / 2 * s)) := by
  have h : s ≤ 2 / a * Real.exp (a / 2 * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a / 2 * s)]
  calc s * Real.exp (-(a * s)) ≤ 2 / a * Real.exp (a / 2 * s) * Real.exp (-(a * s)) := by gcongr
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- `s ^ 2 e ^ (-a s) ≤ (16 / a ^ 2) e ^ (-a s / 2)` for `s ≥ 0`. -/
private theorem sq_mul_exp_neg_le {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 * Real.exp (-(a * s)) ≤ 16 / a ^ 2 * Real.exp (-(a / 2 * s)) := by
  have hsq : ∀ b : ℝ, Real.exp (-(b * s)) = Real.exp (-(b / 2 * s)) ^ 2 := fun b => by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  calc s ^ 2 * Real.exp (-(a * s)) = (s * Real.exp (-(a / 2 * s))) ^ 2 := by rw [hsq a, mul_pow]
    _ ≤ (2 / (a / 2) * Real.exp (-(a / 2 / 2 * s))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_exp_neg_le (half_pos ha) s) 2
    _ = _ := by
        rw [mul_pow, ← hsq (a / 2)]
        congr 1
        field_simp
        norm_num

/-- A geometric factor absorbs `1 / n` and a Gaussian factor on a bounded range. -/
private theorem exists_inv_pow_le {R Q : ℝ} (hR : 1 < R) (hQ : 0 < Q) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ q ≤ Q,
      R⁻¹ ^ n ≤ C / n * Real.exp (-(c * (n * q))) := by
  have hl : 0 < Real.log R := Real.log_pos hR
  refine ⟨2 / Real.log R, Real.log R / 2 / Q, by positivity, by positivity, fun n hn q hq => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : Real.log R / 2 / Q * (n * q) ≤ Real.log R / 2 * n :=
    calc Real.log R / 2 / Q * (n * q) ≤ Real.log R / 2 / Q * (n * Q) := by gcongr
      _ = _ := by field_simp
  calc R⁻¹ ^ n = n * Real.exp (-(Real.log R * n)) / n := by
        rw [mul_div_cancel_left₀ _ hn'.ne', mul_comm, Real.exp_neg, Real.exp_natCast_mul,
          Real.exp_log (by linarith), inv_pow]
    _ ≤ 2 / Real.log R * Real.exp (-(Real.log R / 2 * n)) / n :=
        div_le_div_of_nonneg_right (mul_exp_neg_le hl n) hn'.le
    _ ≤ 2 / Real.log R * Real.exp (-(Real.log R / 2 / Q * (n * q))) / n := by gcongr
    _ = _ := mul_div_right_comm _ _ _

/-- `|e ^ (-x) - e ^ (-y)| ≤ |x - y| e ^ (-m)` for `m ≤ x, y`. -/
private theorem abs_exp_neg_sub_exp_neg_le {x y m : ℝ} (hx : m ≤ x) (hy : m ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| * Real.exp (-m) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have h : Real.exp (-y) = Real.exp (-(y - x)) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hxy))), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hxy)]
  calc Real.exp (-x) - Real.exp (-y) = (1 - Real.exp (-(y - x))) * Real.exp (-x) := by
        rw [h]
        ring
    _ ≤ (y - x) * Real.exp (-m) := mul_le_mul (by linarith [Real.one_sub_le_exp_neg (y - x)])
        (Real.exp_le_exp.2 (neg_le_neg hx)) (Real.exp_pos _).le (sub_nonneg.2 hxy)

/-- Comparison of `a e ^ (-n ℓ)` with a Gaussian when `a` and `ℓ` are close to the amplitude and
to the quadratic form. -/
private theorem norm_mul_exp_sub_gaussian_le {a : ℂ} {A₀ ℓ V q C n : ℝ} (hn : 0 < n) (hV : 0 < V)
    (hq : 0 ≤ q) (hC : 0 ≤ C) (ha : ‖a - A₀‖ ≤ C * q) (hℓ : |ℓ - V * q / 2| ≤ C * q ^ 2)
    (hqV : C * q ≤ V / 4) :
    ‖a * Real.exp (-(n * ℓ)) - ((A₀ * Real.exp (-(V / 2 * (n * q))) : ℝ) : ℂ)‖ ≤
      (C * (2 / (V / 4)) + |A₀| * C * (16 / (V / 4) ^ 2)) / n *
        Real.exp (-(V / 4 / 2 * (n * q))) := by
  have hV4 : 0 < V / 4 := by positivity
  have hs : 0 ≤ n * q := by positivity
  have hℓ' : V / 4 * (n * q) ≤ n * ℓ := by
    have h : V / 4 * q ≤ ℓ := by
      linarith [(abs_le.1 hℓ).1, mul_le_mul_of_nonneg_right hqV hq]
    calc V / 4 * (n * q) = n * (V / 4 * q) := by ring
      _ ≤ n * ℓ := by gcongr
  have e1 : ‖(a - A₀) * Real.exp (-(n * ℓ))‖ ≤
      C / n * (2 / (V / 4) * Real.exp (-(V / 4 / 2 * (n * q)))) := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ C * q * Real.exp (-(V / 4 * (n * q))) := by gcongr
      _ = C / n * (n * q * Real.exp (-(V / 4 * (n * q)))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_exp_neg_le hV4 _) (by positivity)
  have e2 : ‖(A₀ : ℂ) * ((Real.exp (-(n * ℓ)) - Real.exp (-(V / 2 * (n * q))) : ℝ) : ℂ)‖ ≤
      |A₀| * (C / n * (16 / (V / 4) ^ 2 * Real.exp (-(V / 4 / 2 * (n * q))))) := by
    have h : |n * ℓ - V / 2 * (n * q)| ≤ C / n * (n * q) ^ 2 :=
      calc |n * ℓ - V / 2 * (n * q)| = n * |ℓ - V * q / 2| := by
            rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
            congr 1
            ring
        _ ≤ n * (C * q ^ 2) := by gcongr
        _ = _ := by field_simp
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc _ ≤ |n * ℓ - V / 2 * (n * q)| * Real.exp (-(V / 4 * (n * q))) :=
          abs_exp_neg_sub_exp_neg_le hℓ' (by gcongr; norm_num)
      _ ≤ C / n * (n * q) ^ 2 * Real.exp (-(V / 4 * (n * q))) := by gcongr
      _ = C / n * ((n * q) ^ 2 * Real.exp (-(V / 4 * (n * q)))) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le hV4 hs) (by positivity)
  calc _ = ‖(a - A₀) * Real.exp (-(n * ℓ)) +
        (A₀ : ℂ) * ((Real.exp (-(n * ℓ)) - Real.exp (-(V / 2 * (n * q))) : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2)
    _ = _ := by ring

/-- The Gaussian at frequencies which are not small. -/
private theorem exp_neg_le_div_mul_exp_neg {V q δ n : ℝ} (hn : 0 < n) (hV : 0 < V) (hδ : 0 < δ)
    (hq : δ ≤ q) :
    Real.exp (-(V * (n * q))) ≤ 2 / V / δ / n * Real.exp (-(V / 2 * (n * q))) := by
  have hq0 : 0 < q := hδ.trans_le hq
  calc Real.exp (-(V * (n * q))) = n * q * Real.exp (-(V * (n * q))) / (n * q) := by field_simp
    _ ≤ 2 / V * Real.exp (-(V / 2 * (n * q))) / (n * δ) :=
        div_le_div₀ (by positivity) (mul_exp_neg_le hV _) (by positivity)
          (mul_le_mul_of_nonneg_left hq hn.le)
    _ = _ := by field_simp

namespace IsRenewalKernel

variable {f w F : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

/-- The displacement of a renewal kernel has positive variance. -/
theorem variance_pos [Nonempty ι] (hf : IsRenewalKernel f r κ) : 0 < κ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hphase : ∀ y : ι → ℤ, phase (Pi.single i 1) y = y i := fun y => by
    simp [phase, Pi.single_apply]
  have hsum := hf.hasSum_sq_phase (Pi.single i 1)
  have hone : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [hone, mul_one] at hsum
  simp only [hphase] at hsum
  have hnn : ∀ v : ℕ × (ι → ℤ), 0 ≤ f v * (v.2 i : ℝ) ^ 2 := fun v =>
    mul_nonneg (hf.nonneg v) (sq_nonneg _)
  refine lt_of_le_of_ne (hsum.nonneg hnn) fun h0 => ?_
  rw [← h0] at hsum
  have hzero := (hasSum_zero_iff_of_nonneg hnn).1 hsum
  -- the support would lie in the kernel of a coordinate
  let π : ℤ × (ι → ℤ) →+ ℤ := (Pi.evalAddMonoidHom (fun _ : ι => ℤ) i).comp (AddMonoidHom.snd _ _)
  have hle : AddSubgroup.closure
      ((fun v : ℕ × (ι → ℤ) => ((v.1 : ℤ), v.2)) '' Function.support f) ≤ π.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    have := congrFun hzero v
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hv
    · have : v.2 i = 0 := by exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 h
      exact this
  rw [hf.closure_support] at hle
  have h1 : ((0, Pi.single i 1) : ℤ × (ι → ℤ)) ∈ π.ker := hle (AddSubgroup.mem_top _)
  have h2 : (Pi.single i (1 : ℤ) : ι → ℤ) i = 0 := h1
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

/-- The displacement of a renewal kernel has positive variance per unit height. -/
theorem variance_div_meanHeight_pos [Nonempty ι] (hf : IsRenewalKernel f r κ) :
    0 < κ / meanHeight f :=
  div_pos hf.variance_pos hf.meanHeight_pos

/-- The layers are almost Gaussian at small frequencies. -/
private theorem exists_norm_layer_sub_gaussian_le_of_small [Nonempty ι]
    (hf : IsRenewalKernel f r κ) (hw : Summable fun v => momentWeight r v * ‖w v‖)
    (hweven : ∀ n y, w (n, -y) = w (n, y)) (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ δ C c, 0 < δ ∧ 0 ≤ C ∧ 0 < c ∧ ∀ θ : ι → ℝ, ∑ i, θ i ^ 2 ≤ δ → ∀ n : ℕ, 0 < n →
      ‖layer F n θ - ((∑' v, w v) / meanHeight f *
          Real.exp (-(κ / meanHeight f / 2 * (n * ∑ i, θ i ^ 2))) : ℝ)‖ ≤
        C / n * Real.exp (-(c * (n * ∑ i, θ i ^ 2))) := by
  have hV := hf.variance_div_meanHeight_pos
  set V := κ / meanHeight f
  set A₀ := (∑' v, w v) / meanHeight f
  obtain ⟨δ₁, C₁, R, hδ₁, hC₁, hR, hnear⟩ := hf.exists_norm_layer_sub_exp_le hw hweven hF
  obtain ⟨δ₂, hδ₂, hCδ⟩ := exists_pos_mul_lt (by positivity : 0 < V / 4) C₁
  obtain ⟨C₂, c, hC₂, hc, hgeo⟩ := exists_inv_pow_le hR (lt_min hδ₁ hδ₂)
  set C₃ := C₁ * (2 / (V / 4)) + |A₀| * C₁ * (16 / (V / 4) ^ 2)
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨min δ₁ δ₂, C₁ * C₂ + C₃, min c (V / 4 / 2), by positivity, by positivity, by positivity,
    fun θ hθ n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨a, ℓ, ha, hℓ, hlay⟩ := hnear θ (hθ.trans (min_le_left _ _))
  have hqV : C₁ * ∑ i, θ i ^ 2 ≤ V / 4 :=
    (mul_le_mul_of_nonneg_left (hθ.trans (min_le_right _ _)) hC₁).trans hCδ.le
  have hgauss := norm_mul_exp_sub_gaussian_le hn' hV hq0 hC₁ ha hℓ hqV
  set q := ∑ i, θ i ^ 2
  calc _ ≤ ‖layer F n θ - a * Real.exp (-(n * ℓ))‖ +
        ‖a * Real.exp (-(n * ℓ)) - ((A₀ * Real.exp (-(V / 2 * (n * q))) : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁ * (C₂ / n * Real.exp (-(c * (n * q)))) +
          C₃ / n * Real.exp (-(V / 4 / 2 * (n * q))) :=
        add_le_add ((hlay n).trans (mul_le_mul_of_nonneg_left (hgeo n hn q hθ) hC₁)) hgauss
    _ ≤ C₁ * (C₂ / n * Real.exp (-(min c (V / 4 / 2) * (n * q)))) +
          C₃ / n * Real.exp (-(min c (V / 4 / 2) * (n * q))) := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
    _ = _ := by ring

/-- The layers at the frequencies in the cube which are not small. -/
private theorem exists_norm_layer_le_of_large [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ θ : ι → ℝ, (∀ i, |θ i| ≤ Real.pi) →
      δ ≤ ∑ i, θ i ^ 2 → ∀ n : ℕ, 0 < n →
        ‖layer F n θ‖ ≤ C / n * Real.exp (-(c * (n * ∑ i, θ i ^ 2))) := by
  obtain ⟨C₁, R, hC₁, hR, hfar⟩ := hf.exists_norm_layer_le hw hF hδ
  obtain ⟨C₂, c, hC₂, hc, hgeo⟩ := exists_inv_pow_le hR
    (by positivity : 0 < Fintype.card ι * Real.pi ^ 2)
  refine ⟨C₁ * C₂, c, by positivity, hc, fun θ hθ hδθ n hn => ?_⟩
  have hq : ∑ i, θ i ^ 2 ≤ Fintype.card ι * Real.pi ^ 2 := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => sq_le_sq.2 ((hθ i).trans (le_abs_self _))
  refine (hfar θ hθ hδθ n).trans ((mul_le_mul_of_nonneg_left (hgeo n hn _ hq) hC₁).trans_eq ?_)
  ring

private theorem sq_pi_le_of_notMem_cube {θ : ι → ℝ}
    (hθ : θ ∉ Set.Icc (fun _ : ι => -Real.pi) fun _ => Real.pi) : Real.pi ^ 2 ≤ ∑ i, θ i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, Real.pi < |θ i| := by
    by_contra! h
    exact hθ ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  calc Real.pi ^ 2 ≤ θ i ^ 2 := by
        rw [← sq_abs (θ i)]
        exact pow_le_pow_left₀ Real.pi_pos.le hi.le 2
    _ ≤ _ := single_le_sum (f := fun i => θ i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)

/-- **The layers are almost Gaussian**, uniformly over all frequencies. -/
theorem exists_norm_layer_sub_gaussian_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ (θ : ι → ℝ) (n : ℕ), 0 < n →
      ‖Set.indicator (Set.Icc (fun _ => -Real.pi) fun _ => Real.pi) (layer F n) θ -
        ((∑' v, w v) / meanHeight f *
          Real.exp (-(κ / meanHeight f / 2 * (n * ∑ i, θ i ^ 2))) : ℝ)‖ ≤
      C / n * Real.exp (-(c * (n * ∑ i, θ i ^ 2))) := by
  obtain ⟨δ₁, C₁, c₁, hδ₁, hC₁, hc₁, hsmall⟩ :=
    hf.exists_norm_layer_sub_gaussian_le_of_small hw hweven hF
  have hV := half_pos hf.variance_div_meanHeight_pos
  set V := κ / meanHeight f / 2
  set A₀ := (∑' v, w v) / meanHeight f
  set δ := min δ₁ (Real.pi ^ 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨C₂, c₂, hC₂, hc₂, hlarge⟩ := hf.exists_norm_layer_le_of_large hw hF hδ
  set C₃ := |A₀| * (2 / V / δ)
  have hC₃ : 0 ≤ C₃ := by positivity
  set c := min (min c₁ c₂) (V / 2)
  have hc : 0 < c := by positivity
  refine ⟨C₁ + C₂ + C₃ + 1, c, by positivity, hc, fun θ n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set q := ∑ i, θ i ^ 2 with hq
  -- every regime is bounded by the final Gaussian
  have hmono : ∀ {C' c' : ℝ}, C' ≤ C₁ + C₂ + C₃ + 1 → c ≤ c' → C' / n * Real.exp (-(c' * (n * q))) ≤
      (C₁ + C₂ + C₃ + 1) / n * Real.exp (-(c * (n * q))) := fun h h' => by gcongr
  have hgauss : δ ≤ q → ‖((A₀ * Real.exp (-(V * (n * q))) : ℝ) : ℂ)‖ ≤
      C₃ / n * Real.exp (-(c * (n * q))) := fun h => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    calc _ ≤ |A₀| * (2 / V / δ / n * Real.exp (-(V / 2 * (n * q)))) :=
          mul_le_mul_of_nonneg_left (exp_neg_le_div_mul_exp_neg hn' hV hδ h) (abs_nonneg _)
      _ = C₃ / n * Real.exp (-(V / 2 * (n * q))) := by ring
      _ ≤ _ := by
          gcongr
          exact min_le_right _ _
  by_cases hθ : θ ∈ Set.Icc (fun _ : ι => -Real.pi) fun _ => Real.pi
  · rw [Set.indicator_of_mem hθ]
    rcases le_total q δ with hqδ | hqδ
    · exact (hsmall θ (hqδ.trans (min_le_left _ _)) n hn).trans
        (hmono (by linarith) ((min_le_left _ _).trans (min_le_left _ _)))
    · have h := hlarge θ (fun i => abs_le.2 ⟨hθ.1 i, hθ.2 i⟩) hqδ n hn
      calc _ ≤ C₂ / n * Real.exp (-(c * (n * q))) + C₃ / n * Real.exp (-(c * (n * q))) := by
            refine (norm_sub_le _ _).trans (add_le_add (h.trans ?_) (hgauss hqδ))
            gcongr
            exact (min_le_left _ _).trans (min_le_right _ _)
        _ = (C₂ + C₃) / n * Real.exp (-(c * (n * q))) := by ring
        _ ≤ _ := hmono (by linarith) le_rfl
  · rw [Set.indicator_of_notMem hθ, zero_sub, norm_neg]
    exact (hgauss ((min_le_right _ _).trans (sq_pi_le_of_notMem_cube hθ))).trans
      (hmono (by linarith) le_rfl)

/-- If `f` and `w` are even, then so are the layers of the solution `F`. -/
theorem layer_neg (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) (n : ℕ) (θ : ι → ℝ) : layer F n (-θ) = layer F n θ := by
  have hneg : ∀ y, phase (-θ) y = -phase θ y := fun y => by simp [phase]
  have hpair : ∀ {g : ℕ × (ι → ℤ) → ℝ}, (Summable fun v => momentWeight r v * ‖g v‖) →
      (∀ n y, g (n, -y) = g (n, y)) → ∀ z : ℂ, ‖z‖ < 1 →
      pair g (fun n => z ^ n) (-θ) = pair g (fun n => z ^ n) θ := fun {g} hg hgeven z hz => by
    have hzr : ‖z‖ ≤ r := hz.le.trans hf.one_lt.le
    rw [pair_pow_eq_tsum_cos hf.r_nonneg hg hgeven hzr,
      pair_pow_eq_tsum_cos hf.r_nonneg hg hgeven hzr]
    exact tsum_congr fun v => by rw [hneg, Real.cos_neg]
  have h := norm_coeff_le_of_differentiableOn (v := fun n => layer F n (-θ) - layer F n θ)
    (G := fun _ => 0) (M := 0) one_pos (differentiableOn_const 0) (fun z _ => by simp)
    (fun z hz => by
      have h1 := hf.hasSum_layer hw hF (-θ) hz
      rw [hpair hw hweven z hz, hpair hf.summable_moment hf.even z hz] at h1
      simpa [sub_mul] using h1.sub (hf.hasSum_layer hw hF θ hz)) n
  rw [zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end IsRenewalKernel

end Percolation.Renewal
