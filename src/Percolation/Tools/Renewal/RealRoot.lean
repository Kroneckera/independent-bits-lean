/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.GeneratingFunction

/-!
# The real root of a renewal equation at small frequencies

Outline: `GUIDE.md` §1.15.

For an even kernel the generating function `f̂ (x, θ)` is real for real `x`. So for small `θ` the
equation `f̂ (ρ, θ) = 1` has a root `ρ ≥ 1` close to `1` by the intermediate value theorem, and
`log ρ = κ / (2 μ) |θ| ^ 2 + O(|θ| ^ 4)`, where `μ` is the mean height and `κ` the variance of
the displacement in one direction.

* `Percolation.Renewal.meanHeight`: the mean height `μ = ∑ n f (n, y)`.
* `Percolation.Renewal.IsRenewalKernel.exists_root`: the root and its expansion.
-/

@[expose] public section

open Finset

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- The mean height `∑ n f (n, y)` of a kernel. -/
noncomputable def meanHeight (f : ℕ × (ι → ℤ) → ℝ) : ℝ := ∑' v, (v.1 : ℝ) * f v

/-- Second-order expansion of `ρ ^ n` at `ρ = 1`. -/
private theorem pow_sub_one_sub_le {ρ s : ℝ} (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) (n : ℕ) :
    ρ ^ n - 1 - n * (ρ - 1) ≤ (n : ℝ) ^ 2 * s ^ n * (ρ - 1) ^ 2 :=
  calc ρ ^ n - 1 - n * (ρ - 1) ≤ n * (ρ - 1) * (ρ ^ n - 1) := by
        linarith [pow_sub_one_le hρ le_rfl n]
    _ ≤ n * (ρ - 1) * (n * (ρ - 1) * s ^ n) := mul_le_mul_of_nonneg_left
        (pow_sub_one_le hρ hρs n) (mul_nonneg n.cast_nonneg (sub_nonneg.2 hρ))
    _ = _ := by ring

/-- Fourth-order expansion of the cosine of a phase. -/
private theorem abs_cos_phase_sub_le (θ : ι → ℝ) (y : ι → ℤ) :
    |Real.cos (phase θ y) - 1 + phase θ y ^ 2 / 2| ≤
      (∑ i, θ i ^ 2) ^ 2 * (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 := by
  have hy : 0 ≤ ∑ i, (y i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : 0 ≤ phase θ y ^ 4 := by positivity
  rw [abs_of_nonneg (by linarith [Real.one_sub_sq_div_two_le_cos (x := phase θ y)])]
  calc Real.cos (phase θ y) - 1 + phase θ y ^ 2 / 2 ≤ phase θ y ^ 4 := by
        linarith [Real.cos_le_one_sub_sq_div_two_add_pow_four (phase θ y)]
    _ = (phase θ y ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, θ i ^ 2) * ∑ i, (y i : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (sq_phase_le θ y) 2
    _ = (∑ i, θ i ^ 2) ^ 2 * (∑ i, (y i : ℝ) ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one

/-- `|log ρ - (ρ - 1)| ≤ (ρ - 1) ^ 2` for `ρ ≥ 1`. -/
private theorem abs_log_sub_le {ρ : ℝ} (hρ : 1 ≤ ρ) : |Real.log ρ - (ρ - 1)| ≤ (ρ - 1) ^ 2 := by
  have hpos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_sub_one_of_pos hpos)), neg_sub]
  calc ρ - 1 - Real.log ρ ≤ ρ - 1 - (1 - ρ⁻¹) :=
        sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hpos) _
    _ = (ρ - 1) ^ 2 / ρ := by field_simp
    _ ≤ _ := div_le_self (sq_nonneg _) hρ

/-- Second-order expansion of the summand `x ^ n cos (θ · y)` of the transform at real height
variable. -/
private theorem abs_pow_mul_cos_sub_le {r s K x : ℝ} (hr : 1 ≤ r) (hK : 0 < K)
    (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n) (hx : 1 ≤ x) (hxs : x ≤ s) (θ : ι → ℝ)
    (v : ℕ × (ι → ℤ)) :
    |x ^ v.1 * Real.cos (phase θ v.2) - (1 + v.1 * (x - 1) - phase θ v.2 ^ 2 / 2)| ≤
      (K + 1) * ((∑ i, θ i ^ 2) + (x - 1)) ^ 2 * momentWeight r v := by
  have hq : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ x - 1 := sub_nonneg.2 hx
  have hT := one_le_transverse v.2
  have hrn : 1 ≤ r ^ v.1 := one_le_pow₀ hr
  have h1 : |x ^ v.1 - 1 - v.1 * (x - 1)| ≤ K * r ^ v.1 * (x - 1) ^ 2 := by
    rw [abs_of_nonneg (by linarith [one_add_mul_sub_le_pow (a := x) (by linarith) v.1])]
    exact (pow_sub_one_sub_le hx hxs v.1).trans
      (mul_le_mul_of_nonneg_right (hle v.1) (sq_nonneg _))
  have h2 := abs_cos_phase_sub_le θ v.2
  have h3 : |(x ^ v.1 - 1) * (Real.cos (phase θ v.2) - 1)| ≤ K * r ^ v.1 * (x - 1) *
      ((∑ i, θ i ^ 2) * (1 + ∑ i, (v.2 i : ℝ) ^ 2) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (one_le_pow₀ hx))]
    exact mul_le_mul (pow_sub_one_le_of_sq_mul_pow_le hle hx hxs v.1)
      (abs_cos_phase_sub_one_le θ v.2) (abs_nonneg _) (by positivity)
  rw [momentWeight]
  set T : ℝ := (1 + ∑ i, (v.2 i : ℝ) ^ 2) ^ 2
  set q := ∑ i, θ i ^ 2
  set c := Real.cos (phase θ v.2)
  calc |x ^ v.1 * c - (1 + v.1 * (x - 1) - phase θ v.2 ^ 2 / 2)|
      = |(x ^ v.1 - 1 - v.1 * (x - 1)) + (c - 1 + phase θ v.2 ^ 2 / 2) +
          (x ^ v.1 - 1) * (c - 1)| := by
        congr 1
        ring
    _ ≤ K * r ^ v.1 * (x - 1) ^ 2 + q ^ 2 * T + K * r ^ v.1 * (x - 1) * (q * T) :=
        (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
    _ ≤ K * r ^ v.1 * (x - 1) ^ 2 * T + r ^ v.1 * (q ^ 2 * T) +
          K * r ^ v.1 * (x - 1) * (q * T) :=
        add_le_add_left (add_le_add (le_mul_of_one_le_right (by positivity) hT)
          (le_mul_of_one_le_left (by positivity) hrn)) _
    _ ≤ (K + 1) * (q + (x - 1)) ^ 2 * (r ^ v.1 * T) := by
        have h : 0 ≤ (K * q ^ 2 + K * q * (x - 1) + 2 * q * (x - 1) + (x - 1) ^ 2) *
          (r ^ v.1 * T) := by positivity
        linarith

namespace IsRenewalKernel

variable {f : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

/-- The mean height converges and is at least one. -/
theorem summable_height_mul (hf : IsRenewalKernel f r κ) :
    Summable fun v => (v.1 : ℝ) * f v := by
  obtain ⟨K, hK, hle⟩ := exists_sq_mul_pow_le zero_le_one hf.one_lt
  refine (hf.summable_moment.mul_left K).of_nonneg_of_le
    (fun v => mul_nonneg v.1.cast_nonneg (hf.nonneg v)) fun v => ?_
  rw [Real.norm_of_nonneg (hf.nonneg v), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg v)
  have h1 := hle v.1
  rw [one_pow, mul_one] at h1
  have h2 : (v.1 : ℝ) ≤ (v.1 : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero v.1
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left (pow_le_momentWeight hf.r_nonneg v) hK.le))

theorem one_le_meanHeight (hf : IsRenewalKernel f r κ) : 1 ≤ meanHeight f := by
  rw [← hf.hasSum_one.tsum_eq]
  refine hf.hasSum_one.summable.tsum_le_tsum (fun ⟨n, y⟩ => ?_) hf.summable_height_mul
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hf.height_zero y]
  · exact le_mul_of_one_le_left (hf.nonneg _) (by exact_mod_cast hn)

/-- The mean height is positive. -/
theorem meanHeight_pos (hf : IsRenewalKernel f r κ) : 0 < meanHeight f :=
  zero_lt_one.trans_le hf.one_le_meanHeight

/-- The terms of the transform at real height variable are dominated by the moments. -/
private theorem norm_mul_pow_mul_cos_le (hr : 0 ≤ r) {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r)
    (θ : ι → ℝ) (v : ℕ × (ι → ℤ)) :
    ‖f v * (x ^ v.1 * Real.cos (phase θ v.2))‖ ≤ momentWeight r v * ‖f v‖ := by
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hx, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc x ^ v.1 * ‖Real.cos (phase θ v.2)‖ ≤ r ^ v.1 * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ ≤ momentWeight r v := (mul_one _).trans_le (pow_le_momentWeight hr v)

private theorem summable_pow_mul_cos (hf : IsRenewalKernel f r κ) {x : ℝ} (hx : 0 ≤ x)
    (hxr : x ≤ r) (θ : ι → ℝ) :
    Summable fun v => f v * (x ^ v.1 * Real.cos (phase θ v.2)) :=
  .of_norm (hf.summable_moment.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_mul_pow_mul_cos_le hf.r_nonneg hx hxr θ))

/-- The transform is real at a real height variable. -/
theorem pair_ofReal_pow (hf : IsRenewalKernel f r κ) {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r)
    (θ : ι → ℝ) : pair f (fun n => (x : ℂ) ^ n) θ =
      ((∑' v, f v * (x ^ v.1 * Real.cos (phase θ v.2)) : ℝ) : ℂ) := by
  rw [pair_pow_eq_tsum_cos hf.r_nonneg hf.summable_moment hf.even
    (by rwa [Complex.norm_of_nonneg hx]) θ, Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  push_cast
  rfl

/-- A lower bound for the transform at real height variable. -/
private theorem one_add_sub_le_tsum (hf : IsRenewalKernel f r κ) {x : ℝ} (hx : 1 ≤ x)
    (hxr : x ≤ r) (θ : ι → ℝ) :
    1 + meanHeight f * (x - 1) - (∑' v, momentWeight r v * ‖f v‖) * ∑ i, θ i ^ 2 ≤
      ∑' v, f v * (x ^ v.1 * Real.cos (phase θ v.2)) := by
  have hq : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h0 : 0 ≤ x := by linarith
  have hs := ((hf.hasSum_one.add (hf.summable_height_mul.hasSum.mul_right (x - 1))).sub
    (hf.summable_moment.hasSum.mul_right (∑ i, θ i ^ 2)))
  rw [meanHeight, ← hs.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun v => ?_) (hf.summable_pow_mul_cos h0 hxr θ)
  have h1 := one_add_mul_sub_le_pow (a := x) (by linarith) v.1
  have h2 := abs_cos_phase_sub_one_le θ v.2
  have h3 : x ^ v.1 * |Real.cos (phase θ v.2) - 1| ≤ momentWeight r v * ∑ i, θ i ^ 2 := by
    calc _ ≤ r ^ v.1 * ((∑ i, θ i ^ 2) * (1 + ∑ i, (v.2 i : ℝ) ^ 2) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ h0 hxr _) h2 (abs_nonneg _) (pow_nonneg hf.r_nonneg _)
      _ = _ := by rw [momentWeight]; ring
  have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.cos (phase θ v.2) - 1))
    (pow_nonneg h0 v.1)
  rw [Real.norm_of_nonneg (hf.nonneg v)]
  have h5 : 1 + v.1 * (x - 1) - momentWeight r v * ∑ i, θ i ^ 2 ≤
      x ^ v.1 * Real.cos (phase θ v.2) := by
    linarith
  calc _ = f v * (1 + v.1 * (x - 1) - momentWeight r v * ∑ i, θ i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (hf.nonneg v)

/-- The second-order expansion of the transform at real height variable. -/
private theorem abs_tsum_sub_le (hf : IsRenewalKernel f r κ) {s K : ℝ} (hsr : s < r)
    (hK : 0 < K) (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n) {x : ℝ} (hx : 1 ≤ x)
    (hxs : x ≤ s) (θ : ι → ℝ) :
    |∑' v, f v * (x ^ v.1 * Real.cos (phase θ v.2)) -
      (1 + meanHeight f * (x - 1) - κ * (∑ i, θ i ^ 2) / 2)| ≤
      (K + 1) * ((∑ i, θ i ^ 2) + (x - 1)) ^ 2 * ∑' v, momentWeight r v * ‖f v‖ := by
  have hs := (hf.hasSum_one.add (hf.summable_height_mul.hasSum.mul_right (x - 1))).sub
    ((hf.hasSum_sq_phase θ).div_const 2)
  have hd := (hf.summable_pow_mul_cos (zero_le_one.trans hx) (hxs.trans hsr.le) θ).hasSum.sub hs
  rw [meanHeight, ← hd.tsum_eq, ← tsum_mul_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded ((hf.summable_moment.mul_left _).hasSum) fun v => ?_
  rw [show f v * (x ^ v.1 * Real.cos (phase θ v.2)) -
      (f v + v.1 * f v * (x - 1) - f v * phase θ v.2 ^ 2 / 2) = f v *
        (x ^ v.1 * Real.cos (phase θ v.2) - (1 + v.1 * (x - 1) - phase θ v.2 ^ 2 / 2)) by ring,
    norm_mul, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_pow_mul_cos_sub_le hf.one_lt.le hK hle hx hxs θ v)
    (norm_nonneg _)

private theorem one_le_tsum_moment (hf : IsRenewalKernel f r κ) :
    1 ≤ ∑' v, momentWeight r v * ‖f v‖ := by
  rw [← hf.hasSum_one.tsum_eq]
  refine hf.hasSum_one.summable.tsum_le_tsum (fun v => ?_) hf.summable_moment
  rw [Real.norm_of_nonneg (hf.nonneg v)]
  exact le_mul_of_one_le_left (hf.nonneg v)
    ((one_le_pow₀ hf.one_lt.le).trans (pow_le_momentWeight hf.r_nonneg v))

/-- The intermediate value theorem for the transform at real height variable: it takes the value
one between `1` and `1 + M |θ| ^ 2`, where `M` is the moment of the kernel. -/
private theorem exists_tsum_pow_mul_cos_eq_one (hf : IsRenewalKernel f r κ) {θ : ι → ℝ}
    (h : 1 + (∑' v, momentWeight r v * ‖f v‖) * ∑ i, θ i ^ 2 ≤ r) :
    ∃ ρ ∈ Set.Icc 1 (1 + (∑' v, momentWeight r v * ‖f v‖) * ∑ i, θ i ^ 2),
      ∑' v, f v * (ρ ^ v.1 * Real.cos (phase θ v.2)) = 1 := by
  set M := ∑' v, momentWeight r v * ‖f v‖
  set q := ∑ i, θ i ^ 2
  have hMq : 0 ≤ M * q := mul_nonneg (zero_le_one.trans hf.one_le_tsum_moment)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hone : 1 ≤ 1 + M * q := le_add_of_nonneg_right hMq
  refine intermediate_value_Icc hone (f := fun x => ∑' v, f v * (x ^ v.1 * Real.cos (phase θ v.2)))
    (continuousOn_tsum (fun v => by fun_prop) hf.summable_moment fun v x hx =>
      norm_mul_pow_mul_cos_le hf.r_nonneg (zero_le_one.trans hx.1) (hx.2.trans h) θ v) ⟨?_, ?_⟩
  · refine ((hf.summable_pow_mul_cos zero_le_one hf.one_lt.le θ).tsum_le_tsum (fun v => ?_)
      hf.hasSum_one.summable).trans hf.hasSum_one.tsum_eq.le
    rw [one_pow, one_mul]
    exact mul_le_of_le_one_right (hf.nonneg v) (Real.cos_le_one _)
  · refine le_trans ?_ (hf.one_add_sub_le_tsum hone h θ)
    rw [add_sub_cancel_left]
    linarith [le_mul_of_one_le_left hMq hf.one_le_meanHeight]

/-- The logarithm of a root `ρ` with `ρ - 1 = O(|θ| ^ 2)`. -/
private theorem abs_log_root_sub_le (hf : IsRenewalKernel f r κ) {s K M : ℝ} (hsr : s < r)
    (hK : 0 < K) (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n)
    (hM : ∑' v, momentWeight r v * ‖f v‖ = M) {ρ : ℝ} (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) {θ : ι → ℝ}
    (hρM : ρ - 1 ≤ M * ∑ i, θ i ^ 2)
    (hroot : ∑' v, f v * (ρ ^ v.1 * Real.cos (phase θ v.2)) = 1) :
    |Real.log ρ - κ / meanHeight f * (∑ i, θ i ^ 2) / 2| ≤
      (M ^ 2 + (K + 1) * (1 + M) ^ 2 * M) * (∑ i, θ i ^ 2) ^ 2 := by
  have hq : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ρ - 1 := sub_nonneg.2 hρ
  have hM0 : 0 ≤ M := hM ▸ zero_le_one.trans hf.one_le_tsum_moment
  have hμ := hf.one_le_meanHeight
  have hμ0 := hf.meanHeight_pos
  have hexp := hf.abs_tsum_sub_le hsr hK hle hρ hρs θ
  rw [hroot, hM] at hexp
  set q := ∑ i, θ i ^ 2
  set μ := meanHeight f
  have h1 : |(ρ - 1) - κ / μ * q / 2| ≤ (K + 1) * (1 + M) ^ 2 * M * q ^ 2 :=
    calc |(ρ - 1) - κ / μ * q / 2| = |1 - (1 + μ * (ρ - 1) - κ * q / 2)| / μ := by
          rw [← abs_of_pos hμ0, ← abs_div, abs_of_pos hμ0, ← abs_neg]
          congr 1
          field_simp
          ring
      _ ≤ (K + 1) * (q + (ρ - 1)) ^ 2 * M := (div_le_self (abs_nonneg _) hμ).trans hexp
      _ ≤ (K + 1) * (q + M * q) ^ 2 * M := by gcongr
      _ = _ := by ring
  have h2 : |Real.log ρ - (ρ - 1)| ≤ M ^ 2 * q ^ 2 :=
    calc |Real.log ρ - (ρ - 1)| ≤ (ρ - 1) ^ 2 := abs_log_sub_le hρ
      _ ≤ (M * q) ^ 2 := pow_le_pow_left₀ ht hρM 2
      _ = _ := mul_pow _ _ _
  rw [add_mul]
  exact (abs_sub_le _ (ρ - 1) _).trans (add_le_add h2 h1)

/-- **The real root.** For small frequencies `θ` there is `ρ ≥ 1` with `f̂ (ρ, θ) = 1`, and
`log ρ = κ / (2 μ) |θ| ^ 2 + O(|θ| ^ 4)`. -/
theorem exists_root (hf : IsRenewalKernel f r κ) {s : ℝ} (hs : 1 < s) (hsr : s < r) :
    ∃ δ L, 0 < δ ∧ 0 < L ∧ ∀ θ : ι → ℝ, ∑ i, θ i ^ 2 ≤ δ → ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ ≤ s ∧
      ρ - 1 ≤ L * ∑ i, θ i ^ 2 ∧ pair f (fun n => (ρ : ℂ) ^ n) θ = 1 ∧
      |Real.log ρ - κ / meanHeight f * (∑ i, θ i ^ 2) / 2| ≤ L * (∑ i, θ i ^ 2) ^ 2 := by
  obtain ⟨K, hK, hle⟩ := exists_sq_mul_pow_le (by linarith : 0 ≤ s) hsr
  set M := ∑' v, momentWeight r v * ‖f v‖ with hMdef
  have hM0 : 0 < M := zero_lt_one.trans_le hf.one_le_tsum_moment
  refine ⟨(s - 1) / M, M ^ 2 + (K + 1) * (1 + M) ^ 2 * M + M, div_pos (sub_pos.2 hs) hM0,
    by positivity, fun θ hθ => ?_⟩
  have hq : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [le_div_iff₀' hM0] at hθ
  obtain ⟨ρ, ⟨hρ1, hρM⟩, hroot⟩ := hf.exists_tsum_pow_mul_cos_eq_one (θ := θ) (by linarith)
  have hρs : ρ ≤ s := by linarith
  have hρM' : ρ - 1 ≤ M * ∑ i, θ i ^ 2 := sub_le_iff_le_add'.2 hρM
  refine ⟨ρ, hρ1, hρs, hρM'.trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hq
  · rw [hf.pair_ofReal_pow (by linarith) (hρs.trans hsr.le) θ, hroot, Complex.ofReal_one]
  · exact (hf.abs_log_root_sub_le hsr hK hle hMdef.symm hρ1 hρs hρM' hroot).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM0.le) (sq_nonneg _))

end IsRenewalKernel

end Percolation.Renewal
