/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.PowerSeries
public import Percolation.Tools.Renewal.RealRoot

/-!
# The layers of a renewal sequence away from and near frequency zero

Outline: `GUIDE.md` §1.15.

Let `F = w + f ⋆ᵣ₊ F` with `f` a renewal kernel, and let `layer F n` be the Fourier transform of
`F` at height `n`.

* `Percolation.Renewal.IsRenewalKernel.exists_norm_layer_le`: away from frequency zero the layers
  decay geometrically in `n`.
* `Percolation.Renewal.IsRenewalKernel.exists_norm_layer_sub_exp_le`: near frequency zero the
  layer is `a e ^ (-n ℓ)` up to a geometrically small error, with `a = W / μ + O(|θ| ^ 2)` and
  `ℓ = κ / (2 μ) |θ| ^ 2 + O(|θ| ^ 4)`.
-/

@[expose] public section

open DiscreteConvolution Finset Metric

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

section Profile

variable {g : ℕ × (ι → ℤ) → ℝ} {r : ℝ}

/-- The transform is jointly continuous. -/
theorem continuousOn_pair_pow (hr : 0 ≤ r) (hg : Summable fun v => momentWeight r v * ‖g v‖)
    (s : Set (ι → ℝ)) :
    ContinuousOn (fun p : ℂ × (ι → ℝ) => pair g (fun n => p.1 ^ n) p.2)
      (closedBall 0 r ×ˢ s) := by
  refine continuousOn_tsum (fun v => by fun_prop) hg fun v p hp => ?_
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_pow_mul_exp_phase_le hr (mem_closedBall_zero_iff.1 hp.1) p.2 v) (norm_nonneg _)

/-- The transform is holomorphic in the height variable. -/
theorem differentiableOn_pair_pow (hr : 0 ≤ r)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (θ : ι → ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => pair g (fun n => z ^ n) θ) (ball 0 r) := by
  refine Complex.differentiableOn_tsum_of_summable_norm hg (fun v => by fun_prop) isOpen_ball
    fun v z hz => ?_
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_pow_mul_exp_phase_le hr (mem_ball_zero_iff.1 hz).le θ v) (norm_nonneg _)

/-- The divided difference is holomorphic in the height variable. -/
theorem differentiableOn_pair_divProfile {s K ρ : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (hρ : 0 ≤ ρ) (hρs : ρ ≤ s) (θ : ι → ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => pair g (divProfile ρ z) θ) (ball 0 s) := by
  refine Complex.differentiableOn_tsum_of_summable_norm (hg.mul_left K)
    (fun v => by unfold divProfile; fun_prop) isOpen_ball fun v z hz => ?_
  rw [norm_mul, Complex.norm_real, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_profile_le hr hK (fun n =>
    (norm_divProfile_le hs hρ hρs (mem_ball_zero_iff.1 hz).le n).trans (hle n)) θ v)
    (norm_nonneg _)

/-- The divided difference of `z ^ n` at the double point `ρ` is the derivative. -/
theorem divProfile_self (ρ : ℝ) (n : ℕ) : divProfile ρ ρ n = n * (ρ : ℂ) ^ (n - 1) :=
  geom_sum₂_self (ρ : ℂ) n

/-- The divided difference of `z ^ n` at `1` is the derivative `n`. -/
theorem divProfile_one_one (n : ℕ) : divProfile 1 1 n = n := by
  simpa using divProfile_self 1 n

/-- The total mass is the transform at height variable one and frequency zero. -/
theorem pair_one_zero (g : ℕ × (ι → ℤ) → ℝ) :
    pair g (fun _ => (1 : ℂ)) 0 = ((∑' v, g v : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun v => by simp

/-- The divided difference at height variable one and frequency zero is the mean height. -/
theorem pair_divProfile_one_zero (g : ℕ × (ι → ℤ) → ℝ) :
    pair g (divProfile 1 1) 0 = (meanHeight g : ℂ) := by
  rw [meanHeight, Complex.ofReal_tsum]
  exact tsum_congr fun v => by simp [divProfile_one_one, mul_comm]

/-- `‖n ρ ^ (n - 1) - n‖ ≤ n ^ 2 s ^ n (ρ - 1)` for `1 ≤ ρ ≤ s`. -/
theorem norm_divProfile_self_sub_le {ρ s : ℝ} (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) (n : ℕ) :
    ‖divProfile ρ ρ n - divProfile 1 1 n‖ ≤ (n : ℝ) ^ 2 * s ^ n * (ρ - 1) := by
  rw [divProfile_self, divProfile_one_one, ← mul_sub_one, norm_mul, Complex.norm_natCast,
    norm_ofReal_pow_sub_one hρ]
  calc (n : ℝ) * (ρ ^ (n - 1) - 1) ≤ n * (ρ ^ n - 1) := by
        gcongr
        exact Nat.sub_le n 1
    _ ≤ n * (n * (ρ - 1) * s ^ n) := by
        gcongr
        exact pow_sub_one_le hρ hρs n
    _ = _ := by ring

/-- Comparison with frequency zero when the change of the profile is `O(t)`, `t ≤ L |θ| ^ 2`. -/
private theorem norm_pair_sub_pair_zero_le_mul (hr : 0 ≤ r)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (heven : ∀ n y, g (n, -y) = g (n, y))
    {a b : ℕ → ℂ} {B K L t : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (ht : 0 ≤ t) {θ : ι → ℝ}
    (htL : t ≤ L * ∑ i, θ i ^ 2) (ha : ∀ n, ‖a n‖ ≤ B * r ^ n) (hb : ∀ n, ‖b n‖ ≤ B * r ^ n)
    (hab : ∀ n, ‖a n - b n‖ ≤ K * r ^ n * t) :
    ‖pair g a θ - pair g b 0‖ ≤
      (B + K * L) * (∑' v, momentWeight r v * ‖g v‖) * ∑ i, θ i ^ 2 := by
  have hM := tsum_momentWeight_mul_norm_nonneg hr g
  refine (norm_pair_sub_pair_zero_le hr hg heven hB (mul_nonneg hK ht) hB ha hb
    (fun n => (hab n).trans_eq (mul_right_comm _ _ _)) θ).trans ?_
  calc _ ≤ (B * ∑ i, θ i ^ 2 + K * (L * ∑ i, θ i ^ 2)) * ∑' v, momentWeight r v * ‖g v‖ := by
        gcongr
    _ = _ := by ring

/-- For `ρ - 1 = O(|θ| ^ 2)` the transform at `(ρ, θ)` is the total mass up to `O(|θ| ^ 2)`. -/
private theorem norm_pair_pow_sub_tsum_le (hr : 1 ≤ r)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (heven : ∀ n y, g (n, -y) = g (n, y))
    {s K L ρ : ℝ} (hsr : s < r) (hK : 0 ≤ K) (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n)
    (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) {θ : ι → ℝ} (hρL : ρ - 1 ≤ L * ∑ i, θ i ^ 2) :
    ‖pair g (fun n => (ρ : ℂ) ^ n) θ - (∑' v, g v : ℝ)‖ ≤
      (1 + K * L) * (∑' v, momentWeight r v * ‖g v‖) * ∑ i, θ i ^ 2 := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  rw [← pair_one_zero g]
  refine norm_pair_sub_pair_zero_le_mul (zero_le_one.trans hr) hg heven zero_le_one hK
    (sub_nonneg.2 hρ) hρL (fun n => ?_) (fun n => ?_) fun n =>
      (norm_ofReal_pow_sub_one hρ n).trans_le (pow_sub_one_le_of_sq_mul_pow_le hle hρ hρs n)
  · rw [norm_pow, Complex.norm_of_nonneg hρ0, one_mul]
    exact pow_le_pow_left₀ hρ0 (hρs.trans hsr.le) n
  · rw [norm_one, one_mul]
    exact one_le_pow₀ hr

end Profile

namespace IsRenewalKernel

variable {f w F : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

/-- **Geometric decay away from frequency zero.** -/
theorem exists_norm_layer_le (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C R, 0 ≤ C ∧ 1 < R ∧ ∀ θ : ι → ℝ, (∀ i, |θ i| ≤ Real.pi) →
      δ ≤ ∑ i, θ i ^ 2 → ∀ n, ‖layer F n θ‖ ≤ C * R⁻¹ ^ n := by
  have hr := hf.r_nonneg
  let K : Set (ι → ℝ) := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) ∩ {θ | δ ≤ ∑ i, θ i ^ 2}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hmem : ∀ θ : ι → ℝ, (∀ i, |θ i| ≤ Real.pi) → δ ≤ ∑ i, θ i ^ 2 → θ ∈ K := fun θ h1 h2 =>
    ⟨⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩, h2⟩
  obtain ⟨R, c, hR1, hRr, hc, hle⟩ := exists_le_norm_of_ne_zero hK hf.one_lt
    (G := fun p : ℂ × (ι → ℝ) => 1 - pair f (fun n => p.1 ^ n) p.2)
    (continuousOn_const.sub (continuousOn_pair_pow hr hf.summable_moment K)) (fun z θ hz hθ h => by
      have h1 := (hf.eq_one_of_pair_eq_one hz (fun i => abs_le.2 ⟨hθ.1.1 i, hθ.1.2 i⟩)
        (sub_eq_zero.1 h).symm).2
      have h2 : δ ≤ ∑ i, θ i ^ 2 := hθ.2
      rw [h1] at h2
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sum_const_zero] at h2
      linarith)
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 r := closedBall_subset_ball hRr
  have hM := tsum_momentWeight_mul_norm_nonneg hr w
  refine ⟨(∑' v, momentWeight r v * ‖w v‖) / c, R, div_nonneg hM hc.le, hR1, fun θ h1 h2 n => ?_⟩
  have hθ := hmem θ h1 h2
  refine norm_coeff_le_of_differentiableOn (zero_lt_one.trans hR1)
    (G := fun z => pair w (fun n => z ^ n) θ / (1 - pair f (fun n => z ^ n) θ)) ?_ ?_
    (fun z hz => hf.hasSum_layer hw hF θ hz) n
  · exact ((differentiableOn_pair_pow hr hw θ).mono hsub).div ((differentiableOn_const 1).sub
      ((differentiableOn_pair_pow hr hf.summable_moment θ).mono hsub)) fun z hz =>
        norm_pos_iff.1 (hc.trans_le (hle z θ (mem_closedBall_zero_iff.1 hz) hθ))
  · intro z hz
    have hzR : ‖z‖ ≤ R := (mem_sphere_zero_iff_norm.1 hz).le
    rw [norm_div]
    exact div_le_div₀ hM (norm_pair_pow_le hr hw (hzR.trans hRr.le) θ) hc (hle z θ hzR hθ)

/-- At frequency zero the divided difference `(1 - f̂ (z, 0)) / (1 - z)` has no zero on a disc of
radius larger than one. -/
private theorem exists_le_norm_pair_divProfile (hf : IsRenewalKernel f r κ) {s : ℝ} (hs1 : 1 < s)
    (hsr : s < r) : ∃ R c, 1 < R ∧ R < s ∧ 0 < c ∧
      ∀ z : ℂ, ‖z‖ ≤ R → c ≤ ‖pair f (divProfile 1 z) 0‖ := by
  have hr := hf.r_nonneg
  obtain ⟨K, hK, hle⟩ := exists_sq_mul_pow_le (by linarith : 0 ≤ s) hsr
  have hμ0 := hf.meanHeight_pos
  have hdiv0 : ∀ z : ℂ, ‖z‖ ≤ s →
      1 - pair f (fun n => z ^ n) 0 = (1 - z) * pair f (divProfile 1 z) 0 := fun z hz => by
    have h := pair_pow_sub_pair_pow hs1.le hsr hf.summable_moment zero_le_one hs1.le hz
      (0 : ι → ℝ)
    simp only [Complex.ofReal_one, one_pow] at h
    rw [pair_one_zero, hf.hasSum_one.tsum_eq, Complex.ofReal_one] at h
    exact h
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → pair f (divProfile 1 z) 0 ≠ 0 := fun z hz h => by
    have h1 := hdiv0 z (hz.trans hs1.le)
    rw [h, mul_zero, sub_eq_zero] at h1
    obtain ⟨rfl, -⟩ := hf.eq_one_of_pair_eq_one hz (θ := 0)
      (fun i => by simpa using Real.pi_pos.le) h1.symm
    rw [pair_divProfile_one_zero] at h
    exact hμ0.ne' (by exact_mod_cast h)
  obtain ⟨s', hs'1, hs's⟩ := exists_between hs1
  obtain ⟨R, c, hR1, hRs', hc, hSc⟩ := exists_le_norm_of_ne_zero (isCompact_singleton (x := ()))
    hs'1 (G := fun p : ℂ × Unit => pair f (divProfile 1 p.1) 0)
    (((differentiableOn_pair_divProfile hs1.le hr hK.le hle hf.summable_moment zero_le_one hs1.le
      0).continuousOn.mono (closedBall_subset_ball hs's)).comp continuousOn_fst
      fun p hp => hp.1) (fun z _ hz _ => hne z hz)
  exact ⟨R, c, hR1, hRs'.trans hs's, hc, fun z hz => hSc z () hz rfl⟩

/-- For `ρ - 1 = O(|θ| ^ 2)` the divided difference at `(ρ, z, θ)` is the one at `(1, z', 0)` up to
`O(|θ| ^ 2)`, if this is so for the height profiles. -/
private theorem norm_pair_divProfile_sub_le (hf : IsRenewalKernel f r κ) {s K L ρ : ℝ}
    (hK : 0 ≤ K) (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n) (hρ : 1 ≤ ρ) (hρs : ρ ≤ s)
    {θ : ι → ℝ} (hρL : ρ - 1 ≤ L * ∑ i, θ i ^ 2) {z z' : ℂ} (hz : ‖z‖ ≤ s) (hz' : ‖z'‖ ≤ s)
    (h : ∀ n : ℕ, ‖divProfile ρ z n - divProfile 1 z' n‖ ≤ (n : ℝ) ^ 2 * s ^ n * (ρ - 1)) :
    ‖pair f (divProfile ρ z) θ - pair f (divProfile 1 z') 0‖ ≤
      (K + K * L) * (∑' v, momentWeight r v * ‖f v‖) * ∑ i, θ i ^ 2 := by
  have hs : 1 ≤ s := hρ.trans hρs
  have ht : 0 ≤ ρ - 1 := sub_nonneg.2 hρ
  exact norm_pair_sub_pair_zero_le_mul hf.r_nonneg hf.summable_moment hf.even hK hK ht hρL
    (fun n => (norm_divProfile_le hs (zero_le_one.trans hρ) hρs hz n).trans (hle n))
    (fun n => (norm_divProfile_le hs zero_le_one hs hz' n).trans (hle n))
    fun n => (h n).trans (mul_le_mul_of_nonneg_right (hle n) ht)

/-- Perturbation of the denominator `S ρ` of the amplitude of a pole. -/
private theorem norm_mul_ofReal_sub_le {S : ℂ} {μ ρ q B L : ℝ} (hμ : 0 ≤ μ) (hρ : 1 ≤ ρ)
    (hq1 : q ≤ 1) (hB : 0 ≤ B) (hS : ‖S - μ‖ ≤ B * q) (hρL : ρ - 1 ≤ L * q) :
    ‖S * ρ - μ‖ ≤ ((μ + B) * L + B) * q := by
  have hS' : ‖S‖ ≤ μ + B := by
    have h := norm_sub_norm_le S μ
    rw [Complex.norm_of_nonneg hμ] at h
    linarith [mul_le_of_le_one_right hB hq1]
  calc ‖S * ρ - μ‖ = ‖S * ((ρ - 1 : ℝ) : ℂ) + (S - μ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ (μ + B) * (L * q) + B * q := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hS)
        rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 hρ)]
        exact mul_le_mul hS' hρL (sub_nonneg.2 hρ) (by positivity)
    _ = _ := by ring

/-- Perturbation of a quotient. -/
private theorem norm_div_sub_div_le {N T : ℂ} {W μ q a D c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    (hN : ‖N - W‖ ≤ a * q) (hT : ‖T - μ‖ ≤ D * q) (hTc : c ≤ ‖T‖) :
    ‖N / T - ((W / μ : ℝ) : ℂ)‖ ≤ (a * μ + |W| * D) / (c * μ) * q := by
  have hT0 : T ≠ 0 := norm_pos_iff.1 (hc.trans_le hTc)
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have heq : N / T - ((W / μ : ℝ) : ℂ) = ((N - W) * μ - W * (T - μ)) / (T * μ) := by
    push_cast
    field_simp
    ring
  have hnum : ‖(N - W) * μ - W * (T - μ)‖ ≤ (a * μ + |W| * D) * q := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hμ.le, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ a * q * μ + |W| * (D * q) := by gcongr
      _ = _ := by ring
  rw [heq, norm_div, norm_mul, Complex.norm_of_nonneg hμ.le, div_mul_eq_mul_div]
  exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum (by positivity) (by gcongr)

/-- The layers of `F` at a frequency `θ` with a real root `ρ` of `f̂ (ρ, θ) = 1`: the pole at `ρ`
gives the main term. -/
private theorem norm_layer_sub_pole_le (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hF : F = w + f ⋆ᵣ₊ F) {s R c ρ : ℝ}
    (hR1 : 1 < R) (hRs : R < s) (hsr : s < r) (hρ : 1 ≤ ρ) (hρR : 2 * ρ ≤ 1 + R) {θ : ι → ℝ}
    (hroot : pair f (fun n => (ρ : ℂ) ^ n) θ = 1) (hc : 0 < c)
    (hSc : ∀ z : ℂ, ‖z‖ ≤ R → c ≤ ‖pair f (divProfile ρ z) θ‖) (n : ℕ) :
    ‖layer F n θ - pair w (fun n => (ρ : ℂ) ^ n) θ / (pair f (divProfile ρ ρ) θ * ρ) *
        Real.exp (-(n * Real.log ρ))‖ ≤
      4 * (∑' v, momentWeight r v * ‖w v‖) / (c * (R - 1)) * R⁻¹ ^ n := by
  have hr := hf.r_nonneg
  have hs1 : 1 ≤ s := (hR1.trans hRs).le
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hρs : ρ ≤ s := by linarith
  have hRr : R < r := hRs.trans hsr
  obtain ⟨K, hK, hle⟩ := exists_sq_mul_pow_le (zero_le_one.trans hs1) hsr
  have hexp : (Real.exp (-(n * Real.log ρ)) : ℂ) = (ρ : ℂ)⁻¹ ^ n := by
    rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hρ0]
    push_cast
    rw [inv_pow]
  rw [hexp, ← div_div, div_eq_mul_inv (_ / _), mul_assoc, ← pow_succ']
  refine norm_coeff_sub_pole_le (u := fun n => layer F n θ)
    (N := fun z => pair w (fun n => z ^ n) θ) (S := fun z => pair f (divProfile ρ z) θ) hR1 hρ hρR
    ((differentiableOn_pair_pow hr hw θ).mono (closedBall_subset_ball hRr))
    ((differentiableOn_pair_divProfile hs1 hr hK.le hle hf.summable_moment hρ0.le hρs θ).mono
      (closedBall_subset_ball hRs))
    (fun z hz => norm_pair_pow_le hr hw ((mem_closedBall_zero_iff.1 hz).trans hRr.le) θ) hc
    (fun z hz => hSc z (mem_closedBall_zero_iff.1 hz)) (fun z hz => ?_) n
  have h := pair_pow_sub_pair_pow hs1 hsr hf.summable_moment hρ0.le hρs (hz.le.trans hs1) θ
  rw [hroot] at h
  rw [← h]
  exact hf.hasSum_layer hw hF θ hz

/-- **The simple pole near frequency zero.** -/
theorem exists_norm_layer_sub_exp_le (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ δ C R, 0 < δ ∧ 0 ≤ C ∧ 1 < R ∧ ∀ θ : ι → ℝ, ∑ i, θ i ^ 2 ≤ δ → ∃ (a : ℂ) (ℓ : ℝ),
      ‖a - ((∑' v, w v) / meanHeight f : ℝ)‖ ≤ C * ∑ i, θ i ^ 2 ∧
      |ℓ - κ / meanHeight f * (∑ i, θ i ^ 2) / 2| ≤ C * (∑ i, θ i ^ 2) ^ 2 ∧
      ∀ n : ℕ, ‖layer F n θ - a * Real.exp (-(n * ℓ))‖ ≤ C * R⁻¹ ^ n := by
  have hr := hf.r_nonneg
  obtain ⟨s, hs1, hsr⟩ := exists_between hf.one_lt
  obtain ⟨K, hK, hle⟩ := exists_sq_mul_pow_le (zero_le_one.trans hs1.le) hsr
  obtain ⟨R, c, hR1, hRs, hc, hSc⟩ := hf.exists_le_norm_pair_divProfile hs1 hsr
  obtain ⟨δ₀, L, hδ₀, hL, hroot⟩ := hf.exists_root hs1 hsr
  have hμ0 := hf.meanHeight_pos
  have hMf := tsum_momentWeight_mul_norm_nonneg hr f
  have hMw := tsum_momentWeight_mul_norm_nonneg hr w
  have hR0 : 0 < R - 1 := sub_pos.2 hR1
  -- constants
  set μ := meanHeight f
  set W := ∑' v, w v
  set Mw := ∑' v, momentWeight r v * ‖w v‖
  set B := (K + K * L) * ∑' v, momentWeight r v * ‖f v‖
  have hB : 0 ≤ B := by positivity
  set C₁ := ((1 + K * L) * Mw * μ + |W| * ((μ + B) * L + B)) / (c / 2 * μ)
  set C₂ := 4 * Mw / (c / 2 * (R - 1))
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  obtain ⟨δ₁, hδ₁, hBδ⟩ := exists_pos_mul_lt (half_pos hc) B
  obtain ⟨δ₂, hδ₂, hLδ⟩ := exists_pos_mul_lt (half_pos hR0) L
  refine ⟨min (min δ₀ 1) (min δ₁ δ₂), L + C₁ + C₂, R, by positivity, by positivity, hR1,
    fun θ hθ => ?_⟩
  obtain ⟨⟨hq₀, hq1⟩, hq₁, hq₂⟩ := by simpa only [le_min_iff] using hθ
  obtain ⟨ρ, hρ1, hρs, hρL, hρroot, hρlog⟩ := hroot θ hq₀
  have hq0 : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hρn : ‖(ρ : ℂ)‖ = ρ := Complex.norm_of_nonneg (zero_le_one.trans hρ1)
  have hρR : ρ - 1 ≤ (R - 1) / 2 := hρL.trans ((mul_le_mul_of_nonneg_left hq₂ hL.le).trans hLδ.le)
  -- comparison of the divided difference with frequency zero
  have hSlow : ∀ z : ℂ, ‖z‖ ≤ R → c / 2 ≤ ‖pair f (divProfile ρ z) θ‖ := fun z hz => by
    have hzs := hz.trans hRs.le
    have h1 := hf.norm_pair_divProfile_sub_le hK.le hle hρ1 hρs hρL hzs hzs
      (norm_divProfile_sub_le hρ1 hρs hzs)
    have h2 := norm_sub_norm_le (pair f (divProfile 1 z) 0) (pair f (divProfile ρ z) θ)
    rw [norm_sub_rev] at h2
    linarith [hSc z hz, mul_le_mul_of_nonneg_left hq₁ hB]
  have hSρ : ‖pair f (divProfile ρ ρ) θ - μ‖ ≤ B * ∑ i, θ i ^ 2 := by
    rw [← pair_divProfile_one_zero f]
    exact hf.norm_pair_divProfile_sub_le hK.le hle hρ1 hρs hρL (hρn.trans_le hρs)
      (norm_one.trans_le hs1.le) (norm_divProfile_self_sub_le hρ1 hρs)
  have hSρc : c / 2 ≤ ‖pair f (divProfile ρ ρ) θ * ρ‖ := by
    rw [norm_mul, hρn]
    exact (hSlow ρ (hρn.trans_le (by linarith))).trans
      (le_mul_of_one_le_right (norm_nonneg _) hρ1)
  refine ⟨pair w (fun n => (ρ : ℂ) ^ n) θ / (pair f (divProfile ρ ρ) θ * ρ), Real.log ρ,
    ?_, ?_, fun n => ?_⟩
  · refine (norm_div_sub_div_le hμ0 (half_pos hc)
      (norm_pair_pow_sub_tsum_le hf.one_lt.le hw hweven hsr hK.le hle hρ1 hρs hρL)
      (norm_mul_ofReal_sub_le hμ0.le hρ1 hq1 hB hSρ hρL) hSρc).trans
        (mul_le_mul_of_nonneg_right ?_ hq0)
    linarith
  · refine hρlog.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith
  · refine (hf.norm_layer_sub_pole_le hw hF hR1 hRs hsr hρ1 (by linarith) hρroot (half_pos hc)
      hSlow n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith

end IsRenewalKernel

end Percolation.Renewal
