/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.LaplaceTransform
public import Percolation.Lattice.Subcritical.Expansion.Tilt.Domination
public import Percolation.Lattice.Subcritical.Renewal.Structure

/-!
# Criticality of the supporting tilts

Outline: `GUIDE.md` §12.14a. Let `t` be a tilt in the Wulff shape that attains the decay norm at a
real vector `v ≠ 0`, let `f` be the kernel of one renewal step for `t`, and let
`F(u) = ∑ y, f(y) exp (u · y)`.

If `u` is small and `u · v > 0`, then `(t + u) · v > ξ(v)`, so `F(u) < 1` contradicts the domination
of displaced tilts by the decay norm. Hence `F(u) ≥ 1`. For `u → 0` this gives `F(0) = 1`, because
`F(0) ≤ 1` always. So `F` does not decrease at `0` in the directions `u` with `u · v > 0`, and its
gradient, the mean `∑ y, f(y) y` of one step, is a nonnegative multiple `γ v` of `v`.

* `Lattice.IsSupportingTilt.one_le_tsum_renewalStep_mul_exp`: the lower bound `F(u) ≥ 1`.
* `Lattice.IsSupportingTilt.tsum_renewalStep_eq_one`: **the step kernel has mass one**.
* `Lattice.IsSupportingTilt.exists_tsum_mul_renewalStep_eq`: **the mean step has the direction of
  `v`**, with explicit bounds on its length.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice

open Expansion

variable {d : ℕ} {p : unitInterval} {x : Site d} {t u v : Fin d → ℝ}

/-- A linear form that is nonnegative on the open half-space `h · v > 0` is a multiple of `v`. -/
theorem exists_eq_mul_of_dot_nonneg {g : Fin d → ℝ} (hv : v ≠ 0)
    (H : ∀ h : Fin d → ℝ, 0 < ∑ i, h i * v i → 0 ≤ ∑ i, h i * g i) :
    ∃ γ : ℝ, ∀ i, g i = γ * v i := by
  have hS : 0 < ∑ i, v i * v i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hv ?_
    ext i
    exact mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i (mem_univ i))
  set γ : ℝ := (∑ i, g i * v i) / ∑ i, v i * v i with hγ
  set w : Fin d → ℝ := fun i => g i - γ * v i with hw
  have hwv : ∑ i, w i * v i = 0 := by
    simp only [hw, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hγ]
    rw [div_mul_cancel₀ _ hS.ne', sub_self]
  have hww : ∑ i, w i * g i = ∑ i, w i * w i := by
    have h : ∀ i, w i * g i = w i * w i + γ * (w i * v i) := fun i => by simp only [hw]; ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← mul_sum, hwv, mul_zero, add_zero]
  have hle : ∀ ε : ℝ, 0 < ε → ∑ i, w i * w i ≤ ε * ∑ i, v i * g i := fun ε hε => by
    have h1 : ∑ i, (ε * v i - w i) * v i = ε * ∑ i, v i * v i := by
      simp only [sub_mul, sum_sub_distrib, hwv, sub_zero, mul_sum, mul_assoc]
    have h2 := H (fun i => ε * v i - w i) (h1 ▸ mul_pos hε hS)
    simp only [sub_mul, sum_sub_distrib, hww, mul_assoc, ← mul_sum] at h2
    linarith
  have h0 : ∑ i, w i * w i ≤ 0 := by
    have hlim : Tendsto (fun ε : ℝ => ε * ∑ i, v i * g i) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun ε : ℝ => ε * ∑ i, v i * g i := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hle)
  refine ⟨γ, fun i => sub_eq_zero.1 (mul_self_eq_zero.1 ?_)⟩
  exact (sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (w i)).1
    (h0.antisymm (sum_nonneg fun i _ => mul_self_nonneg _)) i (mem_univ i)

namespace IsSupportingTilt

/-- The exponential moment of the kernels of one step, for the Laplace transform. -/
theorem summable_exp_mul_abs_renewalStep (hl : 0 < invCorrLength d p)
    (ht : IsSupportingTilt p x t) (hn : invCorrLength d p ≤ d * ‖t‖) (c : Bool) :
    Summable fun y => Real.exp (supNorm y / cutLength d p) * |renewalStep p t c y| := by
  simpa only [abs_of_nonneg (renewalStep_nonneg p t c _)] using
    ht.summable_exp_mul_renewalStep hl hn c

/-- **A displacement towards `v` keeps the mass of the step kernel at least one.** -/
theorem one_le_tsum_renewalStep_mul_exp (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hv : v ≠ 0) (htv : ∑ i, t i * v i = decayNorm p v)
    (hu : ∀ i, |u i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹) (huv : 0 < ∑ i, u i * v i) :
    1 ≤ ∑' y, renewalStep p t true y * Real.exp (∑ i, u i * y i) := by
  by_contra! hF
  have h := ht.dot_le_decayNorm_of_tsum_lt_one hl (invCorrLength_le_mul_norm_of_dot_eq hv htv) hu hF
    (w := v) (htv ▸ decayNorm_pos hl hv)
  simp only [Pi.add_apply, add_mul, sum_add_distrib] at h
  linarith

/-- The mass of the step kernel along a ray in the half-space `h · v > 0`. -/
private theorem eventually_one_le_tsum (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hv : v ≠ 0) (htv : ∑ i, t i * v i = decayNorm p v) {h : Fin d → ℝ}
    (hhv : 0 < ∑ i, h i * v i) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      1 ≤ ∑' y, renewalStep p t true y * Real.exp (∑ i, s * h i * y i) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (dim_pos_of_invCorrLength_pos hl)
  have hr : 0 < (2 * (d : ℝ) * cutLength d p)⁻¹ := by
    have := cutLength_pos d p
    positivity
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, |s * h i| ≤ (2 * (d : ℝ) * cutLength d p)⁻¹ := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun s : ℝ => |s * h i| := by fun_prop
    exact (hc.tendsto 0).eventually_le_const (by simpa using hr)
  filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with s hs hs0
  refine ht.one_le_tsum_renewalStep_mul_exp hl hv htv hs ?_
  simp only [mul_assoc, ← mul_sum]
  exact mul_pos hs0 hhv

/-- **Criticality.** The kernel of one step of a tilt that attains the decay norm at a vector
`v ≠ 0` has mass one. -/
theorem tsum_renewalStep_eq_one (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hv : v ≠ 0) (htv : ∑ i, t i * v i = decayNorm p v) : ∑' y, renewalStep p t true y = 1 := by
  have hn := invCorrLength_le_mul_norm_of_dot_eq hv htv
  refine le_antisymm (tsum_renewalStep_le_one (pos_of_invCorrLength_pos hl)
    (lt_one_of_invCorrLength_pos hl) (ne_zero_of_invCorrLength_le_mul_norm hl hn) hl
    ht.exp_sum_mul_twoPoint_le_one (twoPoint_le_exp_neg_mul_supNorm p)) ?_
  have hvv : 0 < ∑ i, v i * v i := by
    refine (sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne fun h0 => hv (funext fun i => ?_)
    exact mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i (mem_univ i))
  have hcont := (hasDerivAt_tsum_mul_exp (cutLength_pos d p)
    (ht.summable_exp_mul_abs_renewalStep hl hn true) v).continuousAt
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa using ge_of_tendsto hlim (ht.eventually_one_le_tsum hl hv htv hvv)

/-- The mean step of the kernel lies on the side of `v` of every hyperplane. -/
private theorem dot_mean_nonneg (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (hv : v ≠ 0) (htv : ∑ i, t i * v i = decayNorm p v) {h : Fin d → ℝ}
    (hhv : 0 < ∑ i, h i * v i) :
    0 ≤ ∑ i, h i * ∑' y, (y i : ℝ) * renewalStep p t true y := by
  have hn := invCorrLength_le_mul_norm_of_dot_eq hv htv
  have hs := ht.summable_exp_mul_abs_renewalStep hl hn true
  rw [← tsum_mul_sum_mul (cutLength_pos d p) hs h]
  refine ge_of_tendsto
    (hasDerivAt_tsum_mul_exp (cutLength_pos d p) hs h).tendsto_slope_zero_right ?_
  filter_upwards [ht.eventually_one_le_tsum hl hv htv hhv, self_mem_nhdsWithin] with s h1 hs0
  have h0 : ∑' y : Site d, renewalStep p t true y * Real.exp (∑ i, 0 * h i * (y i : ℝ)) = 1 := by
    simpa using ht.tsum_renewalStep_eq_one hl hv htv
  rw [zero_add, h0, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt hs0)) (sub_nonneg.2 h1)

/-- **The mean of one step** of a tilt that attains the decay norm at `v ≠ 0` is `γ v`. If `v` has a
coordinate one, then `p (1 - p) ^ (2 d) / (d ^ 2 ‖v‖) ≤ γ ≤ E E₁` with `E = cutLength d p` and
`E₁ = stepLength d p`. -/
theorem exists_tsum_mul_renewalStep_eq (hl : 0 < invCorrLength d p) (ht : IsSupportingTilt p x t)
    (htv : ∑ i, t i * v i = decayNorm p v) {i₀ : Fin d} (hv₀ : v i₀ = 1) :
    ∃ γ : ℝ, (∀ i, ∑' y, (y i : ℝ) * renewalStep p t true y = γ * v i) ∧
      (p : ℝ) * (1 - p) ^ (2 * d) / ((d : ℝ) ^ 2 * ‖v‖) ≤ γ ∧
      γ ≤ cutLength d p * stepLength d p := by
  have hv : v ≠ 0 := by rintro rfl; simp at hv₀
  have hn := invCorrLength_le_mul_norm_of_dot_eq hv htv
  have ht0 := ne_zero_of_invCorrLength_le_mul_norm hl hn
  have hE := cutLength_pos d p
  have hs := ht.summable_exp_mul_abs_renewalStep hl hn true
  obtain ⟨γ, hγ⟩ := exists_eq_mul_of_dot_nonneg hv fun h hh => ht.dot_mean_nonneg hl hv htv hh
  refine ⟨γ, hγ, ?_, ?_⟩
  · -- the direction `t` sees the bond of height one
    obtain ⟨i₁, σ, hi₁⟩ := exists_hasAxis_tiltHeight ht0
    have hmean : ∑' y, renewalStep p t true y * ∑ i, t i * (y i : ℝ) = γ * decayNorm p v := by
      rw [tsum_mul_sum_mul hE hs t, ← htv, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hγ i]; ring
    have hnn : ∀ y, 0 ≤ renewalStep p t true y * ∑ i, t i * (y i : ℝ) := fun y => by
      rcases lt_or_ge (tiltHeight t y) 1 with hy | hy
      · rw [renewalStep_true_eq_zero p t hy, zero_mul]
      · rw [← norm_mul_tiltHeight]
        exact mul_nonneg (renewalStep_nonneg p t true y)
          (mul_nonneg (norm_nonneg t) (zero_le_one.trans hy))
    have hlow : (p : ℝ) * (1 - p) ^ (2 * d) * ‖t‖ ≤ γ * decayNorm p v := by
      rw [← hmean]
      refine le_trans ?_ ((by simpa using summable_mul_sum_pow hE hs t 1 : Summable _).le_tsum
        ((σ : ℤ) • step i₁) fun y _ => hnn y)
      rw [← norm_mul_tiltHeight, show tiltHeight t ((σ : ℤ) • step i₁) = 1 from hi₁, mul_one]
      exact mul_le_mul_of_nonneg_right
        (le_renewalStep_step (lt_one_of_invCorrLength_pos hl) hi₁ true) (norm_nonneg t)
    have hξ := decayNorm_pos hl hv
    have hq : 0 ≤ (p : ℝ) * (1 - p) ^ (2 * d) :=
      mul_nonneg p.property.1 (pow_nonneg (sub_nonneg.2 p.property.2) _)
    have hγ0 : 0 ≤ γ :=
      nonneg_of_mul_nonneg_left ((mul_nonneg hq (norm_nonneg t)).trans hlow) hξ
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (dim_pos_of_invCorrLength_pos hl)
    rw [div_le_iff₀ (mul_pos (pow_pos hd 2) (norm_pos_iff.2 hv))]
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 ht0)
    calc (p : ℝ) * (1 - p) ^ (2 * d) * ‖t‖ ≤ γ * decayNorm p v := hlow
      _ ≤ γ * (d * (d * ‖t‖) * ‖v‖) := mul_le_mul_of_nonneg_left
          ((decayNorm_le_mul_norm p v).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn hd.le) (norm_nonneg v))) hγ0
      _ = γ * ((d : ℝ) ^ 2 * ‖v‖) * ‖t‖ := by ring
  · have hterm : ∀ y : Site d, (y i₀ : ℝ) * renewalStep p t true y ≤
        cutLength d p * (Real.exp (supNorm y / cutLength d p) * renewalStep p t true y) :=
      fun y => by
        have h1 : (y i₀ : ℝ) ≤ supNorm y := (le_abs_self _).trans (by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact Nat.cast_le.2 (natAbs_le_supNorm y i₀))
        have h2 := pow_supNorm_le_mul_exp hE 1 y
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h2
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (renewalStep_nonneg p t true y)
    calc γ = ∑' y, (y i₀ : ℝ) * renewalStep p t true y := by rw [hγ i₀, hv₀, mul_one]
      _ ≤ ∑' y, cutLength d p *
            (Real.exp (supNorm y / cutLength d p) * renewalStep p t true y) :=
          (summable_apply_mul hE hs i₀).tsum_le_tsum hterm
            ((ht.summable_exp_mul_renewalStep hl hn true).mul_left _)
      _ ≤ cutLength d p * stepLength d p := by
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (ht.tsum_exp_mul_renewalStep_le hl hn true) hE.le

end IsSupportingTilt

end Percolation.Lattice
