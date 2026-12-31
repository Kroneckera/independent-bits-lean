/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Coefficients of power series that extend past the unit disc

Outline: `GUIDE.md` §1.15.

Tools for renewal sequences: the coefficients of a power series whose sum extends holomorphically
to a larger disc decay geometrically, and a simple pole just outside the unit disc contributes an
explicit geometric term.

* `Percolation.norm_coeff_le_of_differentiableOn`: Cauchy's bound `‖v n‖ ≤ M * R⁻¹ ^ n`.
* `Percolation.norm_coeff_sub_pole_le`: if `∑ u n z ^ n = N z / ((ρ - z) * S z)` in the unit disc
  with `1 ≤ ρ < R`, and `N`, `S` are holomorphic on the disc of radius `R`, where `S` has no zero,
  then `u n = N ρ / S ρ * ρ⁻¹ ^ (n + 1) + O(R⁻¹ ^ n)`, with an explicit constant.
* `Percolation.exists_le_norm_of_ne_zero`: a function of `(z, x)` without zeros on the closed unit
  disc times a compact set is bounded below on a slightly larger disc.
-/

@[expose] public section

open Metric Set

namespace Percolation

/-- **Cauchy's bound** for the coefficients of a power series whose sum in the unit disc extends
holomorphically to the closed disc of radius `R`. -/
theorem norm_coeff_le_of_differentiableOn {v : ℕ → ℂ} {G : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hG : DifferentiableOn ℂ G (closedBall 0 R)) (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖G z‖ ≤ M)
    (hv : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => v n * z ^ n) (G z)) (n : ℕ) :
    ‖v n‖ ≤ M * R⁻¹ ^ n := by
  lift R to NNReal using hR.le
  have h1 : HasFPowerSeriesAt G (cauchyPowerSeries G 0 R) 0 :=
    (hG.hasFPowerSeriesOnBall (by exact_mod_cast hR)).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ v) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    simpa [mul_comm] using hv z (by simpa using hz)
  have hn : v n = (cauchyPowerSeries G 0 R).coeff n := by
    rw [h1.eq_formalMultilinearSeries h2, FormalMultilinearSeries.coeff_ofScalars]
  have hint : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 R θ)‖ ≤ M := by
    have hle : ∀ θ ∈ uIoc 0 (2 * Real.pi), ‖‖G (circleMap 0 R θ)‖‖ ≤ M := fun θ _ => by
      rw [norm_norm]
      exact hM _ (circleMap_mem_sphere 0 hR.le θ)
    have h := (le_abs_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const hle)
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at h
    rwa [inv_mul_le_iff₀ Real.two_pi_pos, mul_comm (2 * Real.pi) M]
  rw [hn, ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le G 0 R n).trans ?_
  rw [abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right hint (by positivity)

/-- The power series of a simple pole outside the unit disc. -/
private theorem hasSum_mul_inv_pow_mul_pow (a : ℂ) {w z : ℂ} (hw : w ≠ 0) (hz : ‖z‖ < ‖w‖) :
    HasSum (fun n => a * w⁻¹ ^ (n + 1) * z ^ n) (a / (w - z)) := by
  have hlt : ‖z / w‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.2 hw)]
  convert (hasSum_geometric_of_norm_lt_one hlt).mul_left (a * w⁻¹) using 1
  · ext n
    rw [div_pow, pow_succ, div_eq_mul_inv, inv_pow]
    ring
  · rw [one_sub_div hw, inv_div]
    field_simp

/-- **Contribution of a simple pole.** If `∑ u n z ^ n = N z / ((ρ - z) * S z)` in the unit disc,
where `1 ≤ ρ ≤ (1 + R) / 2` and `N`, `S` are holomorphic on the closed disc of radius `R > 1` with
`‖N‖ ≤ M` and `c ≤ ‖S‖`, then `u n` is `N ρ / S ρ * ρ⁻¹ ^ (n + 1)` up to a geometrically smaller
error. -/
theorem norm_coeff_sub_pole_le {u : ℕ → ℂ} {N S : ℂ → ℂ} {ρ R c M : ℝ} (hR : 1 < R) (hρ : 1 ≤ ρ)
    (hρR : 2 * ρ ≤ 1 + R) (hN : DifferentiableOn ℂ N (closedBall 0 R))
    (hS : DifferentiableOn ℂ S (closedBall 0 R)) (hM : ∀ z ∈ closedBall (0 : ℂ) R, ‖N z‖ ≤ M)
    (hc : 0 < c) (hSc : ∀ z ∈ closedBall (0 : ℂ) R, c ≤ ‖S z‖)
    (hu : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => u n * z ^ n) (N z / ((ρ - z) * S z))) (n : ℕ) :
    ‖u n - N ρ / S ρ * (ρ : ℂ)⁻¹ ^ (n + 1)‖ ≤ 4 * M / (c * (R - 1)) * R⁻¹ ^ n := by
  have hρn : ‖(ρ : ℂ)‖ = ρ := Complex.norm_of_nonneg (zero_le_one.trans hρ)
  have hR1 : 0 < R - 1 := sub_pos.2 hR
  have hρmem : (ρ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, hρn]
    linarith
  -- the generating function minus the pole is minus the divided difference of `g = N / S`
  set g : ℂ → ℂ := fun z => N z / S z
  have hg : DifferentiableOn ℂ g (closedBall 0 R) :=
    hN.div hS fun z hz => norm_pos_iff.1 (hc.trans_le (hSc z hz))
  have hgM : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ M / c := fun z hz => by
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hM z hz)) (hM z hz) hc (hSc z hz)
  have hD : DifferentiableOn ℂ (fun z => -dslope g ρ z) (closedBall 0 R) :=
    ((Complex.differentiableOn_dslope (Filter.mem_of_superset (isOpen_ball.mem_nhds hρmem)
      ball_subset_closedBall)).2 hg).neg
  have hval : ∀ z : ℂ, z ≠ ρ → -dslope g ρ z = g z / (ρ - z) - g ρ / (ρ - z) := fun z hz => by
    rw [dslope_of_ne _ hz, slope_def_field, ← neg_sub (ρ : ℂ) z, div_neg, neg_neg, sub_div]
  refine norm_coeff_le_of_differentiableOn (v := fun n => u n - g ρ * (ρ : ℂ)⁻¹ ^ (n + 1))
    (zero_lt_one.trans hR) hD (fun z hz => ?_) (fun z hz => ?_) n
  · have hdist : (R - 1) / 2 ≤ ‖(ρ : ℂ) - z‖ := by
      have h := norm_sub_norm_le z ρ
      rw [hρn, mem_sphere_zero_iff_norm.1 hz, norm_sub_rev] at h
      linarith
    have hne : z ≠ ρ := fun h => by
      rw [h, sub_self, norm_zero] at hdist
      linarith
    have hnum : ‖g z - g ρ‖ ≤ M / c + M / c := (norm_sub_le _ _).trans
      (add_le_add (hgM z (sphere_subset_closedBall hz)) (hgM ρ (ball_subset_closedBall hρmem)))
    rw [hval z hne, ← sub_div, norm_div]
    refine (div_le_div₀ ((norm_nonneg _).trans hnum) hnum (half_pos hR1) hdist).trans_eq ?_
    field_simp
    ring
  · have hzρ : ‖z‖ < ‖(ρ : ℂ)‖ := by
      rw [hρn]
      exact hz.trans_le hρ
    rw [hval z fun h => hzρ.ne (congrArg _ h)]
    convert (hu z hz).sub (hasSum_mul_inv_pow_mul_pow (g ρ)
      (norm_pos_iff.1 ((norm_nonneg z).trans_lt hzρ)) hzρ) using 1
    · ext n
      ring
    · rw [div_div, mul_comm (S z)]

/-- If `G (z, x) ≠ 0` for `z` in the closed unit disc and `x` in a compact set `K`, then `‖G‖` is
bounded below by a positive constant on a slightly larger disc times `K`. -/
theorem exists_le_norm_of_ne_zero {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {G : ℂ × X → ℂ} {r : ℝ} (hr : 1 < r)
    (hG : ContinuousOn G (closedBall 0 r ×ˢ K)) (h0 : ∀ z x, ‖z‖ ≤ 1 → x ∈ K → G (z, x) ≠ 0) :
    ∃ R c, 1 < R ∧ R < r ∧ 0 < c ∧ ∀ z x, ‖z‖ ≤ R → x ∈ K → c ≤ ‖G (z, x)‖ := by
  have hcomp : IsCompact (closedBall (0 : ℂ) r ×ˢ K) := (isCompact_closedBall _ _).prod hK
  -- the zeros form a compact set, which keeps a distance from the closed unit disc
  obtain ⟨R, hR1, hRr, hR⟩ : ∃ R, 1 < R ∧ R < r ∧ ∀ z x, ‖z‖ ≤ R → x ∈ K → G (z, x) ≠ 0 := by
    obtain ⟨t, ht, hGt⟩ := continuousOn_iff_isClosed.1 hG {0} isClosed_singleton
    have hZ : IsCompact (t ∩ closedBall (0 : ℂ) r ×ˢ K) := hcomp.inter_left ht
    have hmem : ∀ z x, ‖z‖ ≤ r → x ∈ K → G (z, x) = 0 → (z, x) ∈ t ∩ closedBall (0 : ℂ) r ×ˢ K :=
      fun z x hz hx h => hGt ▸ ⟨h, mem_closedBall_zero_iff.2 hz, hx⟩
    rcases (t ∩ closedBall (0 : ℂ) r ×ˢ K).eq_empty_or_nonempty with hempty | hne
    · refine ⟨(1 + r) / 2, by linarith, by linarith, fun z x hz hx h => ?_⟩
      exact notMem_empty (z, x) (hempty ▸ hmem z x (by linarith) hx h)
    · obtain ⟨p, hp, hmin⟩ := hZ.exists_isMinOn hne (f := fun p : ℂ × X => ‖p.1‖) (by fun_prop)
      have hp' : p ∈ G ⁻¹' {0} ∩ closedBall (0 : ℂ) r ×ˢ K := hGt ▸ hp
      have h1 : 1 < ‖p.1‖ := by
        by_contra! hle
        exact h0 p.1 p.2 hle hp'.2.2 hp'.1
      have h2 : ‖p.1‖ ≤ r := mem_closedBall_zero_iff.1 hp'.2.1
      refine ⟨(1 + ‖p.1‖) / 2, by linarith, by linarith, fun z x hz hx h => ?_⟩
      have := hmin (hmem z x (by linarith) hx h)
      simp only [mem_ofPred_eq] at this
      linarith
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨R, 1, hR1, hRr, one_pos, fun z x _ hx => absurd hx (notMem_empty x)⟩
  · have hsub : closedBall (0 : ℂ) R ×ˢ K ⊆ closedBall (0 : ℂ) r ×ˢ K :=
      prod_mono_left (closedBall_subset_closedBall hRr.le)
    obtain ⟨p, hp, hmin⟩ := ((isCompact_closedBall (0 : ℂ) R).prod hK).exists_isMinOn
      ((nonempty_closedBall.2 (by linarith)).prod hKne) (hG.mono hsub).norm
    refine ⟨R, ‖G p‖, hR1, hRr, norm_pos_iff.2 (hR p.1 p.2 (mem_closedBall_zero_iff.1 hp.1) hp.2),
      fun z x hz hx => hmin (a := (z, x)) ⟨mem_closedBall_zero_iff.2 hz, hx⟩⟩

end Percolation
