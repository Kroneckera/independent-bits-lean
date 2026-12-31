/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.LinearCombination
public import Percolation.Tools.Probability.FiniteLaw

/-!
# Semiconvex functions on finite coordinate spaces

See `GUIDE.md` §10. The quadratic correction uses the Euclidean sum of squares rather
than the sup norm of the function space. The endpoint estimate concerns a maximum on
a segment.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Percolation

section Defs

variable {P : Type*}

/-- `g` is `L`-semiconvex on `s` if `μ ↦ g μ + (L / 2) ∑ a, μ a ^ 2` is convex on `s`. -/
def IsSemiconvexOn [Fintype P] (L : ℝ) (g : (P → ℝ) → ℝ) (s : Set (P → ℝ)) : Prop :=
  ConvexOn ℝ s fun μ => g μ + L / 2 * ∑ a, μ a ^ 2

/-- Unfolding of `IsSemiconvexOn`. -/
theorem isSemiconvexOn_iff [Fintype P] {L : ℝ} {g : (P → ℝ) → ℝ} {s : Set (P → ℝ)} :
    IsSemiconvexOn L g s ↔ ConvexOn ℝ s fun μ => g μ + L / 2 * ∑ a, μ a ^ 2 :=
  Iff.rfl

/-- Adding an affine function preserves `L`-semiconvexity. -/
theorem IsSemiconvexOn.add_affine [Fintype P] {L : ℝ} {g : (P → ℝ) → ℝ} {s : Set (P → ℝ)}
    (hg : IsSemiconvexOn L g s) (c : ℝ) (w : P → ℝ) :
    IsSemiconvexOn L (fun μ => g μ + (c + ∑ a, w a * μ a)) s := by
  have haff : ConvexOn ℝ s (fun μ : P → ℝ => c + ∑ a, w a * μ a) := by
    refine ⟨hg.1, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hsum : ∑ i, w i * (a * x i + b * y i) =
        a * ∑ i, w i * x i + b * ∑ i, w i * y i := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hsum]
    linear_combination c * hab.symm
  have hsum := hg.add haff
  exact hsum.congr fun μ _ => by
    simp only [Pi.add_apply]
    ring

/-- `-∑ a, (μ a - z a) ^ 2 - κ * lawProb μ E` is `2`-semiconvex on any convex set. -/
theorem isSemiconvexOn_neg_sq_sub_lawProb [Fintype P] {s : Set (P → ℝ)} (hs : Convex ℝ s)
    (z : P → ℝ) (κ : ℝ) (E : Set P) :
    IsSemiconvexOn 2 (fun μ => -(∑ a, (μ a - z a) ^ 2) - κ * lawProb μ E) s := by
  classical
  have h0 : IsSemiconvexOn 2 (fun μ : P → ℝ => -(∑ a, μ a ^ 2)) s := by
    refine ⟨hs, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    norm_num
  have hlin := h0.add_affine (-(∑ a, z a ^ 2))
    (fun a => 2 * z a - κ * (if a ∈ E then 1 else 0))
  refine hlin.congr fun μ _ => ?_
  dsimp only
  have hlaw : κ * lawProb μ E = ∑ a, κ * (if a ∈ E then μ a else 0) := by
    simp [lawProb_def, Set.indicator_apply, mul_sum]
  rw [hlaw]
  have heq : -(∑ a, μ a ^ 2) +
      (-(∑ a, z a ^ 2) + ∑ a, (2 * z a - κ * if a ∈ E then 1 else 0) * μ a) =
      -(∑ a, (μ a - z a) ^ 2) - ∑ a, κ * if a ∈ E then μ a else 0 := by
    simp only [← sum_neg_distrib, ← sum_add_distrib, sub_eq_add_neg]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  linarith [heq]

end Defs

/-! ### One-segment inequality for semiconvex functions -/

section Segment

variable {P : Type*} [Fintype P]

/-- One-sided step for `le_max_endpoints_of_isSemiconvexOn`: if `t + ε (t - s)` stays in `[0, 1]`
for `ε ∈ (0, 1]`, then `g (x + t • d)` is at most `g (x + s • d) + L / 2 (s - t)² ∑ d²`. -/
private theorem le_endpoint_of_isSemiconvexOn {L : ℝ} {g : (P → ℝ) → ℝ} {s₀ : Set (P → ℝ)}
    (hg : IsSemiconvexOn L g s₀) {x d : P → ℝ} {t s : ℝ}
    (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • d ∈ s₀)
    (hmax : ∀ τ ∈ Set.Icc (0 : ℝ) 1, g (x + τ • d) ≤ g (x + t • d))
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hfar : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, t + ε * (t - s) ∈ Set.Icc (0 : ℝ) 1) :
    g (x + t • d) ≤ g (x + s • d) + L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2 := by
  have key : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, g (x + t • d) - g (x + s • d) ≤
      (1 + ε) * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hpos : 0 < 1 + ε := by linarith
    obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = t + ε * (t - s) := ⟨_, rfl⟩
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := by rw [hτdef]; exact hfar ε hε
    have hw : ε / (1 + ε) + 1 / (1 + ε) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hpos.ne']
      ring
    have hcomb : (ε / (1 + ε)) • (x + s • d) + (1 / (1 + ε)) • (x + τ • d) = x + t • d := by
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hτdef]
      field_simp
      ring
    have hconv := hg.2 (hseg s hs) (hseg τ hτ) (div_nonneg hε0.le hpos.le)
      (div_nonneg zero_le_one hpos.le) hw
    rw [hcomb] at hconv
    have hcoord : ∑ a, (ε / (1 + ε) * (x a + s * d a) ^ 2 + 1 / (1 + ε) * (x a + τ * d a) ^ 2
        - (x a + t * d a) ^ 2) = ε * (s - t) ^ 2 * ∑ a, d a ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hτdef]
      field_simp
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      at hcoord
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconv
    have hB : g (x + τ • d) ≤ g (x + t • d) := hmax τ hτ
    have hw2 : 1 / (1 + ε) * g (x + τ • d) ≤ 1 / (1 + ε) * g (x + t • d) :=
      mul_le_mul_of_nonneg_left hB (div_nonneg zero_le_one hpos.le)
    have hC : (ε / (1 + ε) + 1 / (1 + ε)) * g (x + t • d) = g (x + t • d) := by
      rw [hw, one_mul]
    have hL2 : L / 2 * (ε / (1 + ε) * ∑ a, (x a + s * d a) ^ 2 +
        1 / (1 + ε) * ∑ a, (x a + τ * d a) ^ 2 - ∑ a, (x a + t * d a) ^ 2) =
        L / 2 * (ε * (s - t) ^ 2 * ∑ a, d a ^ 2) := by
      rw [hcoord]
    have hwC : ε / (1 + ε) * (g (x + t • d) - g (x + s • d)) ≤
        ε * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2) := by
      linarith [hconv, hw2, hC, hL2]
    have h3 : ε * (g (x + t • d) - g (x + s • d)) ≤
        ε * ((1 + ε) * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2)) := by
      calc ε * (g (x + t • d) - g (x + s • d))
          = (1 + ε) * (ε / (1 + ε) * (g (x + t • d) - g (x + s • d))) := by
            field_simp
        _ ≤ (1 + ε) * (ε * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2)) :=
            mul_le_mul_of_nonneg_left hwC hpos.le
        _ = ε * ((1 + ε) * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2)) := by ring
    exact le_of_mul_le_mul_left h3 hε0
  have htend : Filter.Tendsto (fun ε : ℝ => (1 + ε) * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2))
      (𝓝[>] 0) (𝓝 (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2)) := by
    have hc : Continuous fun ε : ℝ => (1 + ε) * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2) := by
      fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g (x + t • d) - g (x + s • d) ≤
      (1 + ε) * (L / 2 * (s - t) ^ 2 * ∑ a, d a ^ 2) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε using key ε hε
  have hlim := ge_of_tendsto htend hev
  linarith

/-- **One-segment step for a semiconvex function.** If `x + s • d` (`0 < s < 1`) maximizes `g`
along the segment `{x + τ • d | τ ∈ [0, 1]} ⊆ s₀`, and `g` is `L`-semiconvex on `s₀`, then at
least one endpoint of the segment achieves `g(x + s • d) - (L / 2) * min s (1 - s) ^ 2 * ‖d‖²`. -/
theorem le_max_endpoints_of_isSemiconvexOn {L : ℝ} {g : (P → ℝ) → ℝ} {s₀ : Set (P → ℝ)}
    (hg : IsSemiconvexOn L g s₀) {x d : P → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • d ∈ s₀)
    (hmax : ∀ τ ∈ Set.Icc (0 : ℝ) 1, g (x + τ • d) ≤ g (x + t • d)) :
    g (x + t • d) ≤ max (g x) (g (x + d)) + L / 2 * min t (1 - t) ^ 2 * ∑ a, d a ^ 2 := by
  obtain ⟨ht0, ht1⟩ := ht
  rcases le_total t (1 - t) with h | h
  · have hfar : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, t + ε * (t - 0) ∈ Set.Icc (0 : ℝ) 1 := fun ε hε =>
      ⟨by nlinarith [mul_nonneg hε.1.le ht0.le],
        by nlinarith [mul_nonneg (sub_nonneg.2 hε.2) ht0.le]⟩
    have hle := le_endpoint_of_isSemiconvexOn hg hseg hmax (s := 0) ⟨le_rfl, zero_le_one⟩ hfar
    have h0 : x + (0 : ℝ) • d = x := by simp
    rw [h0, show (0 - t) ^ 2 = t ^ 2 by ring] at hle
    rw [min_eq_left h]
    linarith [le_max_left (g x) (g (x + d))]
  · have hfar : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, t + ε * (t - 1) ∈ Set.Icc (0 : ℝ) 1 := fun ε hε =>
      ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hε.2) (sub_nonneg.2 ht1.le)],
        by nlinarith [mul_nonneg hε.1.le (sub_nonneg.2 ht1.le)]⟩
    have hle := le_endpoint_of_isSemiconvexOn hg hseg hmax (s := 1) ⟨zero_le_one, le_rfl⟩ hfar
    have h1 : x + (1 : ℝ) • d = x + d := by simp
    rw [h1] at hle
    rw [min_eq_right h]
    linarith [le_max_right (g x) (g (x + d))]

end Segment

end Percolation
