/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Percolation.Tools.Analysis.DominantMonomial
public import Percolation.Tools.Topology.LUBFrontier
public import Tarski.RealAlgebraicGeometry.Semialgebraic.Frontier

/-!
# A logarithm at a corner

Let `Y` be a set in the plane, and let `y k` be the supremum of its vertical section at `x k > 0`.
If `y k / x k → ∞`, but `y k ≤ C x k log (1 / x k)` with `C > 0`, so that `x k → 0`, then `Y` is not
semialgebraic, even with real parameters (`not_isSemialgebraic_of_isLUB_section`): the point
`(x k, y k)` lies on the frontier of `Y`, hence in the zero set of one polynomial, and there one of
the monomials dominates all others.

In particular this holds if the supremum `f x` satisfies `c x log (1 / x) ≤ f x ≤ C x log (1 / x)`
for small `x > 0` (`not_isSemialgebraic_of_isLUB_section_of_mul_log`), and the graph of a function
with these bounds is not semialgebraic (`not_isSemialgebraic_graph_of_mul_log`).
-/

@[expose] public section

open Filter MvPolynomial Real Topology

/-- If `ℓ → ∞` and `ℓ ≤ C log (1 / x)` with `x > 0`, then `x ℓ ^ d → 0` for every `d`. -/
private theorem tendsto_mul_pow_of_le_log {ι : Type*} {l : Filter ι} {x ℓ : ι → ℝ} {C : ℝ}
    (hx : ∀ i, 0 < x i) (hℓ : Tendsto ℓ l atTop) (hC : 0 < C)
    (hle : ∀ i, ℓ i ≤ C * log (x i)⁻¹) (d : ℕ) : Tendsto (fun i => x i * ℓ i ^ d) l (𝓝 0) := by
  -- with `u = log (1 / x)`: `x = exp (-u)` and `u ≥ ℓ / C → ∞`
  set u : ι → ℝ := fun i => log (x i)⁻¹
  have hu : Tendsto u l atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (hℓ.atTop_div_const hC)
    rw [div_le_iff₀ hC, mul_comm]
    exact hle i
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hu).const_mul (C ^ d)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hℓ.eventually_ge_atTop 0] with i hi
    exact mul_nonneg (hx i).le (pow_nonneg hi d)
  · filter_upwards [hℓ.eventually_ge_atTop 0] with i hi
    calc x i * ℓ i ^ d ≤ exp (-u i) * (C * u i) ^ d := by
          rw [exp_neg, exp_log (inv_pos.2 (hx i)), inv_inv]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi (hle i) d) (hx i).le
      _ = C ^ d * (u i ^ d * exp (-u i)) := by ring

/-- **A logarithm at a corner.** Let `y k` be the supremum of the vertical section of `Y ⊆ ℝ²` at
`x k > 0`, let `y k / x k → ∞`, and let `y k ≤ C x k log (1 / x k)` with `C > 0`. Then `Y` is not
semialgebraic, even with real parameters. -/
theorem not_isSemialgebraic_of_isLUB_section {Y : Set (Fin 2 → ℝ)} {x y : ℕ → ℝ} {C : ℝ}
    (hC : 0 < C) (hx : ∀ k, 0 < x k) (hy : ∀ k, IsLUB {t | ![x k, t] ∈ Y} (y k))
    (hlim : Tendsto (fun k => y k / x k) atTop atTop)
    (hle : ∀ k, y k ≤ C * (x k * log (x k)⁻¹)) : ¬IsSemialgebraic ℝ Y := by
  intro hY
  obtain ⟨P, hP, hPY⟩ := hY.exists_frontier_subset
  have hne (k : ℕ) : {t | ![x k, t] ∈ Y}.Nonempty := by
    by_contra h
    have hub : y k - 1 ∈ upperBounds {t | ![x k, t] ∈ Y} := by
      simp [Set.not_nonempty_iff_eq_empty.1 h]
    linarith [(hy k).2 hub]
  -- the points `(x k, y k)` lie in the zero set of `P`
  have hc (a : ℝ) : Continuous fun t : ℝ => (![a, t] : Fin 2 → ℝ) :=
    continuous_pi (Fin.forall_fin_two.2 ⟨continuous_const, continuous_id⟩)
  have hzero (k : ℕ) : eval ![x k, y k] P = 0 :=
    hPY <| (hc (x k)).frontier_preimage_subset Y ((hy k).mem_frontier (hne k))
  have hxy (k : ℕ) : y k = x k * (y k / x k) := (mul_div_cancel₀ _ (hx k).ne').symm
  have hup (k : ℕ) : y k / x k ≤ C * log (x k)⁻¹ := by
    rw [div_le_iff₀ (hx k)]
    linarith [hle k]
  obtain ⟨k, hk⟩ := (eventually_eval_ne_zero_of_tendsto hP
    (Eventually.of_forall fun k => (hx k).ne') hlim
      (tendsto_mul_pow_of_le_log hx hlim hC hup)).exists
  exact hk (hxy k ▸ hzero k)

/-- **A logarithm at a corner, for functions**: if `c x log (1 / x) ≤ f x ≤ C x log (1 / x)` for
`0 < x < r` with `c, C, r > 0`, then the graph of `f` over `(0, r)` is not semialgebraic, even with
real parameters. The same holds for every set in the plane whose vertical section at each
`x ∈ (0, r)` has the supremum `f x`. -/
theorem not_isSemialgebraic_of_isLUB_section_of_mul_log {Y : Set (Fin 2 → ℝ)} {f : ℝ → ℝ}
    {c C r : ℝ} (hc : 0 < c) (hC : 0 < C) (hr : 0 < r)
    (hf : ∀ x ∈ Set.Ioo 0 r, IsLUB {t | ![x, t] ∈ Y} (f x))
    (hlow : ∀ x ∈ Set.Ioo 0 r, c * (x * log x⁻¹) ≤ f x)
    (hup : ∀ x ∈ Set.Ioo 0 r, f x ≤ C * (x * log x⁻¹)) : ¬IsSemialgebraic ℝ Y := by
  -- the points `r / (k + 2)`
  have hx (k : ℕ) : r / (k + 2 : ℝ) ∈ Set.Ioo 0 r :=
    ⟨by positivity, div_lt_self hr (by linarith [k.cast_nonneg (α := ℝ)])⟩
  refine not_isSemialgebraic_of_isLUB_section hC (fun k => (hx k).1) (fun k => hf _ (hx k)) ?_
    fun k => hup _ (hx k)
  have hlog : Tendsto (fun k : ℕ => c * log (r / (k + 2 : ℝ))⁻¹) atTop atTop := by
    refine (tendsto_log_atTop.comp ?_).const_mul_atTop hc
    simp only [inv_div]
    exact (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).atTop_div_const hr
  refine tendsto_atTop_mono (fun k => ?_) hlog
  rw [le_div_iff₀ (hx k).1]
  linarith [hlow _ (hx k)]

/-- The graph over `(0, r)` of a function `f` with `c x log (1 / x) ≤ f x ≤ C x log (1 / x)`,
`c, C, r > 0`, is not semialgebraic, even with real parameters. -/
theorem not_isSemialgebraic_graph_of_mul_log {f : ℝ → ℝ} {c C r : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hr : 0 < r) (hlow : ∀ x ∈ Set.Ioo 0 r, c * (x * log x⁻¹) ≤ f x)
    (hup : ∀ x ∈ Set.Ioo 0 r, f x ≤ C * (x * log x⁻¹)) :
    ¬IsSemialgebraic ℝ {v : Fin 2 → ℝ | v 0 ∈ Set.Ioo 0 r ∧ v 1 = f (v 0)} := by
  refine not_isSemialgebraic_of_isLUB_section_of_mul_log hc hC hr (fun x hx => ?_) hlow hup
  have : {t | ![x, t] ∈ {v : Fin 2 → ℝ | v 0 ∈ Set.Ioo 0 r ∧ v 1 = f (v 0)}} = {f x} := by
    ext t
    simp [hx.1, hx.2]
  rw [this]
  exact isLUB_singleton
