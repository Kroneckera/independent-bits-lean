/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Lattice.Phase.Constants
public import Percolation.Lattice.SupportingTilt
public import Percolation.Lattice.WulffShape

/-!
# Statements on bond percolation on `ℤ^d`

Outline: `GUIDE.md` §12.16.

The main theorems on the nearest-neighbour lattice, recorded as `def … : Prop`, without proofs. The
definitions (`τ`, `θ`, `p_c`, `π`, the decay rate `ξ`, the inverse correlation length `λ`, and
`B = 2 + 1 / p + 1 / λ`) are in `Percolation.Lattice.Defs`.

* `SharpPhaseTransition`: exponential decay below `p_c`, the mean-field lower bound above it, and
  `1 / (2 d - 1) ≤ p_c ≤ 39 / 40` for `d ≥ 2`.
* `ContinuousPhaseTransition`: for `d ≥ 2`, an alternative for the one-arm probability at one scale,
  which characterizes the supercritical phase; polynomial decay at `p_c`; `θ(p_c) = 0`, and `θ` is
  continuous at `p_c`.
* `NearestNeighbourMaximum`: for biases in `(0, 1)`, also at and above `p_c`, the site `0` is
  connected to `eᵢ` with a strictly larger probability than to any other site `x ≠ ± eᵢ` with
  `x i ≠ 0`, with an explicit gap.
* `UniformSubcriticalEstimates`: bounds for the two-point function with explicit constants that hold
  in the whole subcritical phase and depend on the bias only through `B`.
* `OrnsteinZernikeAxis`: the asymptotics of the two-point function near a coordinate axis.
* `PhaseByPairInequalities`: `p = 0` or `p ≥ p_c` holds exactly when, at every placement of finitely
  many labels, one of `m` explicit inequalities between pair probabilities holds.
* `OrnsteinZernikeAllDirections`: the Ornstein–Zernike expansion in all directions, together with
  the strict convexity of the Wulff ball `{v | wulffDecayNorm p v ≤ 1}`.
-/

@[expose] public section

open scoped fwdDiff

namespace Percolation

open Percolation.Lattice

/-- **The phase transition is sharp** (Menshikov; Aizenman and Barsky; the lower bound in this form
is due to Duminil-Copin and Tassion). In dimension `d ≥ 1` the one-arm probability decays
exponentially at every bias below `p_c`, and `θ(p) ≥ (p - p_c) / (p (1 - p_c))` for `p ≥ p_c` if
`p_c < 1`. (For `d = 1` we have `p_c = 1`, and the second clause is empty: the quotient is `0 / 0`,
which is `0` in Lean.) For `d ≥ 2` the critical bias satisfies `1 / (2 d - 1) ≤ p_c ≤ 39 / 40`. -/
def SharpPhaseTransition : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ p < criticalBias d, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, armProb d p n ≤ Real.exp (-(c * n))) ∧
    (∀ p, criticalBias d ≤ p →
      (p - criticalBias d : ℝ) / (p * (1 - criticalBias d)) ≤ percProb d p) ∧
    (2 ≤ d → 1 / (2 * d - 1 : ℝ) ≤ criticalBias d ∧ (criticalBias d : ℝ) ≤ 39 / 40)

/-- **The phase transition is continuous.** For every dimension `d ≥ 2` there are natural numbers
`A ≥ 1` and `C` with the following properties.

* *An alternative at one scale:* at every bias `p ∈ [0, 1]` and for every `n`,
  `n π(n) ^ A ≤ C` or `π(n) ^ (d A) ≤ C θ(p)`.
* `p > p_c` holds exactly when `n π(n) ^ A > C` for some `n`.
* At `p_c` the one-arm probability decays at least like a power: `π(n) ≤ (C / n) ^ (1 / A)` for
  `n ≥ 1`.
* `θ(p_c) = 0`, and `θ` is continuous at `p_c`.

The polynomial decay at `p_c` is due to Feng (arXiv:2612.24674, Theorem 1) and, independently, to
Demin for `d ≥ 3`; for `d = 2` it is classical. That `θ(p_c) = 0` is due to Harris and Kesten for
`d = 2`, to Hara and Slade and to Fitzner and van der Hofstad for `d ≥ 11`; for `3 ≤ d ≤ 10` it was
first proved in 2026. -/
def ContinuousPhaseTransition : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ A C : ℕ, 0 < A ∧
    (∀ (p : unitInterval) (n : ℕ),
      n * armProb d p n ^ A ≤ C ∨ armProb d p n ^ (d * A) ≤ C * percProb d p) ∧
    (∀ p : unitInterval, criticalBias d < p ↔ ∃ n : ℕ, C < n * armProb d p n ^ A) ∧
    (∀ n : ℕ, 0 < n → armProb d (criticalBias d) n ≤ (C / n : ℝ) ^ (1 / A : ℝ)) ∧
    percProb d (criticalBias d) = 0 ∧ ContinuousAt (percProb d) (criticalBias d)

/-- **Nearest neighbours maximize the connection probability.** Let the bonds of `ℤ^d` in the
direction `j` be open with probability `q j < 1`, and let `q i > 0`. For every site `x` with
`x i ≠ 0` other than `± eᵢ`, the site `0` is connected to `eᵢ` with a larger probability than to
`x`; the difference is at least `q i / (1 - q i) ∏ j, (1 - q j) ^ 4`. -/
def NearestNeighbourMaximum : Prop :=
  ∀ (d : ℕ) (q : Fin d → unitInterval), (∀ j, q j < 1) → ∀ i, 0 < q i →
    ∀ x : Site d, x i ≠ 0 → x ≠ step i → x ≠ -step i →
      (network d).connProb (fun e => q e.2) 0 x + q i / (1 - q i) * ∏ j, (1 - q j : ℝ) ^ 4 ≤
        (network d).connProb (fun e => q e.2) 0 (step i)

/-- **Estimates that are uniform in the subcritical phase.** Let `d ≥ 1`, `0 < p < p_c` and
`B = 2 + 1 / p + 1 / λ`.

* The logarithm of the two-point function differs from the decay rate by at most a logarithm of the
  distance: `0 ≤ -ln τ(0, x) - ξ(x) ≤ 12 d³ ln (B (1 + ‖x‖))`.
* Let `t` be a supporting tilt of `ξ` at `x ≠ 0`, where `‖x‖ ≥ exp (B ^ C)` with
  `C = (d + 9) (4 d² + 12 d + 12 + k)`. In the box of radius `√‖x‖` around `x` all pure differences
  of order `k` of the tilted two-point function `z ↦ e^{t ⬝ z} τ(0, z)` are at most
  `‖x‖ ^ (-k / 5)`. A supporting tilt exists at every site (`exists_isSupportingTilt`). -/
def UniformSubcriticalEstimates : Prop :=
  ∀ (d : ℕ) (p : unitInterval), 0 < d → 0 < p → p < criticalBias d →
    (∀ x : Site d, 0 ≤ -Real.log (twoPoint p 0 x) - decayRate p x ∧
      -Real.log (twoPoint p 0 x) - decayRate p x ≤
        12 * d ^ 3 * Real.log (subcriticalScale d p * (1 + supNorm x))) ∧
    ∀ (x : Site d) (t : Fin d → ℝ), x ≠ 0 → IsSupportingTilt p x t → ∀ (k : ℕ) (i : Fin d),
      Real.exp (subcriticalScale d p ^ ((d + 9) * (4 * d ^ 2 + 12 * d + 12 + k))) ≤ supNorm x →
      ∀ y : Site d, (supNorm (y - x) : ℝ) ≤ √(supNorm x) →
        |Δ_[step i]^[k] (fun z : Site d => Real.exp (∑ j, t j * z j) * twoPoint p 0 z) y| ≤
          (supNorm x : ℝ) ^ (-(k : ℝ) / 5)

/-- **Ornstein–Zernike decay near an axis.** For `d ≥ 2` and `0 < p < p_c` there are `A, V > 0` and
`C` such that, for every coordinate direction `i`, every `n ≥ 1` and every site `y` with `y i = 0`,
the number `n ^ ((d - 1) / 2) e ^ (λ n) τ(0, n eᵢ + y)` differs from
`A exp (-|y|² / (2 V n))` by at most `C / n`. The bound is uniform in `y`; it determines the
two-point function up to a factor close to `1` where the Gaussian term is much larger than
`C / n`. -/
def OrnsteinZernikeAxis : Prop :=
  ∀ (d : ℕ) (p : unitInterval), 2 ≤ d → 0 < p → p < criticalBias d →
    ∃ A V C : ℝ, 0 < A ∧ 0 < V ∧ ∀ (i : Fin d) (n : ℕ), 0 < n → ∀ y : Site d, y i = 0 →
      |(n : ℝ) ^ (((d : ℝ) - 1) / 2) *
          (Real.exp (invCorrLength d p * n) * twoPoint p 0 (n • step i + y)) -
        A * Real.exp (-(∑ j, (y j : ℝ) ^ 2) / (2 * V * n))| ≤ C / n

/-- **The phase is recognized by inequalities between pair probabilities.** Let `d ≥ 2`. The
constants `m = phaseLength d`, `a = biasExp d`, `b = valueExp d` and `1 / c = phaseConst d` are
explicit functions of the dimension. At a bias `p ∈ [0, 1]` the following holds for all sites
`x, y, U₀, …, U_m` exactly when `p = 0` or `p ≥ p_c`: with `z = τ(x, y)` and
`ρ = z (1 - z) / (2 d)`, some `j < m` satisfies `c ρ ^ a τ(U_j, U_{j+1}) ^ b ≤ τ(U₀, U_m)`. The
constants are far too large for a computation; no practical size is claimed. -/
def PhaseByPairInequalities : Prop :=
  ∀ (d : ℕ) (p : unitInterval), 2 ≤ d →
    ((∀ (x y : Site d) (U : ℕ → Site d), ∃ j < phaseLength d,
      (twoPoint p x y * (1 - twoPoint p x y) / (2 * d)) ^ biasExp d *
          twoPoint p (U j) (U (j + 1)) ^ valueExp d / phaseConst d ≤
        twoPoint p (U 0) (U (phaseLength d))) ↔ p = 0 ∨ criticalBias d ≤ p)

/-- **Ornstein–Zernike decay in all directions, with strictly convex Wulff ball.** For every `d ≥ 2`
there is `C ∈ ℕ` such that, for every bias `0 < p < p_c`, the closed unit ball
`{v | wulffDecayNorm p v ≤ 1}` is strictly convex, and the conclusion of
`Percolation.Lattice.ornsteinZernike_allDirections` holds with this `C`. -/
def OrnsteinZernikeAllDirections : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ C : ℕ, ∀ p : unitInterval, 0 < p → p < criticalBias d →
      let E := Real.exp (subcriticalScale d p ^ C)
      StrictConvex ℝ {v : Fin d → ℝ | wulffDecayNorm p v ≤ 1} ∧
      AnalyticOnNhd ℝ (wulffDecayNorm p) {v : Fin d → ℝ | v ≠ 0} ∧
      (∀ v : Fin d → ℝ, ‖v‖ = 1 → (∀ k ≤ 3, ‖iteratedFDeriv ℝ k (wulffDecayNorm p) v‖ ≤ E) ∧
        ∀ h : Fin d → ℝ, ∑ i, v i * h i = 0 →
          E⁻¹ * ∑ i, h i ^ 2 ≤ iteratedFDeriv ℝ 2 (wulffDecayNorm p) v ![h, h]) ∧
      ∃ a₀ a₁ : (Fin d → ℝ) → ℝ,
        (∀ r : ℝ, 0 < r → ∀ v, a₀ (r • v) = a₀ v ∧ a₁ (r • v) = r⁻¹ * a₁ v) ∧
        ContDiffOn ℝ 2 a₀ {v | v ≠ 0} ∧ ContDiffOn ℝ 2 a₁ {v | v ≠ 0} ∧
        (∀ v, ‖v‖ = 1 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k a₀ v‖ ≤ E ∧
          ‖iteratedFDeriv ℝ k a₁ v‖ ≤ E) ∧
        ∀ x : Site d, E ≤ (supNorm x : ℝ) →
          |Real.log (twoPoint p 0 x) + decayRate p x +
            ((d - 1 : ℝ) / 2) * Real.log (decayRate p x) -
            a₀ (fun i => x i) - a₁ (fun i => x i)| ≤ E / (supNorm x : ℝ) ^ 2

end Percolation
