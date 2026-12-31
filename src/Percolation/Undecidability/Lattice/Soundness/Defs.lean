/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Percolation.Lattice.Clock

/-!
# The reader: its labels, its readings and its tests

Outline: `GUIDE.md` §10.13.

The reader is a list of real inequalities between values of the two-point function at finitely many
labels on `ℤ^d`. Its labels (`Lattice.Reader`) are two clocks, a grid `P_z` with the origin
`O = P_0`, `d` pairs of probes `Y_i`, `Y_i'`, and one label `V_j` for each unknown `j`. No label is
tied to a prescribed site.

* `Reader.ratio`: the reading `R_i(V) = τ(Y_i', V) / τ(Y_i, V)` of the probe `i` at a site `V`.
* `Reader.slope`: the matrix `A_{ij} = R_i(P_{e_j}) - R_i(O)` of the increments on the grid.
* `Reader.value`: the coordinate `q_j = (A⁻¹ (R_i(V_j) - R_i(O))_i)_0` that the reader assigns to
  the label `V_j`.
* `Reader.time`: the time `S` of the second clock, the scale of all other tests.
* `Reader.Accepts`: the tests. Both clocks are accepted; the time of the first clock, the time of
  the second clock and the distances from `O` to the probes grow in this order; `z ↦ R_i(P_z)` is
  affine up to `e^{-J S}`; `A` is invertible with an inverse of size at most `e^{K S}`; the labels
  `V_j` are at a logarithmic distance less than `δ S` from `O`. The rates are `J = 12 / (d - 1)`
  (`Reader.fitRate`), `K = 10 / (d - 1)` (`Reader.slopeRate`) and `δ = 1 / (8 (d - 1))`
  (`Reader.rangeRate`).
* `Reader.IsShort`: the steps of the grid and the pairs of probes have length at most `L`.

If the probes were at infinity and the grid were the standard one, `R_i` would be affine on the
whole lattice, and `q_j` the first coordinate of `V_j`. The soundness theorem says that the tests
force this approximately, up to an unknown change of coordinates with a bounded denominator.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-- The labels of the reader on `ℤ^d`, with one label for each unknown `j : σ`. -/
structure Reader (d : ℕ) (σ : Type*) where
  /-- The first clock. -/
  clock₁ : Clock d
  /-- The second clock; its time is the scale of the tests. -/
  clock₂ : Clock d
  /-- The labels `P_z` of the grid; only the points `z ∈ {0, …, l}^d` are used. -/
  grid : (Fin d → ℕ) → Site d
  /-- The probes `Y_i`. -/
  probe : Fin d → Site d
  /-- The second probes `Y_i'`, close to `Y_i`. -/
  probe' : Fin d → Site d
  /-- The labels `V_j` of the unknowns. -/
  var : σ → Site d

namespace Reader

/-- The rate `J = 12 / (d - 1)`: the readings are affine on the grid up to `e^{-J S}`. -/
def fitRate (d : ℕ) : ℚ := 12 / (d - 1)

/-- The rate `K = 10 / (d - 1)`: the inverse of the matrix of increments is at most `e^{K S}`. -/
def slopeRate (d : ℕ) : ℚ := 10 / (d - 1)

/-- The rate `δ = 1 / (8 (d - 1))`: the labels of the unknowns are at a logarithmic distance less
than `δ S` from the origin. -/
def rangeRate (d : ℕ) : ℚ := 1 / (8 * (d - 1))

variable {σ : Type*} (p : unitInterval) (a : Reader d σ)

/-- The origin `O = P_0`. -/
def origin : Site d := a.grid 0

/-- The reading `R_i(V) = τ(Y_i', V) / τ(Y_i, V)` of the probe `i` at the site `V`. -/
noncomputable def ratio (i : Fin d) (V : Site d) : ℝ :=
  twoPoint p (a.probe' i) V / twoPoint p (a.probe i) V

/-- The increments `A_{ij} = R_i(P_{e_j}) - R_i(O)` of the readings on the grid. -/
noncomputable def slope : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => a.ratio p i (a.grid (Pi.single j 1)) - a.ratio p i a.origin

/-- Unfolding of `Reader.ratio`. -/
theorem ratio_def (i : Fin d) (V : Site d) :
    a.ratio p i V = twoPoint p (a.probe' i) V / twoPoint p (a.probe i) V :=
  rfl

/-- The entries of `Reader.slope`. -/
theorem slope_apply (i j : Fin d) :
    a.slope p i j = a.ratio p i (a.grid (Pi.single j 1)) - a.ratio p i a.origin :=
  rfl

/-- Unfolding of `Reader.origin`. -/
theorem origin_def : a.origin = a.grid 0 :=
  rfl

/-- The steps of the grid `{0, …, l}^d` and the pairs of probes have length at most `L`. -/
structure IsShort (l L : ℕ) : Prop where
  /-- The two probes of a pair are at distance at most `L`. -/
  probe_le : ∀ i, supNorm (a.probe' i - a.probe i) ≤ L
  /-- The steps of the grid have length at most `L`. -/
  grid_le : ∀ z : Fin d → ℕ, (∀ i, z i ≤ l) → ∀ j, z j < l →
    supNorm (a.grid (z + Pi.single j 1) - a.grid z) ≤ L

variable [NeZero d]

/-- The value `q_j = (A⁻¹ (R_i(V_j) - R_i(O))_i)_0` that the reader assigns to the unknown `j`. -/
noncomputable def value (j : σ) : ℝ :=
  ((a.slope p)⁻¹.mulVec fun i => a.ratio p i (a.var j) - a.ratio p i a.origin) 0

/-- The time `S` of the second clock, the scale of the tests. -/
noncomputable def time : ℝ := a.clock₂.time p

/-- Unfolding of `Reader.value`. -/
theorem value_def (j : σ) : a.value p j =
    ((a.slope p)⁻¹.mulVec fun i => a.ratio p i (a.var j) - a.ratio p i a.origin) 0 :=
  rfl

/-- Unfolding of `Reader.time`. -/
theorem time_def : a.time p = a.clock₂.time p :=
  rfl

/-- **The tests of the reader.** Here `1 / w` bounds the scale `B(p)`, the clocks have the side `m`
and the grid the side `l`, `M` is the factor in the comparison of the scales, and `H` bounds the
coefficients of the arithmetic test, which is not a part of this list. -/
structure Accepts (w : ℝ) (m l M H : ℕ) : Prop where
  /-- The first clock is accepted. -/
  clock₁ : a.clock₁.Accepts p m
  /-- The second clock is accepted. -/
  clock₂ : a.clock₂.Accepts p m
  /-- The time of the first clock is large. -/
  log_lt_time₁ : M * Real.log (2 / w) < a.clock₁.time p
  /-- The time of the second clock exceeds the distances in the first clock. -/
  logDist_add_log_lt_time : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ m) →
    logDist p (a.clock₁.sensor i s) (a.clock₁.grid z) + M * Real.log (2 * H / w) < a.time p
  /-- The probes are farther from the origin than the distances in the second clock. -/
  logDist_lt_logDist_probe : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ m) → ∀ j,
    logDist p (a.clock₂.sensor i s) (a.clock₂.grid z) < logDist p a.origin (a.probe j)
  /-- The labels of the grid are distinct. -/
  grid_injOn : Set.InjOn a.grid {z | ∀ i, z i ≤ l}
  /-- The matrix of the increments is invertible. -/
  det_slope_ne_zero : (a.slope p).det ≠ 0
  /-- The inverse of the matrix of the increments is not too large. -/
  abs_inv_slope_lt : ∀ i j, |(a.slope p)⁻¹ i j| < Real.exp (slopeRate d * a.time p)
  /-- The readings are nearly affine on the grid. -/
  abs_ratio_sub_lt : ∀ (i : Fin d) (z : Fin d → ℕ), (∀ j, z j ≤ l) →
    |a.ratio p i (a.grid z) - a.ratio p i a.origin - ∑ j, a.slope p i j * z j| <
      Real.exp (-(fitRate d * a.time p))
  /-- The labels of the unknowns are close to the origin. -/
  logDist_var_lt : ∀ j, logDist p a.origin (a.var j) < rangeRate d * a.time p

end Reader

end Percolation.Lattice
