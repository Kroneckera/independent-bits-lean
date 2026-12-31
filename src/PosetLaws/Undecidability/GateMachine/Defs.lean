/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Statements
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The display gate machine: definitions

Gate programs, residual forms, readings and admissible dimensions of the display gate machine
(GUIDE.md §11.4). The machine itself is `gateMachine` (`GateMachine/Main`).

A gate program has a finite type `V` of slots, a scale slot, `k` distinct register slots other
than the scale, a list of product constraints `w c = w a * w b` and a list of rational affine
constraints `α₀ + α⋆ t + ∑ α_w w_w = 0` in a real parameter `t`. A realizable point at `t` is a
vector of `[0,1]^V` satisfying every constraint, of zero type (scale and registers zero) or of
integral type (positive scale, every register a natural multiple of it). A residual form on
`B_m` is `ρ(t, μ) = λ(μ) + α t` with a rational linear form `λ` in the atom masses.

The machine reads a slot `w` by `ℓ_w(μ) = 2^d · μ(S_w)` for a set `S_w` of words of
`B_{d+12}` (a linear form with coefficients in `{0, 2^d}`).

A dimension `d` is admissible for `L` displays if it is even, `d ≥ 4` and `4 d² L ≤ C(d, d/2)`
(`AdmissibleDim`). The machine works for every admissible dimension, not only for the least one, so
one value of `d` can be checked without a minimality argument.
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset

/-! ### Gate programs -/

/-- A rational affine constraint `c₀ + ct · t + ∑_w cw w · w_w = 0` on the slots `V` and a real
parameter `t`. -/
structure AffConstr (V : Type*) where
  /-- The constant term `α₀`. -/
  c₀ : ℚ
  /-- The coefficient `α⋆` of the parameter. -/
  ct : ℚ
  /-- The coefficient `α_w` of the slot `w`. -/
  cw : V → ℚ

/-- The value `α₀ + α⋆ t + ∑_w α_w w_w` of an affine constraint at the parameter `t` and the slot
values `w`. -/
noncomputable def AffConstr.eval {V : Type*} [Fintype V] (a : AffConstr V) (t : ℝ) (w : V → ℝ) :
    ℝ :=
  a.c₀ + a.ct * t + ∑ v, (a.cw v : ℝ) * w v

/-- A gate program with `k` registers: a scale slot, `k` distinct register slots other than the
scale, product constraints `(a, b, c)` (`w_c = w_a w_b`) and affine constraints. -/
structure GateProgram (V : Type*) (k : ℕ) where
  /-- The scale slot `x`. -/
  scale : V
  /-- The register slots `v₁, …, v_k`, distinct. -/
  reg : Fin k ↪ V
  /-- No register is the scale. -/
  reg_ne_scale : ∀ i, reg i ≠ scale
  /-- The product constraints `(a, b, c)`, read `w_c = w_a · w_b`. -/
  prods : List (V × V × V)
  /-- The affine constraints. -/
  affs : List (AffConstr V)

/-- A realizable point of the program at the parameter `t`: a vector of `[0,1]^V` satisfying
every product and affine constraint exactly, of zero type (`w_x = 0` and every register zero) or
of integral type (`w_x > 0` and every register a natural multiple of `w_x`). -/
def GateProgram.Realizable {V : Type*} [Fintype V] {k : ℕ} (G : GateProgram V k) (t : ℝ)
    (w : V → ℝ) : Prop :=
  (∀ v, w v ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ p ∈ G.prods, w p.2.2 = w p.1 * w p.2.1) ∧
    (∀ a ∈ G.affs, a.eval t w = 0) ∧
    ((w G.scale = 0 ∧ ∀ i, w (G.reg i) = 0) ∨
      (0 < w G.scale ∧ ∀ i, ∃ n : ℕ, w (G.reg i) = n * w G.scale))

/-! ### Residual forms and readings -/

/-- A residual form `ρ(t, μ) = λ(μ) + α t` on `B_m`: a rational linear form in the atom masses and
a rational slope in the parameter. -/
structure ResForm (m : ℕ) where
  /-- The coefficient of the atom mass `μ y`. -/
  lin : Cube m → ℚ
  /-- The coefficient `α` of the parameter `t`. -/
  slope : ℚ

/-- The value `∑_y λ_y μ_y + α t` of a residual form. -/
noncomputable def ResForm.eval {m : ℕ} (ρ : ResForm m) (t : ℝ) (μ : Cube m → ℝ) : ℝ :=
  ∑ y, (ρ.lin y : ℝ) * μ y + ρ.slope * t

/-- The largest absolute value `η(t, μ) = max_{ρ ∈ R} |ρ(t, μ)|` of a list of residual forms
(`0` for the empty list). -/
noncomputable def resMax {m : ℕ} (R : List (ResForm m)) (t : ℝ) (μ : Cube m → ℝ) : ℝ :=
  (R.map fun ρ => |ρ.eval t μ|).foldr max 0

/-- The reading `ℓ(μ) = 2^d · ∑_{y ∈ S} μ y` of the event `S`: the linear form with coefficient
`2^d` on `S` and `0` elsewhere. -/
noncomputable def reading {m : ℕ} (d : ℕ) (S : Finset (Cube m)) (μ : Cube m → ℝ) : ℝ :=
  2 ^ d * ∑ y ∈ S, μ y

/-- The residual form `α₀ |μ| + α⋆ t + ∑_w α_w ℓ_w(μ)` of an affine constraint, the slot `w` read
as `ℓ_w = reading d (S w)`. -/
def affForm {V : Type*} [Fintype V] {m : ℕ} (d : ℕ) (S : V → Finset (Cube m))
    (a : AffConstr V) : ResForm m where
  lin y := a.c₀ + ∑ v, a.cw v * (if y ∈ S v then (2 : ℚ) ^ d else 0)
  slope := a.ct

/-! ### The dimension -/

/-- The number of displays of the machine,
`L = k + ⌈(|V| + 9 + 62k)/12⌉ + ⌈(|P| + 9 + 60k)/4⌉`, for `nV` slots, `nP` products and `k`
registers. -/
def displayCount (nV nP k : ℕ) : ℕ :=
  k + (nV + 9 + 62 * k) ⌈/⌉ 12 + (nP + 9 + 60 * k) ⌈/⌉ 4

/-- `d` is an admissible dimension for `L` displays: `d` is even, `d ≥ 4` and
`4 d² L ≤ C(d, d/2)`. -/
def AdmissibleDim (d L : ℕ) : Prop :=
  Even d ∧ 4 ≤ d ∧ 4 * d ^ 2 * L ≤ d.choose (d / 2)

end PosetLaws.Undecidability.GateMachine
