/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CapCompiler.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Round
public import Mathlib.Computability.PartrecCode
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mrdp.Data.Nat.CantorPair

/-!
# The setting of the fixed-quadratic readers

The setting of the fixed-quadratic readers: the dilated excess of a rational quadratic objective
on the laws of a Boolean cube, its samples and ratios, the universal partial computable function,
Cantor addresses and the one-cap decoding value (GUIDE.md §11.1).

For a rational polynomial `f` in the atom masses of `B_m` (`MvPolynomial (Cube m) ℚ`, evaluated
by `MvPolynomial.aeval`), `A_f = capMax (aeval · f)`, `g_f(δ) = A_f(δ) - A_f(0)` and the
excess `D(δ) = g_f(δ) - δ` (`capExcess`). For a dyadic `τ > 0`, `e ∈ ℕ` and `y ∈ [0,1]`:
the sample `q_e(y) = τ (4 + y) 2^(-3e-5)` (`sampleCap`), the ratio
`R_e(y) = D(2 q_e(y)) / D(q_e(y))` (`capRatio`) on `dom R_e = {y ∈ [0,1] : D(q_e(y)) > 0}`
(`capRatioDom`). `Φ(i, n) = φ_i(n)` for the acceptable numbering of Mathlib's
`Nat.Partrec.Code` (`phi`); `⟨a, b⟩` is Cantor's pairing `Nat.cantorPair` (not Mathlib's
`Nat.pair`), `⟨i, n, r⟩ = ⟨⟨i, n⟩, r⟩` (`readAddress`), `δ_j = τ 2^(-6j-3)` (`readCap`),
`Θ = (c / x)^(1/(4M))` (`oneCapTheta`) and the value `v₂(Y)/(2M - 1) - 2j - 1` with `Y` the
integer nearest to `Θ` and `v₂ = padicValInt 2` (`oneCapValue`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set Nat.Partrec

/-! ### The dilated excess -/

/-- The excess `D(δ) = A_f(δ) - A_f(0) - δ` of a rational polynomial `f` in the atom masses,
`A_f(δ)` the maximum of `f` over the laws of `U(B_m)` with top mass at most `δ`. -/
noncomputable def capExcess {m : ℕ} (f : MvPolynomial (Cube m) ℚ) (δ : ℝ) : ℝ :=
  capMax (fun μ => MvPolynomial.aeval μ f) δ - capMax (fun μ => MvPolynomial.aeval μ f) 0 - δ

/-- The sample `q_e(y) = τ (4 + y) 2^(-3e-5)`. -/
noncomputable def sampleCap (τ : ℝ) (e : ℕ) (y : ℝ) : ℝ :=
  τ * (4 + y) * 2 ^ (-(3 * e + 5 : ℤ))

/-- The ratio `R_e(y) = D(2 q_e(y)) / D(q_e(y))`. -/
noncomputable def capRatio (D : ℝ → ℝ) (τ : ℝ) (e : ℕ) (y : ℝ) : ℝ :=
  D (2 * sampleCap τ e y) / D (sampleCap τ e y)

/-- The domain `dom R_e = {y ∈ [0,1] : D(q_e(y)) > 0}` of the ratio. -/
def capRatioDom (D : ℝ → ℝ) (τ : ℝ) (e : ℕ) : Set ℝ :=
  {y | y ∈ Icc 0 1 ∧ 0 < D (sampleCap τ e y)}

/-! ### Partial computable functions and addresses -/

/-- `Φ(i, n) = φ_i(n)`: the `i`-th partial computable function, in the acceptable numbering of
Mathlib's `Nat.Partrec.Code`, at `n`. -/
def phi (i n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Code i).eval n

/-- The address `j(i, n) = ⟨i, n, r₀⟩ = ⟨⟨i, n⟩, r₀⟩`, with Cantor's pairing. -/
def readAddress (r₀ i n : ℕ) : ℕ :=
  Nat.cantorPair (Nat.cantorPair i n) r₀

/-- The cap `δ_j = τ 2^(-6j-3)` read at the address `j`. -/
noncomputable def readCap (τ : ℝ) (j : ℕ) : ℝ :=
  τ * 2 ^ (-(6 * j + 3 : ℤ))

/-- `Θ = (c / x)^(1/(4M))`. -/
noncomputable def oneCapTheta (M : ℕ) (c : ℚ) (x : ℝ) : ℝ :=
  ((c : ℝ) / x) ^ ((4 * M : ℝ)⁻¹)

/-- The value `v₂(Y)/(2M - 1) - 2j - 1` read from `x` at the address `j`, where `Y` is the integer
nearest to `Θ = (c / x)^(1/(4M))` (`round`, halves up) and `v₂ = padicValInt 2`. -/
noncomputable def oneCapValue (M : ℕ) (c : ℚ) (j : ℕ) (x : ℝ) : ℚ :=
  (padicValInt 2 (round (oneCapTheta M c x)) : ℚ) / (2 * M - 1) - 2 * j - 1

end PosetLaws.Undecidability.Wildness
