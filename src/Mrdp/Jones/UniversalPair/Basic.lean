/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Jones's universal pair `(58, 4)`: the data and the system (D1)–(D37)

This file sets up §5 of J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47
(1982), 549–571 (pp. 567–570), for one recursively enumerable set given by a representation
`x ∈ W ↔ ∃ z₁ … z_ν, P(x, z₁, …, z_ν) = 0` of total degree at most `4`.

* `Mrdp.Jones.UniversalPair.Setup` collects the representation, Jones's integers `P_α` of (3.5)
  and the number `z = 2 ^ p > 1 + max |P_α|` of (4.1); from them come the constants
  `B₁ = 5 ^ (ν + 1)` of Lemma 2.26 and the index constants `u`, `y` of (4.1).
* `Mrdp.Jones.UniversalPair.Sol` is a candidate value of the `36` unknowns that §5 keeps: of
  Jones's `53` variables, `17` (`A, b, C, D₀, M₁, Q, V, W, N₁, N₂, N₃, S₁, S₂, S₃, T₁, T₂, T₃`)
  are eliminated by substitution (p. 570); here they are functions of a `Sol` (`Sol.A`, `Sol.b`,
  …).
* `Setup.CodePart` is the code part (D1)–(D18) and `Setup.PellPart` the Pell part (D3)–(D5),
  (D19)–(D37); `Setup.Holds` is their conjunction.

Corrections to the printed system (see `Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq`):
(D33) is read `E = iC²`, (D37) is read `I² = (G² − 1)H² + 1`. The rational inequality (D21)
`(C/K − Y)² < 1/4` is stated as `4 (C − KY)² < K²`. Jones calls `c, e, g, l, m, t` positive;
only nonnegativity is used (and `g` may vanish), so only `ε, λ, h, s, w, φ, Δ, α, γ, i, j, o`
are required to be positive. All unknowns are natural numbers except that the eliminated
`D₀, M₁, S₃, T₁, T₂, T₃` are integer expressions.
-/

@[expose] public section

open Finset

namespace Mrdp.Jones.UniversalPair

/-- The data of Jones (1982), §4–§5, for one set: a representation `P(x, z₁, …, z_ν)` of total
degree at most `4` with `ν ≥ 1` (variable `0` is `x`), Jones's integers `P_α` of (3.5) in the
homogeneous indexing of `MvPolynomial.factorial_mul_eval_eq_sum_piAntidiag`, and the exponent
`p` of `z = 2 ^ p`, with `z > 1 + |P_α|` for every `α` ((4.1)). -/
structure Setup where
  /-- The number `ν` of unknowns of the representation. -/
  ν : ℕ
  /-- There is at least one unknown. -/
  one_le_ν : 1 ≤ ν
  /-- The representing polynomial `P(x, z₁, …, z_ν)`; variable `0` is `x`. -/
  P : MvPolynomial (Fin (ν + 1)) ℤ
  /-- Jones's integers `P_α` of (3.5). -/
  Pc : (Fin (ν + 2) → ℕ) → ℤ
  /-- Jones's (3.5): `4! P(z) = ∑* c_α P_α z ^ α`. -/
  coding : ∀ z : Fin (ν + 1) → ℤ, ((4 : ℕ).factorial : ℤ) * MvPolynomial.eval z P =
    ∑ α ∈ univ.piAntidiag 4, (Nat.multinomial univ α : ℤ) * Pc α * ∏ k : Fin (ν + 1), z k ^ α k.succ
  /-- The exponent of Jones's `z = 2 ^ p` of (4.1). -/
  p : ℕ
  /-- Jones's (4.1): `z = 2 ^ p` exceeds `|P_α| + 1` for every `α`. -/
  abs_Pc_add_one_lt : ∀ α ∈ univ.piAntidiag 4, |Pc α| + 1 < 2 ^ p

namespace Setup

variable (d : Setup)

/-- Jones's `z = 2 ^ p` of (4.1). -/
def z : ℕ := 2 ^ d.p

/-- Jones's `B₁ = (δ + 1) ^ (ν + 1)` with `δ = 4` (Lemma 2.26 as used in §5). -/
def B₁ : ℕ := 5 ^ (d.ν + 1)

/-- The exponent `e(α) = i₀ + 5 i₁ + ⋯ + 5 ^ ν i_ν` of the multi-index `α` ((3.10), (4.6)). -/
def expo (α : Fin (d.ν + 2) → ℕ) : ℕ := ∑ k : Fin (d.ν + 1), α k.succ * 5 ^ (k : ℕ)

/-- The base-`2z` digit `z + P_α` of the index constant `y` ((4.1)); it lies in `(0, 2z)`. -/
def digit (α : Fin (d.ν + 2) → ℕ) : ℕ := ((d.z : ℤ) + d.Pc α).toNat

/-- Jones's index constant `u = ∑_{i=1}^ν (2z) ^ 5 ^ i` of (4.1). -/
def u : ℕ := ∑ k : Fin d.ν, (2 * d.z) ^ 5 ^ ((k : ℕ) + 1)

/-- Jones's index constant `y = ∑* (z + P_α) (2z) ^ (B₁ - e(α))` of (4.1). -/
def y : ℕ := ∑ α ∈ univ.piAntidiag 4, d.digit α * (2 * d.z) ^ (d.B₁ - d.expo α)

end Setup

/-- A candidate value of the `36` unknowns that Jones's §5 keeps after eliminating `17` of its
`53` variables by substitution (p. 570). The positive unknowns `ε, λ, h, …` are stored as natural
numbers; their positivity is part of `Setup.CodePart` and `Setup.PellPart`. -/
structure Sol where
  /-- The base `B` of the code ((D2)). -/
  B : ℕ
  /-- `C₁ = ψ_A(B₁)` ((D4), (D5)). -/
  C₁ : ℕ
  /-- `D = χ_A(B′)` ((D30), (D32)). -/
  D : ℕ
  /-- `D₁ = χ_A(B₁)` ((D3), (D4)). -/
  D₁ : ℕ
  /-- `E = iC²` ((D33)). -/
  E : ℕ
  /-- `F` of (D34). -/
  F : ℕ
  /-- `G` of (D35). -/
  G : ℕ
  /-- `H` of (D36). -/
  H : ℕ
  /-- `I` of (D31), (D37). -/
  I : ℕ
  /-- `K` of (D20)–(D22). -/
  K : ℕ
  /-- `M = RY` ((D23)). -/
  M : ℕ
  /-- `N = N₁ N₂ N₃` ((D17)). -/
  N : ℕ
  /-- `P = 2M²U` ((D19)). -/
  P : ℕ
  /-- `R` of (D18). -/
  R : ℕ
  /-- `S` of (D16). -/
  S : ℕ
  /-- `T` of (D16). -/
  T : ℕ
  /-- `U = N²w` ((D26)). -/
  U : ℕ
  /-- `Y = N²s` ((D27)). -/
  Y : ℕ
  /-- The code `c = 1 + xB + g` ((D6)). -/
  c : ℕ
  /-- `e`, the base-`B` reading of `y` ((D10)). -/
  e : ℕ
  /-- `g`, the code of `z₁, …, z_ν` ((D6)). -/
  g : ℕ
  /-- `h` of (D22). -/
  h : ℕ
  /-- `i` of (D33). -/
  i : ℕ
  /-- `j` of (D36). -/
  j : ℕ
  /-- `l`, the base-`B` reading of `u` ((D9)). -/
  l : ℕ
  /-- `m` of (D10). -/
  m : ℕ
  /-- `o` of (D31). -/
  o : ℕ
  /-- `s` of (D27). -/
  s : ℕ
  /-- `t` of (D9). -/
  t : ℕ
  /-- `w` of (D26), (D28). -/
  w : ℕ
  /-- `α` of (D3). -/
  α : ℕ
  /-- `Δ` of (D5). -/
  Δ : ℕ
  /-- `γ` of (D30). -/
  γ : ℕ
  /-- Jones's `λ` of (D7). -/
  lam : ℕ
  /-- `φ` of (D25). -/
  φ : ℕ
  /-- `ε` of (D1). -/
  ε : ℕ

namespace Sol

variable (v : Sol) (x : ℕ)

/-- (D1): the bound `b = ε + x`. -/
def b : ℕ := v.ε + x

/-- (D7): `Q = 1 + λ (B - 1)`. -/
def Q : ℕ := 1 + v.lam * (v.B - 1)

/-- (D24): `A = M (U + 1)`. -/
def A : ℕ := v.M * (v.U + 1)

/-- (B7) and (D25): `C = B′ + C₁ + φ` with `B′ = 2R + 1`. -/
def C : ℕ := 2 * v.R + 1 + v.C₁ + v.φ

/-- (D28): `W = b w`. -/
def W : ℕ := v.b x * v.w

/-- (D11): the mask `M₁ = Q - 1 - (b - 1) l`. -/
def M₁ : ℤ := (v.Q : ℤ) - 1 - ((v.b x : ℤ) - 1) * v.l

/-- (D14): `S₂ = l + e Q`. -/
def S₂ : ℕ := v.l + v.e * v.Q

/-- (D15): `T₃ = (B - 2) Q`. -/
def T₃ : ℤ := ((v.B : ℤ) - 2) * v.Q

/-- (D15): `N₃ = 8 Q²`. -/
def N₃ : ℕ := 8 * v.Q ^ 2

end Sol

namespace Setup

variable (d : Setup) (x : ℕ) (v : Sol)

/-- (D12): `D₀ = z (λ + Q) - e` (possibly negative). -/
def D₀ : ℤ := (d.z : ℤ) * ((v.lam : ℤ) + v.Q) - v.e

/-- (D14): `T₂ = (B - 2z) λ (1 + Q)`. -/
def T₂ : ℤ := ((v.B : ℤ) - 2 * d.z) * v.lam * (1 + v.Q)

/-- (D14): `N₂ = 2 z Q²`. -/
def N₂ : ℕ := 2 * d.z * v.Q ^ 2

/-- (D15): `S₃ = -2 c ^ 4 D₀ + B λ (1 + Q)`. -/
def S₃ : ℤ := -2 * (v.c : ℤ) ^ 4 * d.D₀ v + (v.B : ℤ) * v.lam * (1 + v.Q)

/-- The code part (D1)–(D18) of Jones's §5 system, with `S₁ = g`, `T₁ = M₁`, `N₁ = Q` of (D13)
substituted. -/
def CodePart : Prop :=
  0 < v.ε ∧ 0 < v.lam ∧
  v.B = 2 * v.b x ^ 4 * (2 * d.z) ^ (d.B₁ + 1) ∧                              -- (D2)
  v.c = 1 + x * v.B + v.g ∧                                                     -- (D6)
  v.e + 2 * d.z * v.b x * v.l + 2 * d.z * v.B * v.c ^ 4 < 2 * d.z * v.Q ∧       -- (D8)
  (v.l : ℤ) = d.u + v.t * ((v.B : ℤ) - 2 * d.z) ∧                               -- (D9)
  (v.e : ℤ) = d.y + v.m * ((v.B : ℤ) - 2 * d.z) ∧                               -- (D10)
  (v.S : ℤ) = v.g + v.S₂ * v.Q + d.S₃ v * v.Q * d.N₂ v ∧                        -- (D16)
  (v.T : ℤ) = v.M₁ x + d.T₂ v * v.Q + v.T₃ * v.Q * d.N₂ v ∧                     -- (D16)
  v.N = v.Q * d.N₂ v * v.N₃ ∧                                                   -- (D17)
  (v.R : ℤ) = v.S * ((v.N : ℤ) ^ 2 - v.N) + (v.T + 1) * ((v.N : ℤ) ^ 2 - 1)     -- (D18)

/-- The Pell part (D3)–(D5), (D19)–(D37) of Jones's §5 system, with `A`, `C`, `W` and `V = 2`
substituted, (D33) and (D37) corrected and (D21) cleared of denominators. -/
def PellPart : Prop :=
  0 < v.h ∧ 0 < v.s ∧ 0 < v.w ∧ 0 < v.φ ∧ 0 < v.Δ ∧ 0 < v.α ∧ 0 < v.γ ∧
  0 < v.i ∧ 0 < v.j ∧ 0 < v.o ∧
  (v.D₁ : ℤ) = v.Q + v.C₁ * ((v.A : ℤ) - v.B) +
    v.α * (2 * v.A * v.B - (v.B : ℤ) ^ 2 - 1) ∧                                 -- (D3)
  ((v.A : ℤ) ^ 2 - 1) * v.C₁ ^ 2 + 1 = (v.D₁ : ℤ) ^ 2 ∧                         -- (D4)
  (v.C₁ : ℤ) = d.B₁ + v.Δ * ((v.A : ℤ) - 1) ∧                                   -- (D5)
  v.P = 2 * v.M ^ 2 * v.U ∧                                                     -- (D19)
  IsSquare (((v.P : ℤ) ^ 2 - 1) * v.K ^ 2 + 1) ∧                                -- (D20)
  4 * ((v.C : ℤ) - v.K * v.Y) ^ 2 < (v.K : ℤ) ^ 2 ∧                             -- (D21)
  (v.K : ℤ) = v.R + 1 + v.h * ((v.P : ℤ) - 1) ∧                                 -- (D22)
  v.M = v.R * v.Y ∧                                                             -- (D23)
  v.U = v.N ^ 2 * v.w ∧                                                         -- (D26)
  v.Y = v.N ^ 2 * v.s ∧                                                         -- (D27)
  (v.D : ℤ) = v.W x + v.C * ((v.A : ℤ) - 2) +
    v.γ * (2 * v.A * 2 - (2 : ℤ) ^ 2 - 1) ∧                                     -- (D30)
  v.I = v.D + v.o * v.F ∧                                                       -- (D31)
  (v.D : ℤ) ^ 2 = ((v.A : ℤ) ^ 2 - 1) * v.C ^ 2 + 1 ∧                           -- (D32)
  v.E = v.i * v.C ^ 2 ∧                                                         -- (D33)
  (v.F : ℤ) ^ 2 = ((v.A : ℤ) ^ 2 - 1) * v.E ^ 2 + 1 ∧                           -- (D34)
  (v.G : ℤ) = v.A + (v.F : ℤ) ^ 2 * ((v.F : ℤ) ^ 2 - v.A) ∧                     -- (D35)
  v.H = 2 * v.R + 1 + v.j * v.C ∧                                               -- (D36)
  (v.I : ℤ) ^ 2 = ((v.G : ℤ) ^ 2 - 1) * v.H ^ 2 + 1                             -- (D37)

/-- Jones's system (D1)–(D37) of §5, after the `17` substitutions. -/
def Holds : Prop := d.CodePart x v ∧ d.PellPart x v

end Setup

end Mrdp.Jones.UniversalPair
