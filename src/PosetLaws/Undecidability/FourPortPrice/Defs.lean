/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Defs
public import PosetLaws.Undecidability.Compactness.Statements
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Computability.RE

/-!
# The four-port relative price: definitions

Representations of computably enumerable sets of quadruples by homogeneous integer quadratic forms,
least heights, ramps, and the properties of the four-port relative price (GUIDE.md §11.5, §11.6).

A representation has unknowns `n₀, …, n_k`, `k ≥ 4`, and a list of homogeneous quadratic forms
with integer coefficients (`MvPolynomial (Fin (k + 1)) ℤ`, homogeneous of degree `2`; the
coefficient of the monomial `n_a n_b` is `c_ab`). A certificate of `j = (A, B, P, T) ∈ ℕ⁴` is
a natural vector with `n₀ = 1`, the ports `n₁, …, n₄` equal to `j`, at which every form
vanishes; its height is `max(1, n₁, …, n_k)`, and `R_j` is the least height. `N_E` is the number
of monomials `n_a n_b` (`a ≤ b`) occurring in some form. For `j ∈ W`, a phase `l ∈ {0, 1}` and
real `t`: the ramp `γ_jl(t) = max(0, min(1, B 2^(-l) t - A, A + 2 - B 2^(-l) t))`, the labels
`P_j0 = B`, `P_j1 = P`, `M = 131076` and `π_jl(t) = P_jl² (γ_jl(t) / R_j)^M`.

* Every computably enumerable set of quadruples has a representation (`exists_representation`,
  `FourPortPrice/Representation`).
* The price (`PriceBounds`) is stated with *witness laws*: a law of `F(B_m)` at the exact cap `τ t`
  whose value is at least the bound. For every representation of `W` and every admissible dimension
  there is a polynomial with these properties (`fourPortPrice`, `FourPortPrice/Main`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset GateMachine

/-! ### Representations -/

/-- A representation of a set of natural quadruples: unknowns `n₀, …, n_k` with `k ≥ 4` and a
list of homogeneous quadratic forms with integer coefficients in them. The ports are
`n₁, …, n₄`. -/
structure Representation where
  /-- The number `k` of unknowns besides the homogenizing `n₀`. -/
  k : ℕ
  /-- There are at least the four ports. -/
  four_le : 4 ≤ k
  /-- The quadratic forms. -/
  forms : List (MvPolynomial (Fin (k + 1)) ℤ)
  /-- Every form is homogeneous of degree two. -/
  isHomogeneous : ∀ F ∈ forms, F.IsHomogeneous 2

namespace Representation

variable (E : Representation)

/-- The index `i + 1` of the port `i` among the unknowns `n₀, …, n_k`. -/
def port (i : Fin 4) : Fin (E.k + 1) :=
  Fin.castLE (by have := E.four_le; omega) i.succ

/-- `n` is a certificate of `j`: `n₀ = 1`, the ports are `j`, and every form vanishes at `n`. -/
def IsCertificate (j : Fin 4 → ℕ) (n : Fin (E.k + 1) → ℕ) : Prop :=
  n 0 = 1 ∧ (∀ i, n (E.port i) = j i) ∧
    ∀ F ∈ E.forms, MvPolynomial.eval (fun a => (n a : ℤ)) F = 0

/-- `E` represents `W`: a quadruple is in `W` exactly when it has a certificate. -/
def Represents (W : Set (Fin 4 → ℕ)) : Prop :=
  ∀ j, j ∈ W ↔ ∃ n, E.IsCertificate j n

/-- The height `max(n₀, n₁, …, n_k)` of a vector; for a certificate (`n₀ = 1`) this is
`max(1, n₁, …, n_k)`. -/
def height (n : Fin (E.k + 1) → ℕ) : ℕ :=
  univ.sup n

/-- The least height `R_j` of a certificate of `j` (`0` if `j` has none). -/
noncomputable def leastHeight (j : Fin 4 → ℕ) : ℕ :=
  sInf {h | ∃ n, E.IsCertificate j n ∧ E.height n = h}

/-- The monomials `n_a n_b` (`a ≤ b`) occurring in some form. -/
def pairs : Finset (Fin (E.k + 1) →₀ ℕ) :=
  (E.forms.map MvPolynomial.support).foldr (· ∪ ·) ∅

/-- `N_E`: the number of pairs `a ≤ b` whose monomial occurs in some form. -/
def pairCount : ℕ :=
  E.pairs.card

/-- The number of displays of the price program: `L` for `2k + N_E + 33` slots, `N_E + 23`
products and `k` registers. -/
def priceDisplays : ℕ :=
  displayCount (2 * E.k + E.pairCount + 33) (E.pairCount + 23) E.k

end Representation

/-! ### Ramps, labels and prices -/

/-- The clipped tent `max(0, min(1, x, 2 - x))`, positive exactly on `(0, 2)`. -/
noncomputable def tent (x : ℝ) : ℝ :=
  max 0 (min 1 (min x (2 - x)))

/-- The ramp `γ_jl(t) = max(0, min(1, B 2^(-l) t - A, A + 2 - B 2^(-l) t))` of
`j = (A, B, P, T)` at phase `l`. -/
noncomputable def ramp (j : Fin 4 → ℕ) (l : Fin 2) (t : ℝ) : ℝ :=
  tent ((j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0)

/-- The label `P_jl`: `B` at phase `0`, `P` at phase `1`. -/
def label (j : Fin 4 → ℕ) (l : Fin 2) : ℕ :=
  ![j 1, j 2] l

/-- The exponent `M = 131076` of the price. -/
def priceExp : ℕ :=
  131076

/-- The price `π_jl(t) = P_jl² (γ_jl(t) / R_j)^M`. -/
noncomputable def pricePi (E : Representation) (j : Fin 4 → ℕ) (l : Fin 2) (t : ℝ) : ℝ :=
  (label j l : ℝ) ^ 2 * (ramp j l t / E.leastHeight j) ^ priceExp

/-- The value `Q(t, μ)` of a polynomial in the parameter (`none`) and the atom masses. -/
noncomputable def priceEval {m : ℕ} (Q : MvPolynomial (Option (Cube m)) ℚ) (t : ℝ)
    (μ : Cube m → ℝ) : ℝ :=
  MvPolynomial.aeval (fun o : Option (Cube m) => o.elim t μ) Q

/-! ### The price -/

/-- **The four-port relative price**, as a property of a polynomial `Q`. Let `E` represent `W`, let
`d` be a dimension, and put `m = d + 15` and `τ = 2^(-d-2)`. The polynomial `Q` has total degree at
most two in `t` and the atom masses, with rational coefficients, `0 < ξ ≤ 1/32`, `C ≥ 1`, `h > 0`,
and for every `t ∈ [0,1]`:
1. some law `μ ∈ F(B_m)` with `μ_top = τ t` has `Q(t, μ) ≥ 0`;
2. for `j ∈ W` and `l ∈ {0, 1}`, some law `μ ∈ F(B_m)` with `μ_top = τ t` has
   `Q(t, μ) ≥ P_jl² min(ξ, γ_jl(t) / R_j)^M`;
3. if `μ ∈ U(B_m)` and `Q(t, μ) > 0`, then some `(j, l)` with `j ∈ W` is active at `t`
   (`γ_jl(t) > 0`) and `Q(t, μ) ≤ (1 + C / R_j) π_jl(t)`;
4. `|Q(t, μ) - Q(t', μ)| ≤ 2 h² (2^d + 1) |t - t'|` for `t' ∈ [0,1]` and every probability
   vector `μ`.

Such a `Q` exists for every admissible `d` (`fourPortPrice`). -/
structure PriceBounds (W : Set (Fin 4 → ℕ)) (E : Representation) (d : ℕ)
    (Q : MvPolynomial (Option (Cube (d + 15))) ℚ) (ξ : ℚ) (C : ℝ) (h : ℕ) : Prop where
  /-- `Q` is quadratic. -/
  totalDegree_le : Q.totalDegree ≤ 2
  /-- `ξ > 0`. -/
  xi_pos : 0 < ξ
  /-- `ξ ≤ 1/32`. -/
  xi_le : ξ ≤ 1 / 32
  /-- `C ≥ 1`. -/
  one_le_C : 1 ≤ C
  /-- `h > 0`. -/
  h_pos : 0 < h
  /-- Statement 1. -/
  exists_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ finiteImageLaws (Cube (d + 15)),
    μ ⊤ = 2 ^ (-(d + 2 : ℤ)) * t ∧ 0 ≤ priceEval Q t μ
  /-- Statement 2. -/
  exists_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ∈ W, ∀ l : Fin 2, ∃ μ ∈ finiteImageLaws (Cube (d + 15)),
    μ ⊤ = 2 ^ (-(d + 2 : ℤ)) * t ∧
    (label j l : ℝ) ^ 2 * min (ξ : ℝ) (ramp j l t / E.leastHeight j) ^ priceExp ≤
      priceEval Q t μ
  /-- Statement 3. -/
  le_of_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ closure (finiteImageLaws (Cube (d + 15))),
    0 < priceEval Q t μ → ∃ j ∈ W, ∃ l : Fin 2, 0 < ramp j l t ∧
      priceEval Q t μ ≤ (1 + C / E.leastHeight j) * pricePi E j l t
  /-- Statement 4. -/
  lipschitz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ simplex (Cube (d + 15)),
    |priceEval Q t μ - priceEval Q t' μ| ≤ 2 * h ^ 2 * (2 ^ d + 1) * |t - t'|

end PosetLaws.Undecidability.FourPortPrice
