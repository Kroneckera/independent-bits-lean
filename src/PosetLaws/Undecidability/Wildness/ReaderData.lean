/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.SamplerDefs

/-!
# What the readers know about the objective

`ReaderData` collects the facts about one quadratic objective `f` on `B_(d+15)` that samples a table
`T` (GUIDE.md §11.9). With `τ = 2^(-d-2)`, `q_e(y) = sampleCap τ e y`, the labels `N_e b`, `N_e p`
(`Record.label`) and the heights `R_{e,ρ} = [N_e b (2 S_{e,ρ} + 1)]⁴`:
* degree, `c > 0`, `0 < ξ < 1`, `C, K ≥ 1`, `A_f(0) = 0`, suprema over `F_m` equal maxima;
* flatness: `0 ≤ D(δ) ≤ K 2^(-τ/δ)` on `(0, τ]`;
* a lower bound of the excess at the caps `2^l q_e(y)` with witness laws of `F(B_m)` at the exact
  cap, and an upper bound for each law of `U(B_m)`: a law with positive excess is charged to an
  active record.

The sampler proves these facts (`exists_readerData`, `Wildness/Sampler`), and the readers prove
their statements from `ReaderData` alone.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set FourPortPrice

/-- **What the readers know about an objective** `f` on `B_(d+15)` sampling the table `T`, with
`τ = 2^(-d-2)`, constants `c, ξ, C, K` and witness sums `S e ρ` (heights
`R_{e,ρ} = [N_e b (2 S_{e,ρ} + 1)]⁴`). The dilated cap sampler gives such an objective for every
table whose tuples have a representation (`exists_readerData`). -/
structure ReaderData (T : Set (ℕ × Record)) (d : ℕ) (f : MvPolynomial (Cube (d + 15)) ℚ)
    (c ξ : ℚ) (C K : ℝ) (S : ℕ → Record → ℕ) : Prop where
  /-- `f` is quadratic. -/
  totalDegree_le : f.totalDegree ≤ 2
  /-- `c > 0`. -/
  pos : 0 < c
  /-- `ξ > 0`. -/
  xi_pos : 0 < ξ
  /-- `ξ < 1`. -/
  xi_lt_one : ξ < 1
  /-- `C ≥ 1`. -/
  one_le_C : 1 ≤ C
  /-- `K ≥ 1`. -/
  one_le_K : 1 ≤ K
  /-- `A_f(0) = 0`. -/
  capMax_zero : capMax (fun μ => MvPolynomial.aeval μ f) 0 = 0
  /-- The suprema over `F(B_m)` equal the maxima over `U(B_m)` at every cap `δ ≥ 0`. -/
  capSup_eq : ∀ δ : ℝ, 0 ≤ δ →
    capSup (fun μ => MvPolynomial.aeval μ f) δ = capMax (fun μ => MvPolynomial.aeval μ f) δ
  /-- `D ≥ 0` on `(0, τ]`. -/
  excess_nonneg : ∀ δ ∈ Ioc 0 ((2 : ℝ) ^ (-(d + 2 : ℤ))), 0 ≤ capExcess f δ
  /-- `D(δ) ≤ K 2^(-τ/δ)` on `(0, τ]`. -/
  excess_le : ∀ δ ∈ Ioc 0 ((2 : ℝ) ^ (-(d + 2 : ℤ))),
    capExcess f δ ≤ K * 2 ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ)
  /-- The lower bound: every record of `T` at `e` active at `y` has a law of `F(B_m)` with top
  mass exactly `2^l q_e(y)` and `f(μ) - 2^l q_e(y) ≥ c Λ² min(ξ, γ_ρ(y) / R_{e,ρ})^M`. -/
  lower : ∀ (e : ℕ), ∀ y ∈ Icc (0 : ℝ) 1, ∀ (l : Fin 2) (ρ : Record), (e, ρ) ∈ T →
    0 < ρ.ramp y →
    ∃ μ ∈ finiteImageLaws (Cube (d + 15)),
      μ ⊤ = 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y ∧
      c * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
          min (ξ : ℝ) (ρ.ramp y / ((addrScale e * ρ.b * (2 * S e ρ + 1)) ^ 4 : ℕ)) ^ priceExp ≤
        MvPolynomial.aeval μ f - 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y
  /-- The upper bound: every law of `U(B_m)` with top mass at most `2^l q_e(y)` has
  `f(μ) - 2^l q_e(y) ≤ 0`, or is charged to a record `ρ` of `T` at `e` active at `y`:
  `f(μ) - 2^l q_e(y) ≤ c (1 + C / R_{e,ρ}) Λ² (γ_ρ(y) / R_{e,ρ})^M`. -/
  upper : ∀ (e : ℕ), ∀ y ∈ Icc (0 : ℝ) 1, ∀ (l : Fin 2),
    ∀ μ ∈ closure (finiteImageLaws (Cube (d + 15))),
      μ ⊤ ≤ 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y →
      MvPolynomial.aeval μ f - 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y ≤ 0 ∨
        ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y ∧
          MvPolynomial.aeval μ f - 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y ≤
            c * (1 + C / ((addrScale e * ρ.b * (2 * S e ρ + 1)) ^ 4 : ℕ)) *
              ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
              (ρ.ramp y / ((addrScale e * ρ.b * (2 * S e ρ + 1)) ^ 4 : ℕ)) ^ priceExp

end PosetLaws.Undecidability.Wildness
