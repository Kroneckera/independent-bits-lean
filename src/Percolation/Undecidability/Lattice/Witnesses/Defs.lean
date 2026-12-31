/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Soundness.Defs

/-!
# The witnesses of the reader: definitions

Outline: `GUIDE.md` §10.14.

For every bias `0 < p < p_c(ℤ^d)` and every integer point `k` there are placements of the labels of
the reader at which all its tests hold with room to spare and the values read off are close to `k`.
They depend on two spacings, which are chosen large.

* `Clock.ofSpacing d h`: the clock with the grid `X_z = h z` and the sensors `T_i^± = ∓ h³ eᵢ`.
* `Reader.ofSpacing k h₁ h`: the reader with the clocks of the spacings `h₁` and `h`, the grid
  `P_z = z`, the probes `Y_i = h⁴ e_{i + 1}` and `Y_i' = Y_i + eᵢ`, and the labels `V_j = k_j e₀`
  of the unknowns. Here `i + 1` is the next coordinate cyclically, so that the probe `i` is far away
  in a direction orthogonal to `eᵢ`.

The limits of the tests along these families are in the modules `Witnesses.Clock` and
`Witnesses.Reader`.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {σ : Type*}

/-- The clock with the grid `X_z = h z` and the sensors `T_i^± = ∓ h³ eᵢ`. -/
def Clock.ofSpacing (d h : ℕ) : Clock d where
  grid z i := h * z i
  sensor i s := (-(s : ℤ) * h ^ 3) • step i

/-- The reader with clocks of the spacings `h₁` and `h`, the grid `P_z = z`, the probes
`Y_i = h⁴ e_{i + 1}` and `Y_i' = Y_i + eᵢ`, and the labels `V_j = k_j e₀`. -/
def Reader.ofSpacing [NeZero d] (k : σ → ℤ) (h₁ h : ℕ) : Reader d σ where
  clock₁ := .ofSpacing d h₁
  clock₂ := .ofSpacing d h
  grid z i := z i
  probe i := h ^ 4 • step (i + 1)
  probe' i := h ^ 4 • step (i + 1) + step i
  var j := k j • step 0

end Percolation.Lattice
