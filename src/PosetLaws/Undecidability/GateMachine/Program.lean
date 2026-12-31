/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Basic

/-!
# The extended gate program

The internal slots and constraints that the display gate machine adds to a gate program with `k`
registers: the exposure chain, the reciprocal slots and the monomial chains of each register.

* Slots (`ExtSlot V k`): the user slots `V`; the exposure slots `ε₁, …, ε₉` (`ε₀` is the scale
  `x`); for each register `i` the slots `gᵢ, sᵢ, pᵢ` (`ExtSlot.reg i 0, 1, 2`) and the monomial
  slots `M^i_{rj}`, `r ≤ 5`, `j ≤ 9`, `(r, j) ≠ (0, 0)`; and for each register the slot `qᵢ`
  (`= M^i_{00}`). All slots but the `qᵢ` have a home bit (`HomeSlot V k`, `|V| + 9 + 62k` slots).
* Products (`ExtProd n k`, `n + 9 + 60k` of them, `extProd`): the `n` user products;
  `ε₁ = x · x` and `ε_{r+1} = ε_r · ε_r`; for each register `pᵢ = sᵢ gᵢ`,
  `M^i_{r+1,0} = M^i_{r0} sᵢ` and `M^i_{r,j+1} = M^i_{rj} ε₉`.
* Affine constraints of each register: `9 gᵢ - vᵢ - 8x = 0` and `9 pᵢ - x = 0` (their residual
  forms are built in `GateMachine.Residuals`).

Outline: GUIDE.md §11.4.
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

/-! ### Slots -/

/-- The index `(r, j) ≠ (0, 0)` of a monomial slot `M_{rj}`, `r ≤ 5`, `j ≤ 9`. -/
abbrev MonoIdx : Type := {rj : Fin 6 × Fin 10 // rj ≠ (0, 0)}

/-- The slots with a home bit: the user slots, the exposure slots `ε₁, …, ε₉`, and for each
register the slots `g, s, p` and the `59` monomial slots. -/
abbrev HomeSlot (V : Type*) (k : ℕ) : Type _ := V ⊕ Fin 9 ⊕ (Fin k × (Fin 3 ⊕ MonoIdx))

/-- The slots of the extended program: the home slots and the slot `qᵢ` of each register. -/
abbrev ExtSlot (V : Type*) (k : ℕ) : Type _ := HomeSlot V k ⊕ Fin k

namespace ExtSlot

variable {V : Type*} {k : ℕ}

/-- The user slot `v`. -/
def user (v : V) : ExtSlot V k := .inl (.inl v)

/-- The exposure slot `ε_r` for the scale `x`: `ε₀ = x`, then `ε₁, …, ε₉` (and `x` beyond). -/
def eps (x : V) : ℕ → ExtSlot V k
  | 0 => user x
  | r + 1 => if h : r < 9 then .inl (.inr (.inl ⟨r, h⟩)) else user x

/-- The register slots `gᵢ` (`u = 0`), `sᵢ` (`u = 1`) and `pᵢ` (`u = 2`). -/
def reg (i : Fin k) (u : Fin 3) : ExtSlot V k := .inl (.inr (.inr (i, .inl u)))

/-- The slot `qᵢ = M^i_{00}`. -/
def q (i : Fin k) : ExtSlot V k := .inr i

/-- The monomial slot `M^i_{aj}` (`a ≤ 5`, `j ≤ 9`); `M^i_{00} = qᵢ`, and `qᵢ` out of range. -/
def mono (i : Fin k) (a j : ℕ) : ExtSlot V k :=
  if h : a < 6 ∧ j < 10 ∧ (a ≠ 0 ∨ j ≠ 0) then
    .inl (.inr (.inr (i, .inr ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), fun he => by
      rcases h.2.2 with ha | hj
      · exact ha (congrArg (fun x : Fin 6 × Fin 10 => (x.1 : ℕ)) he)
      · exact hj (congrArg (fun x : Fin 6 × Fin 10 => (x.2 : ℕ)) he)⟩)))
  else q i

end ExtSlot

/-! ### Products -/

/-- The internal products of a register: `p = s g`, the column `M_{r+1,0} = M_{r0} s` (`r < 5`)
and the rows `M_{r,j+1} = M_{rj} ε₉` (`r ≤ 5`, `j < 9`). -/
abbrev RegProd : Type := Unit ⊕ Fin 5 ⊕ (Fin 6 × Fin 9)

/-- The products of the extended program: `n` user products, the `9` exposure products and the
`60` products of each register. -/
abbrev ExtProd (n k : ℕ) : Type := Fin n ⊕ Fin 9 ⊕ (Fin k × RegProd)

open ExtSlot in
/-- The product `(a, b, c)` (`w_c = w_a w_b`) of the extended program. -/
def extProd {V : Type*} {k : ℕ} (G : GateProgram V k) :
    ExtProd G.prods.length k → ExtSlot V k × ExtSlot V k × ExtSlot V k
  | .inl u => (user G.prods[u].1, user G.prods[u].2.1, user G.prods[u].2.2)
  | .inr (.inl r) => (eps G.scale r, eps G.scale r, eps G.scale (r + 1))
  | .inr (.inr (i, .inl _)) => (reg i 1, reg i 0, reg i 2)
  | .inr (.inr (i, .inr (.inl r))) => (mono i r 0, reg i 1, mono i (r + 1) 0)
  | .inr (.inr (i, .inr (.inr (r, j)))) => (mono i r j, eps G.scale 9, mono i r (j + 1))

/-! ### Counting -/

/-- There are `59` monomial slots with a home bit per register. -/
theorem card_monoIdx : Fintype.card MonoIdx = 59 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- There are `|V| + 9 + 62k` home slots. -/
theorem card_homeSlot (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (HomeSlot V k) = Fintype.card V + 9 + 62 * k := by
  simp only [HomeSlot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_monoIdx]
  ring

/-- There are `n + 9 + 60k` products in the extended program. -/
theorem card_extProd (n k : ℕ) : Fintype.card (ExtProd n k) = n + 9 + 60 * k := by
  simp only [ExtProd, RegProd, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit]
  ring

end PosetLaws.Undecidability.GateMachine
