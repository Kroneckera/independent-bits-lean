/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Defs
public import PosetLaws.Undecidability.Wildness.Setting

/-!
# Records, tables and the charged representation

A record is `ρ = (a, b, p)` with integers `b ≥ 8`, `p ≥ 1`, `-1 ≤ a ≤ b - 1`; its ramp is
`γ_ρ(y) = max(0, min(1, b y - a, a + 2 - b y))` and its labels are `Λ₁ = N_e b`, `Λ₂ = N_e p`
at the address `e`, with `N_e = 2^(3e+5)`. The tuple of `(e, ρ)` is
`(4b + a, N_e b, N_e p, 2^(N_e b + N_e p))`. A table is a set of pairs `(e, ρ)` (GUIDE.md §11.8).

The charged representation: to a representation `E₀` with unknowns `n₀, …, n_k` add
`S, J, J₂, J₄` (the unknowns `n_{k+1}, …, n_{k+4}`) and the forms
`n₀ S - n₀² - ∑_{a ≤ k} n₀ n_a`, `n₀ J - n₂ (2S + n₀)`, `n₀ J₂ - J²`, `n₀ J₄ - J₂²`. At
`n₀ = 1` they force `S = 1 + ∑ n_a`, `J = B (2S + 1)`, `J₂ = J²`, `J₄ = J⁴`, and the least height
of `j` is `[B (2 S_j + 1)]⁴` with `S_j` the least witness sum of `j` under `E₀`
(`Representation.leastSum`). For the tuple of `(e, ρ)` this is
`R_{e,ρ} = [N_e b (2 S_{e,ρ} + 1)]⁴` (`chargedHeight`).
-/

@[expose] public section

/-! ### The charged representation -/

namespace PosetLaws.Undecidability.FourPortPrice.Representation

open MvPolynomial

variable (E : Representation)

/-- The least witness sum `S_j = min (1 + n₁ + ⋯ + n_k)` over the certificates of `j` (`0` if
there is none). -/
noncomputable def leastSum (j : Fin 4 → ℕ) : ℕ :=
  sInf {s | ∃ n, E.IsCertificate j n ∧ s = 1 + ∑ a : Fin E.k, n a.succ}

/-- An old unknown `n_i` of `E` among the unknowns of the charged representation. -/
def chargeOld (i : Fin (E.k + 1)) : Fin (E.k + 4 + 1) :=
  Fin.castLE (by omega) i

/-- The new unknowns `S, J, J₂, J₄` of the charged representation, `n_{k+1}, …, n_{k+4}`. -/
def chargeNew (r : Fin 4) : Fin (E.k + 4 + 1) :=
  ⟨E.k + 1 + r, by omega⟩

/-- The charged representation: the forms of `E` and `n₀ S - n₀² - ∑_{a ≤ k} n₀ n_a`,
`n₀ J - n₂ (2S + n₀)`, `n₀ J₂ - J²`, `n₀ J₄ - J₂²`. -/
noncomputable def charge : Representation where
  k := E.k + 4
  four_le := by omega
  forms :=
    E.forms.map (rename E.chargeOld) ++
      [X 0 * X (E.chargeNew 0) - X 0 ^ 2 - ∑ a : Fin E.k, X 0 * X (E.chargeOld a.succ),
        X 0 * X (E.chargeNew 1) -
          X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0) + X 0),
        X 0 * X (E.chargeNew 2) - X (E.chargeNew 1) ^ 2,
        X 0 * X (E.chargeNew 3) - X (E.chargeNew 2) ^ 2]
  isHomogeneous := by
    have hXX : ∀ i j : Fin (E.k + 4 + 1), (X i * X j : MvPolynomial _ ℤ).IsHomogeneous 2 :=
      fun i j => (isHomogeneous_X ℤ i).mul (isHomogeneous_X ℤ j)
    have hX2 : ∀ i : Fin (E.k + 4 + 1), (X i ^ 2 : MvPolynomial _ ℤ).IsHomogeneous 2 :=
      fun i => isHomogeneous_X_pow i 2
    intro F hF
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with ⟨F', hF', rfl⟩ | rfl | rfl | rfl | rfl
    · exact (E.isHomogeneous F' hF').rename_isHomogeneous
    · exact ((hXX _ _).sub (hX2 _)).sub (IsHomogeneous.sum _ _ _ fun a _ => hXX _ _)
    · exact (hXX _ _).sub ((isHomogeneous_X ℤ _).mul
        ((isHomogeneous_C_mul_X (2 : ℤ) _).add (isHomogeneous_X ℤ _)))
    · exact (hXX _ _).sub (hX2 _)
    · exact (hXX _ _).sub (hX2 _)

end PosetLaws.Undecidability.FourPortPrice.Representation

namespace PosetLaws.Undecidability.Wildness

open Set MvPolynomial FourPortPrice GateMachine

/-! ### Records and tables -/

/-- A record `(a, b, p)`: integers with `b ≥ 8`, `p ≥ 1` and `-1 ≤ a ≤ b - 1`. -/
structure Record where
  /-- The offset `a` of the window `(a/b, (a+2)/b)`. -/
  a : ℤ
  /-- The scale `b`. -/
  b : ℕ
  /-- The numerator `p` of the ratio `(p/b)²`. -/
  p : ℕ
  /-- `b ≥ 8`. -/
  eight_le_b : 8 ≤ b
  /-- `p ≥ 1`. -/
  one_le_p : 1 ≤ p
  /-- `a ≥ -1`. -/
  neg_one_le_a : -1 ≤ a
  /-- `a ≤ b - 1`. -/
  a_lt_b : a < b

/-- `N_e = 2^(3e+5)`. -/
def addrScale (e : ℕ) : ℕ :=
  2 ^ (3 * e + 5)

/-- `N_e` is positive. -/
theorem addrScale_pos (e : ℕ) : 0 < addrScale e :=
  Nat.two_pow_pos _

namespace Record

/-- The ramp `γ_ρ(y) = max(0, min(1, b y - a, a + 2 - b y))`, positive exactly on the window
`(a/b, (a+2)/b)`. -/
noncomputable def ramp (ρ : Record) (y : ℝ) : ℝ :=
  tent (ρ.b * y - ρ.a)

/-- The label factor: `b` at phase `0` and `p` at phase `1` (the labels are `N_e b`, `N_e p`). -/
def label (ρ : Record) (l : Fin 2) : ℕ :=
  ![ρ.b, ρ.p] l

/-- The label factor at phase `0` is `b`. -/
@[simp] theorem label_zero (ρ : Record) : ρ.label 0 = ρ.b := rfl

/-- The label factor at phase `1` is `p`. -/
@[simp] theorem label_one (ρ : Record) : ρ.label 1 = ρ.p := rfl

/-- The label factors `b` and `p` are positive. -/
theorem label_pos (ρ : Record) (l : Fin 2) : 0 < ρ.label l := by
  fin_cases l
  · exact (by norm_num : 0 < 8).trans_le ρ.eight_le_b
  · exact ρ.one_le_p

/-- The tuple `(4b + a, N_e b, N_e p, 2^(N_e b + N_e p))` of the record at the address `e`. -/
def tuple (ρ : Record) (e : ℕ) : Fin 4 → ℕ :=
  ![(4 * ρ.b + ρ.a).toNat, addrScale e * ρ.b, addrScale e * ρ.p,
    2 ^ (addrScale e * ρ.b + addrScale e * ρ.p)]

end Record

/-- The set of tuples of a table. -/
def tableTuples (T : Set (ℕ × Record)) : Set (Fin 4 → ℕ) :=
  {j | ∃ x ∈ T, j = x.2.tuple x.1}

/-- The charged height `R_{e,ρ} = [N_e b (2 S_{e,ρ} + 1)]⁴` of a record at the address `e`, with
`S_{e,ρ}` the least witness sum of its tuple under `E₀`. -/
noncomputable def chargedHeight (E₀ : Representation) (e : ℕ) (ρ : Record) : ℕ :=
  (addrScale e * ρ.b * (2 * E₀.leastSum (ρ.tuple e) + 1)) ^ 4

end PosetLaws.Undecidability.Wildness
