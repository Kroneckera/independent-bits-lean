/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Defs

/-!
# The four-port relative price: basic API

Basic facts about the objects of `FourPortPrice/Defs`: the ports of a representation, the
heights of certificates and the least height `R_j` (at least `1` and at least every port of `j`,
and attained by a certificate), the clipped tent and the ramps `γ_jl` (values in `[0,1]`,
positive exactly on the active window), the labels, the exponent `M = priceExp` and the prices
`π_jl ≥ 0`.

The facts about `M = 131076` are proved once, on literals (`priceExp_eq_two_mul`,
`four_le_priceExp`); every other proof uses them, so that no kernel has to unfold `priceExp`
against a non-literal term.

Outline: GUIDE.md §11.5 and §11.6.
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset

namespace Representation

variable (E : Representation)

/-! ### Heights -/

variable {E}

/-- Every entry of a vector is at most its height. -/
theorem le_height (n : Fin (E.k + 1) → ℕ) (a : Fin (E.k + 1)) : n a ≤ E.height n :=
  le_sup (f := n) (mem_univ a)

/-- The height is at most `h` exactly when every entry is. -/
theorem height_le_iff {n : Fin (E.k + 1) → ℕ} {h : ℕ} : E.height n ≤ h ↔ ∀ a, n a ≤ h := by
  simp [height]

namespace IsCertificate

variable {j : Fin 4 → ℕ} {n : Fin (E.k + 1) → ℕ}

/-- A certificate of `j` has the value `j i` at the port `i`. -/
theorem port_eq (hn : E.IsCertificate j n) (i : Fin 4) : n (E.port i) = j i :=
  hn.2.1 i

/-- A certificate has height at least one (its entry `n₀` is `1`). -/
theorem one_le_height (hn : E.IsCertificate j n) : 1 ≤ E.height n :=
  hn.1 ▸ le_height n 0

/-- Every entry of `j` is at most the height of a certificate of `j`. -/
theorem le_height_of_port (hn : E.IsCertificate j n) (i : Fin 4) : j i ≤ E.height n :=
  hn.port_eq i ▸ le_height n _

end IsCertificate

/-- The least height is at most the height of any certificate. -/
theorem leastHeight_le {j : Fin 4 → ℕ} {n : Fin (E.k + 1) → ℕ} (hn : E.IsCertificate j n) :
    E.leastHeight j ≤ E.height n :=
  Nat.sInf_le ⟨n, hn, rfl⟩

/-- A quadruple with a certificate has a certificate of least height. -/
theorem exists_height_eq_leastHeight {j : Fin 4 → ℕ} (hj : ∃ n, E.IsCertificate j n) :
    ∃ n, E.IsCertificate j n ∧ E.height n = E.leastHeight j := by
  obtain ⟨n, hn⟩ := hj
  exact Nat.sInf_mem (s := {h | ∃ n, E.IsCertificate j n ∧ E.height n = h}) ⟨_, n, hn, rfl⟩

/-- The least height of a certified quadruple is at least one. -/
theorem one_le_leastHeight {j : Fin 4 → ℕ} (hj : ∃ n, E.IsCertificate j n) :
    1 ≤ E.leastHeight j := by
  obtain ⟨n, hn, h⟩ := exists_height_eq_leastHeight hj
  exact h ▸ hn.one_le_height

/-- Every entry of a certified quadruple is at most its least height. -/
theorem le_leastHeight {j : Fin 4 → ℕ} (hj : ∃ n, E.IsCertificate j n) (i : Fin 4) :
    j i ≤ E.leastHeight j := by
  obtain ⟨n, hn, h⟩ := exists_height_eq_leastHeight hj
  exact h ▸ hn.le_height_of_port i

/-- On a represented set, membership gives a certificate. -/
theorem Represents.exists_isCertificate {W : Set (Fin 4 → ℕ)} (hE : E.Represents W)
    {j : Fin 4 → ℕ} (hj : j ∈ W) : ∃ n, E.IsCertificate j n :=
  (hE j).1 hj

end Representation

/-! ### The tent and the ramps -/

/-- The tent is nonnegative. -/
theorem tent_nonneg (u : ℝ) : 0 ≤ tent u :=
  le_max_left _ _

/-- The tent is at most one. -/
theorem tent_le_one (u : ℝ) : tent u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Where the tent is positive it is `min 1 (min u (2 - u))`. -/
theorem tent_eq_of_pos {u : ℝ} (h : 0 < min 1 (min u (2 - u))) :
    tent u = min 1 (min u (2 - u)) :=
  max_eq_right h.le

/-- The tent is positive exactly on the open interval `(0, 2)`. -/
theorem tent_pos_iff {u : ℝ} : 0 < tent u ↔ 0 < u ∧ u < 2 := by
  simp only [tent, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff, zero_lt_one, true_and,
    sub_pos]

/-- Where positive, the tent is at most its argument. -/
theorem tent_le_left (u : ℝ) (h : 0 < tent u) : tent u ≤ u := by
  rw [tent, max_eq_right]
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · have := tent_pos_iff.1 h
    exact le_min zero_le_one (le_min this.1.le (by linarith [this.2]))

/-- Where positive, the tent at `u` is at most `2 - u`. -/
theorem tent_le_right (u : ℝ) (h : 0 < tent u) : tent u ≤ 2 - u := by
  rw [tent, max_eq_right]
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · have := tent_pos_iff.1 h
    exact le_min zero_le_one (le_min this.1.le (by linarith [this.2]))

/-- The ramps are nonnegative. -/
theorem ramp_nonneg (j : Fin 4 → ℕ) (l : Fin 2) (t : ℝ) : 0 ≤ ramp j l t :=
  tent_nonneg _

/-- The ramps are at most one. -/
theorem ramp_le_one (j : Fin 4 → ℕ) (l : Fin 2) (t : ℝ) : ramp j l t ≤ 1 :=
  tent_le_one _

/-! ### Labels and prices -/

/-- The label of the phase `0` is `j₁`. -/
@[simp]
theorem label_zero (j : Fin 4 → ℕ) : label j 0 = j 1 := rfl

/-- The label of the phase `1` is `j₂`. -/
@[simp]
theorem label_one (j : Fin 4 → ℕ) : label j 1 = j 2 := rfl

/-- `M = 2 (65537 + 1)`: the price exponent is twice the exponent `65538` of the product scale. -/
theorem priceExp_eq_two_mul : priceExp = 2 * (65537 + 1) := by
  norm_num [priceExp]

/-- The price exponent is at least `4`. -/
theorem four_le_priceExp : 4 ≤ priceExp := by
  norm_num [priceExp]

/-- The price exponent is positive. -/
theorem priceExp_ne_zero : priceExp ≠ 0 := by
  have := four_le_priceExp
  omega

/-- The price `π_jl(t)` is nonnegative. -/
theorem pricePi_nonneg (E : Representation) (j : Fin 4 → ℕ) (l : Fin 2) (t : ℝ) :
    0 ≤ pricePi E j l t :=
  mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (ramp_nonneg j l t) (Nat.cast_nonneg _)) _)

end PosetLaws.Undecidability.FourPortPrice
