/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Lower
public import PosetLaws.Undecidability.FourPortPrice.Upper
public import PosetLaws.Undecidability.GateMachine.Main

/-!
# The four-port relative price

The four-port price (`fourPortPrice`), from the display gate machine (`gateMachine`). For a
representation `E` of `W` and an admissible dimension `d`, the machine runs the price program
`E.priceProgram ξ` (`2k + N + 33` slots, `N + 23` products) and gives events `S` and residual
forms `R`. The bound `ε` on `ξ` of the upper bound (`exists_upper_constants`) fixes a rational
`ξ ≤ min(ε, 1/32)`, which gives the constants `C_p` and `H`. With `h ≥ H` the polynomial is
`priceQ` (`Objective`): statements 1 and 2 are `exists_lower_zero` and `exists_lower_record`,
statement 3 is `exists_upper_constants`, and statement 4 is `abs_priceObj_sub_le`, the only
residual containing `t` being that of the copy `t' = t` (`affForm_tCopy`).

Outline: GUIDE.md §11.6.
-/

@[expose] public section

namespace PosetLaws.Undecidability

namespace FourPortPrice

open Finset GateMachine Slot

/-- The residual form of the constraint `t' - t = 0` is `tRes` of the event of `t'`. -/
theorem affForm_tCopy (E : Representation) {d : ℕ} (S : Slot E → Finset (Cube (d + 12))) :
    affForm d S (affOfTerms 0 (-1) [(nm .tCopy, 1)]) = tRes d (S (nm .tCopy)) := by
  have hcw : ∀ w : Slot E, (affOfTerms 0 (-1) [(nm .tCopy, 1)] : AffConstr (Slot E)).cw w =
      if nm .tCopy = w then 1 else 0 := by
    intro w
    simp only [affOfTerms, filter_sum_cons, List.filter_nil, List.map_nil, List.sum_nil,
      add_zero]
  simp only [affForm, tRes]
  congr 1
  · funext y
    simp only [hcw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [affOfTerms]

/-- Every residual of the machine for the price program with nonzero slope is that of `t' = t`. -/
theorem eq_tRes_of_slope_ne_zero (E : Representation) {d : ℕ} {ξ : ℚ}
    {S : Slot E → Finset (Cube (d + 12))} {R : List (ResForm (d + 12))}
    (hR : ∀ ρ ∈ R, ρ.slope ≠ 0 → ∃ a ∈ (E.priceProgram ξ).affs, ρ = affForm d S a) :
    ∀ ρ ∈ R, ρ.slope ≠ 0 → ρ = tRes d (S (nm .tCopy)) := by
  intro ρ hρ hs
  obtain ⟨a, ha, rfl⟩ := hR ρ hρ hs
  rw [Representation.priceProgram_affs] at ha
  by_cases hne : a = affOfTerms 0 (-1) [(nm .tCopy, 1)]
  · rw [hne, affForm_tCopy]
  · exact absurd (E.ct_eq_zero_of_mem_affs ha hne) hs

/-- A rational `ξ` with `0 < ξ ≤ min(ε, 1/32)`. -/
theorem exists_rat_pos_le {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℚ, 0 < ξ ∧ (ξ : ℝ) ≤ ε ∧ ξ ≤ 1 / 32 := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (lt_min hε (by norm_num : (0 : ℝ) < 1 / 32))
  refine ⟨q, by exact_mod_cast hq0, (hq.trans_le (min_le_left _ _)).le, ?_⟩
  have : (q : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := by
    push_cast
    exact (hq.trans_le (min_le_right _ _)).le
  exact Rat.cast_le.mp this

end FourPortPrice

open FourPortPrice GateMachine Slot

/-- **The four-port relative price.** For every representation `E` of a set `W` of quadruples with
positive ports and every dimension `d` that is admissible for the price program of `E`, some
polynomial has the properties `PriceBounds`. -/
theorem fourPortPrice {W : Set (Fin 4 → ℕ)} {E : Representation} (hE : E.Represents W)
    (hW : ∀ j ∈ W, ∀ i, 1 ≤ j i) {d : ℕ} (hd : AdmissibleDim d E.priceDisplays) :
    ∃ Q ξ C h, PriceBounds W E d Q ξ C h := by
  obtain ⟨C, x₀, hC, hx₀, -, hM⟩ := gateMachine (nV := 2 * E.k + E.pairCount + 33)
    (nP := E.pairCount + 23) (k := E.k) (by have := E.four_le; omega) hd
  obtain ⟨ε, hε, hU⟩ := exists_upper_constants W E hE hW d hC hx₀
  obtain ⟨ξ, hξ0, hξε, hξ32⟩ := exists_rat_pos_le hε
  obtain ⟨Cp, H, hCp, hH⟩ := hU ξ hξ0 hξε
  obtain ⟨S, R, hSR, hslope, h1, h2, h3⟩ :=
    hM (Slot E) (E.priceProgram ξ) (card_slot E) E.length_prods
  simp only [Representation.priceProgram_affs, Representation.priceProgram_prods,
    Representation.priceProgram_scale, Representation.priceProgram_reg] at hSR h1 h2
  have hξ1 : ξ ≤ 1 := hξ32.trans (by norm_num)
  set h : ℕ := max ⌈H⌉₊ 1 with hh
  have hHh : H ≤ h := (Nat.le_ceil H).trans (by exact_mod_cast le_max_left _ _)
  refine ⟨priceQ d (S (v 0)) (S (nm .pStar)) R h, ξ, Cp, h, totalDegree_priceQ_le _ _ _ _, hξ0,
    hξ32, hCp, by omega, ?_, ?_, ?_, ?_⟩ <;> simp only [priceEval_priceQ]
  · exact fun t ht => exists_lower_zero E hξ0.le hξ1 h3 h ht
  · exact fun t ht j hj l => exists_lower_record E hE hξ0 hξ32 h3 h ht hj l
  · exact fun t ht μ hμ hpos => hH h hHh S R hSR h1 h2 t ht μ hμ hpos
  · exact fun t ht t' ht' μ hμ =>
      abs_priceObj_sub_le (eq_tRes_of_slope_ne_zero E hslope) h ht ht' hμ

end PosetLaws.Undecidability
