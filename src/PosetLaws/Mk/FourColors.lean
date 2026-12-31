/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Deficits

/-!
# Four colors: at most one exception

Statement in words (`eq_of_max_mul_H_lt_of_mem_closure`): let `(o; x₁, …, x₄; w)` be a law on the
star `M₄` that comes from independent bits, or a limit of such laws, and let `m = max(o, w)`. Then
at most one of the four numbers `xᵢ e₂⁽ⁱ⁾` is larger than `m H`; here `e₂⁽ⁱ⁾` is the sum of the
products of two colors other than `i`. (`H ≥ 0` holds for every number of colors,
`H_nonneg_of_mem_closure` in `Mk/Gladkov`.)

For two colors `i ≠ j` put one of the other two colors on the side of `i` and one on the side of
`j`; then no product of two colors is lost in `upDeficit_add_downDeficit_le`, and the four
deficits of `i` and `j` have a sum of at most `2 H`. By `mul_add_le_upDeficit_add_downDeficit` the
two deficits of an exceptional color have a sum larger than `H`.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on five values.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {F : (ι → Bool) → Mk k}

/-- The two deficits of an exceptional color have a sum larger than `H`. -/
theorem H_lt_upDeficit_add_downDeficit (hp : FullSupport p) (hF : Monotone F) {i : Fin k}
    (h : max (readingLaw p F .bot) (readingLaw p F .top) * Mk.H (readingLaw p F) <
      readingLaw p F (.atom i) * pairSum (readingLaw p F) {i}ᶜ)
    (hH : 0 ≤ Mk.H (readingLaw p F)) :
    Mk.H (readingLaw p F) < upDeficit p F i + downDeficit p F i := by
  set ν := readingLaw p F
  set m := max (ν .bot) (ν .top)
  have h0 : ∀ v, 0 ≤ ν v := fun v =>
    bernExp_nonneg hp.isBias fun x => by split_ifs <;> norm_num
  have hm : 0 ≤ m := (h0 .bot).trans (le_max_left _ _)
  have hx : 0 < m + ν (.atom i) := by
    refine add_pos_of_nonneg_of_pos hm ((h0 _).lt_of_ne' fun h1 => ?_)
    rw [h1, zero_mul] at h
    exact absurd (mul_nonneg hm hH) (not_le.2 h)
  -- replace both coefficients in the bound for one color by the larger number `m + xᵢ`
  have h1 := mul_add_le_upDeficit_add_downDeficit hp hF i
  have h2 : (ν .top + ν (.atom i)) * upDeficit p F i ≤ (m + ν (.atom i)) * upDeficit p F i :=
    mul_le_mul_of_nonneg_right (add_le_add_left (le_max_right _ _) _) (upDeficit_nonneg hp hF i)
  have h3 : (ν .bot + ν (.atom i)) * downDeficit p F i ≤ (m + ν (.atom i)) * downDeficit p F i :=
    mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left _ _) _) (downDeficit_nonneg hp hF i)
  refine lt_of_mul_lt_mul_left ?_ hx.le
  linarith

/-- **Four colors.** For a law on `M₄` from independent bits, or a limit of such laws, at most one
of the four numbers `xᵢ e₂⁽ⁱ⁾` is larger than `max(o, w) H`. -/
theorem eq_of_max_mul_H_lt_of_mem_closure {ν : Mk 4 → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk 4))) {i j : Fin 4}
    (hi : max (ν .bot) (ν .top) * Mk.H ν < ν (.atom i) * pairSum ν {i}ᶜ)
    (hj : max (ν .bot) (ν .top) * Mk.H ν < ν (.atom j) * pairSum ν {j}ᶜ) : i = j := by
  by_contra hij
  refine absurd (lt_min hi hj) (not_lt.2 ?_)
  have hcl : IsClosed {ν : Mk 4 → ℝ | min (ν (.atom i) * pairSum ν {i}ᶜ)
      (ν (.atom j) * pairSum ν {j}ᶜ) ≤ max (ν .bot) (ν .top) * Mk.H ν} :=
    isClosed_le (by unfold pairSum; fun_prop) (by unfold Mk.H Mk.e; fun_prop)
  refine closure_minimal (fun ν hν => ?_) hcl hν
  obtain ⟨n, p, F, hp, hF, rfl⟩ := exists_fullSupport_reading hν
  by_contra hcon
  rw [Set.mem_ofPred_eq, not_le, lt_min_iff] at hcon
  obtain ⟨hi, hj⟩ := hcon
  -- one of the other two colors goes to each side
  obtain ⟨r, s, hrs, hu⟩ : ∃ r s : Fin 4, r ≠ s ∧ ({r} ∪ {s} : Finset (Fin 4)) = {i, j}ᶜ :=
    (by decide : ∀ i j : Fin 4, i ≠ j → ∃ r s : Fin 4, r ≠ s ∧
      ({r} ∪ {s} : Finset (Fin 4)) = {i, j}ᶜ) i j hij
  have h1 := upDeficit_add_downDeficit_le hp hF hij (disjoint_singleton.2 hrs) hu
  have h2 := upDeficit_add_downDeficit_le hp hF (Ne.symm hij) (disjoint_singleton.2 hrs)
    (pair_comm i j ▸ hu)
  simp only [pairSum_eq_zero _ (card_singleton _).le, add_zero] at h1 h2
  have hH := (add_nonneg (upDeficit_nonneg hp hF i) (downDeficit_nonneg hp hF j)).trans h1
  linarith [H_lt_upDeficit_add_downDeficit hp hF hi hH, H_lt_upDeficit_add_downDeficit hp hF hj hH]

end PosetLaws.Mk
