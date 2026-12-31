/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadValidity.WitnessResiduals

/-!
# Soluble systems give violations for every penalty

Outline: GUIDE.md §6.9.

Statement in words: if a small quadratic system has a solution `n` in natural numbers, then for
every penalty `h` some law in the closure of the finite image laws of `B 34` makes the quadratic
`h² ∑ r² - z²` of the instance negative. Route: choose `x > 0` with `h x < 1` and `x nᵢ ≤ 1`;
put on every display a product of independent bits with the intended means (`x`, `x nᵢ`,
`aᵢ = 8/(nᵢ + 8)`, the gate inputs, `q = 1/D₀³`, `t^(2^s)` with `t = x^512`), and the comparison
law `w₁₂(1/(nᵢ + 8), t)` on the comparison displays; glue the displays over fair tags (top payload
on the strict upper shadow of the displays, bottom elsewhere). Every residual then vanishes except
the forcing residual `x z`, so the quadratic is `2⁻⁴⁴ z² (h² x² - 1) < 0`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools

/-- **Gluing display laws over fair tags.** Given a finite image law `ν k` on `B 12` for every
display `k`, there is a finite image law on `B 34` with fair tag bits whose payload on every tag
pattern of display `k` has the law `ν k`. -/
theorem exists_glued_law {ν : ℕ → Cube 12 → ℝ}
    (hν : ∀ k < numDisplays, ν k ∈ finiteImageLaws (Cube 12)) :
    ∃ μ ∈ finiteImageLaws (Cube 34), (∀ b, tagMass μ b = (1 / 2) ^ 22) ∧
      ∀ k < numDisplays, ∀ b, Displays.NearCenter (center k) b → ∀ y,
        μ (join b y) = (1 / 2) ^ 22 * ν k y := by
  have : Nonempty (Fin numDisplays) := ⟨⟨0, by norm_num [numDisplays]⟩⟩
  obtain ⟨μ, hμ, htag, hdisp, -⟩ := isDisplaySystem_center.exists_glued_law (l := 12)
    (ν := fun k : Fin numDisplays => ν k) fun k => hν k k.isLt
  refine ⟨μ, hμ, fun b => ?_, fun k hk b hb y => ?_⟩
  · rw [one_div, inv_pow]
    exact htag b
  · rw [one_div, inv_pow]
    exact hdisp ⟨k, hk⟩ b hb y

namespace Witness

variable {S : QuadSystem} {n : ℕ → ℕ} {x : ℝ}

/-- The unknowns from `475` on set to zero. -/
def truncate (n : ℕ → ℕ) (i : ℕ) : ℕ := if i < 475 then n i else 0

theorem truncate_le (n : ℕ → ℕ) (i : ℕ) : truncate n i ≤ ∑ j ∈ range 475, n j := by
  unfold truncate
  split_ifs with hi
  exacts [single_le_sum (fun j _ => Nat.zero_le _) (mem_range.2 hi), Nat.zero_le _]

/-- A scale small enough for the bound `B` and the penalty `h` on `M` residuals. -/
theorem exists_scale (B M h : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ x * B ≤ 1 ∧ (h : ℝ) ^ 2 * M * x ^ 2 < 1 := by
  have hM : (M : ℝ) ≤ M ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero M
  have h1 : (1 : ℝ) ≤ h * M + 1 := by simp only [le_add_iff_nonneg_left]; positivity
  have hB : (B : ℝ) + 1 ≤ (B + 1) * (h * M + 1) := le_mul_of_one_le_right (by positivity) h1
  have hhM : (h : ℝ) * M + 1 ≤ (B + 1) * (h * M + 1) :=
    le_mul_of_one_le_left (by positivity) (by simp)
  refine ⟨1 / ((B + 1) * (h * M + 1)), by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · rw [one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  · rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    calc (h : ℝ) ^ 2 * M < (h * M + 1) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg (h : ℝ)),
            mul_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hhM 2

section Glued

variable {μ : Cube 34 → ℝ}
  (hμ : ∀ k < numDisplays, ∀ b, Displays.NearCenter (center k) b → ∀ y,
    μ (join b y) = (1 / 2) ^ 22 * law S n x k y)
include hμ

/-- The nominal payload laws of the glued law are the display laws. -/
theorem nomLaw_eq {k : ℕ} (hk : k < numDisplays) : nomLaw μ k = law S n x k := by
  funext y
  rw [nomLaw, hμ k hk _ (Displays.nearCenter_self _) y, ← mul_assoc]
  norm_num

/-- A form of a list of terms on displays reads `2⁻²²` times its value on the display laws. -/
theorem eval_resForm_eq {r : List Term} (hr : ∀ t ∈ r, t.1 < numDisplays) :
    (resForm r).eval μ = (1 / 2) ^ 22 * lawVal (law S n x) r := by
  rw [← lawVal_congr _ fun t ht => nomLaw_eq hμ (hr t ht), ← eval_resForm μ r]
  ring

theorem eval_zForm_eq : zForm.eval μ = (1 / 2) ^ 22 * zVal x := by
  rw [zForm, eval_resForm_eq hμ (by simp [outR, gateDisp, numDisplays]),
    lawVal_law_outR, gateIn_chain (by norm_num), ← pow_add, zVal]
  norm_num

/-- Every residual is at most the forcing residual `2⁻²² x z` in absolute value. -/
theorem eval_residual_sq_le (hS : S.Small) (hsol : S.Holds n)
    (htag : ∀ b, tagMass μ b = (1 / 2) ^ 22) :
    ∀ L ∈ residuals S, L.eval μ ^ 2 ≤ ((1 / 2) ^ 22 * (x * zVal x)) ^ 2 := by
  intro L hL
  have hpay : ∀ k < numDisplays, ∀ b, Displays.NearCenter (center k) b → ∀ j : Fin 12,
      payloadMean μ b j = 2 ^ 22 * ∑ y with y j = true, (1 / 2) ^ 22 * law S n x k y :=
    fun k hk b hb j => congrArg _ (sum_congr rfl fun y _ => hμ k hk b hb y)
  rw [residuals, List.mem_append] at hL
  rcases hL with hL | hL
  · rcases mem_tagRes_nbRes hL with ⟨b, hb⟩ | ⟨k, hk, i, j, hj⟩
    · rw [hb, htag, htag, sub_self, zero_pow two_ne_zero]
      positivity
    · rw [hj, hpay k hk _ (Displays.nearCenter_self _), hpay k hk _ (nearCenter_flipTag _ _),
        sub_self, zero_div, zero_pow two_ne_zero]
      positivity
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hL
    rw [eval_resForm_eq hμ fun t ht => lt_of_mem_dispRes hS hr ht]
    rcases lawVal_law_dispRes hS hsol r hr with h0 | rfl
    · rw [h0, mul_zero, zero_pow two_ne_zero]
      positivity
    · rw [lawVal_law_outR, gateIn_force]

end Glued

end Witness

open Witness in
/-- **Soluble systems give violations for every penalty.** -/
theorem not_quadValid_instanceOf {S : QuadSystem} (hS : S.Small) (hsol : S.Soluble) (h : ℕ) :
    ¬QuadValid 34 (instanceOf S h) := by
  obtain ⟨n, hn⟩ := hsol
  have hm : S.Holds (truncate n) :=
    (QuadSystem.holds_congr hS.1 fun i hi => by simp [truncate, hi]).2 hn
  obtain ⟨x, hx0, hx1, hxB, hxh⟩ := exists_scale (∑ j ∈ range 475, n j) (residuals S).length h
  have hxn : ∀ i, x * truncate n i ≤ 1 := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast truncate_le n i) hx0.le) hxB
  obtain ⟨μ, hμF, htag, hμ⟩ := exists_glued_law (ν := law S (truncate n) x) fun k _ =>
    law_mem hx0 hx1 hxn k
  intro hv
  have h0 := hv μ (subset_closure hμF)
  rw [oneNegSquare_instanceOf, eval_zForm_eq hμ] at h0
  have hsum : ((residuals S).map fun L => L.eval μ ^ 2).sum ≤
      (residuals S).length * ((1 / 2) ^ 22 * (x * zVal x)) ^ 2 := by
    have := List.sum_le_length_nsmul ((residuals S).map fun L => L.eval μ ^ 2)
      (((1 / 2) ^ 22 * (x * zVal x)) ^ 2)
      (List.forall_mem_map.2 (eval_residual_sq_le hμ hS hm htag))
    rwa [List.length_map, nsmul_eq_mul] at this
  have hz : 0 < (1 / 2 : ℝ) ^ 22 * zVal x := by unfold zVal; positivity
  have h1 : (h : ℝ) ^ 2 * ((residuals S).map fun L => L.eval μ ^ 2).sum ≤
      ((h : ℝ) ^ 2 * (residuals S).length * x ^ 2) * ((1 / 2) ^ 22 * zVal x) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsum (sq_nonneg (h : ℝ))
    linarith [show (h : ℝ) ^ 2 * ((residuals S).length * ((1 / 2) ^ 22 * (x * zVal x)) ^ 2) =
      ((h : ℝ) ^ 2 * (residuals S).length * x ^ 2) * ((1 / 2) ^ 22 * zVal x) ^ 2 by ring]
  have h2 : ((h : ℝ) ^ 2 * (residuals S).length * x ^ 2) * ((1 / 2) ^ 22 * zVal x) ^ 2 <
      ((1 / 2) ^ 22 * zVal x) ^ 2 := mul_lt_of_lt_one_left (by positivity) hxh
  linarith

end PosetLaws.Undecidability
