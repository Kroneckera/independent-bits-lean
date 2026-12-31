/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Percolation.Lattice.Subcritical.Expansion.Tilt.Criticality

/-!
# Coercivity of the step kernel

Outline: `GUIDE.md` §12.14a. Let `f` be the kernel of one renewal step of a tilt `t ≠ 0`. It charges
a bond `s` of height one, and for every coordinate `j` either the bond `s'` in this direction, if it
has height one, or the detour `2 s + s'`, each with weight at least `c = p ^ 3 (1 - p) ^ (6 d)`. If
`ψ ≥ 0` is even and `ψ(a - 2 b) ≤ 5 (ψ(a) + ψ(b))`, then `∑ y, f(y) ψ(h · y) ≥ c ψ(h j) / 5`.

The function `ψ(a) = a ^ 2` gives a lower bound for the second derivative of the Laplace transform
of `f`, and `ψ(a) = 1 - cos a` one for the real part of `1 - ∑ y, f(y) exp (i θ · y)`.

* `Lattice.mul_le_tsum_renewalStep_mul`: the bound for `ψ`.
* `Lattice.IsSupportingTilt.mul_sum_sq_le_tsum_renewalStep_mul_sq`: strict convexity.
* `Lattice.IsSupportingTilt.mul_sum_sq_le_tsum_renewalStep_mul_one_sub_cos`: aperiodicity.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

open Expansion

variable {d : ℕ} {p : unitInterval} {x : Site d} {t : Fin d → ℝ}

/-- One of the two signed steps in the direction `j` has a height in `[0, 1]`. -/
theorem exists_units_smul_step_height (t : Fin d → ℝ) (j : Fin d) :
    ∃ σ : ℤˣ, 0 ≤ tiltHeight t ((σ : ℤ) • step j) ∧ tiltHeight t ((σ : ℤ) • step j) ≤ 1 := by
  have h := abs_le.1 ((tiltHeight t).abs_step_le j)
  rcases le_total 0 (tiltHeight t (step j)) with h0 | h0
  · exact ⟨1, by simpa using h0, by simpa using h.2⟩
  · refine ⟨-1, ?_, ?_⟩ <;>
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg] <;> linarith

/-- **Coercivity in one coordinate.** For an even function `ψ ≥ 0` with
`ψ(a - 2 b) ≤ 5 (ψ(a) + ψ(b))` the mean of `ψ(h · y)` over the step kernel is at least a constant
times `ψ(h j)`. -/
theorem mul_le_tsum_renewalStep_mul (hp1 : p < 1) (ht : t ≠ 0) {ψ : ℝ → ℝ} (h0 : ∀ a, 0 ≤ ψ a)
    (heven : ∀ a, ψ (-a) = ψ a) (htri : ∀ a b, ψ (a - 2 * b) ≤ 5 * (ψ a + ψ b)) {h : Fin d → ℝ}
    (hs : Summable fun y : Site d => renewalStep p t true y * ψ (∑ i, h i * (y i : ℝ)))
    (j : Fin d) : (p : ℝ) ^ 3 * (1 - p) ^ (6 * d) / 5 * ψ (h j) ≤
      ∑' y : Site d, renewalStep p t true y * ψ (∑ i, h i * (y i : ℝ)) := by
  have hq : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  set c : ℝ := (p : ℝ) ^ 3 * (1 - p) ^ (6 * d)
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg p.property.1 3) (pow_nonneg hq _)
  have hbond : ∀ {i : Fin d} {σ : ℤˣ}, (tiltHeight t).HasAxis i σ →
      c ≤ renewalStep p t true ((σ : ℤ) • step i) := fun hi =>
    (mul_le_mul (pow_le_of_le_one p.property.1 p.property.2 three_ne_zero)
      (pow_le_pow_of_le_one hq (sub_le_self 1 p.property.1) (by omega)) (pow_nonneg hq _)
      p.property.1).trans (le_renewalStep_step hp1 hi true)
  have hnn : ∀ y : Site d, 0 ≤ renewalStep p t true y * ψ (∑ i, h i * (y i : ℝ)) := fun y =>
    mul_nonneg (renewalStep_nonneg p t true y) (h0 _)
  have hψ : ∀ σ : ℤˣ, ψ (((σ : ℤ) : ℝ) * h j) = ψ (h j) := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [heven]
  have hdot : ∀ (a : ℤ) (i : Fin d), ∑ k, h k * (((a • step i : Site d) k : ℤ) : ℝ) = a * h i :=
    fun a i => by simp [step_apply, mul_comm]
  obtain ⟨σ', hs0, hs1⟩ := exists_units_smul_step_height t j
  rcases hs1.eq_or_lt with h1 | h1
  · -- the bond in the direction `j` has height one
    calc c / 5 * ψ (h j) ≤ c * ψ (h j) :=
          mul_le_mul_of_nonneg_right (by linarith) (h0 _)
      _ ≤ renewalStep p t true ((σ' : ℤ) • step j) *
            ψ (∑ i, h i * ((((σ' : ℤ) • step j : Site d) i : ℤ) : ℝ)) := by
          rw [hdot, hψ]
          exact mul_le_mul_of_nonneg_right (hbond h1) (h0 _)
      _ ≤ _ := hs.le_tsum _ fun y _ => hnn y
  · -- the detour `2 s + s'` and the bond `s` of height one
    obtain ⟨i, σ, hi⟩ := exists_hasAxis_tiltHeight ht
    set s : Site d := (σ : ℤ) • step i
    set w : Site d := (2 * σ : ℤ) • step i + (σ' : ℤ) • step j
    have hne : w ≠ s := fun heq => by
      have hw : tiltHeight t w = 2 * tiltHeight t s + tiltHeight t ((σ' : ℤ) • step j) := by
        rw [map_add, mul_smul, two_smul, map_add, two_mul]
      rw [heq, show tiltHeight t s = 1 from hi] at hw
      linarith
    have hw : ∀ k, h k * (w k : ℝ) = h k * ((((2 * σ : ℤ) • step i : Site d) k : ℤ) : ℝ) +
        h k * ((((σ' : ℤ) • step j : Site d) k : ℤ) : ℝ) := fun k => by
      rw [← mul_add, ← Int.cast_add]
      rfl
    set a := ∑ k, h k * (w k : ℝ) with ha
    set b := ∑ k, h k * (s k : ℝ) with hb
    have hab : a - 2 * b = ((σ' : ℤ) : ℝ) * h j := by
      rw [ha, hb, hdot, sum_congr rfl fun k _ => hw k, sum_add_distrib, hdot, hdot]
      push_cast
      ring
    calc c / 5 * ψ (h j) = c / 5 * ψ (a - 2 * b) := by rw [hab, hψ]
      _ ≤ c / 5 * (5 * (ψ a + ψ b)) := mul_le_mul_of_nonneg_left (htri a b) (by positivity)
      _ = c * ψ a + c * ψ b := by ring
      _ ≤ renewalStep p t true w * ψ a + renewalStep p t true s * ψ b :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_renewalStep_detour hp1 hi hs0 h1 true) (h0 a))
            (mul_le_mul_of_nonneg_right (hbond hi) (h0 b))
      _ = ∑ y ∈ {w, s}, renewalStep p t true y * ψ (∑ i, h i * (y i : ℝ)) :=
          (sum_pair (f := fun y : Site d => renewalStep p t true y * ψ (∑ i, h i * (y i : ℝ)))
            hne).symm
      _ ≤ _ := hs.sum_le_tsum _ fun y _ => hnn y

/-- The sum over the coordinates of the bounds in one coordinate. -/
private theorem mul_sum_le_of_forall {c S : ℝ} (hd : 0 < d) {a : Fin d → ℝ}
    (h : ∀ j, c / 5 * a j ≤ S) : c / (5 * d) * ∑ j, a j ≤ S := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsum : ∑ j, c / 5 * a j ≤ d * S := by simpa using sum_le_card_nsmul univ _ _ fun j _ => h j
  rw [← mul_sum] at hsum
  calc c / (5 * d) * ∑ j, a j = (c / 5 * ∑ j, a j) / d := by field_simp
    _ ≤ S := (div_le_iff₀' hd').2 hsum

/-- The function `1 - cos` satisfies the inequality of `Lattice.mul_le_tsum_renewalStep_mul`. -/
private theorem one_sub_cos_sub_two_mul_le (a b : ℝ) :
    1 - Real.cos (a - 2 * b) ≤ 5 * ((1 - Real.cos a) + (1 - Real.cos b)) := by
  have hcos : ∀ θ : ℝ, 1 - Real.cos θ = 2 * |Real.sin (θ / 2)| ^ 2 := fun θ => by
    rw [sq_abs, Real.sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]
    ring
  have hsin : |Real.sin ((a - 2 * b) / 2)| ≤ |Real.sin (a / 2)| + 2 * |Real.sin (b / 2)| := by
    rw [show (a - 2 * b) / 2 = a / 2 - 2 * (b / 2) by ring, Real.sin_sub, Real.sin_two_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul, abs_mul, abs_mul, abs_two]
      exact (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans
        (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  rw [hcos, hcos, hcos]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith [sq_nonneg (2 * |Real.sin (a / 2)| - |Real.sin (b / 2)|)]

namespace IsSupportingTilt

/-- **Strict convexity of the Laplace transform of the step kernel** at the origin:
`∑ y, f(y) (h · y) ^ 2` is at least `p ^ 3 (1 - p) ^ (6 d) / (5 d)` times `∑ j, h j ^ 2`. -/
theorem mul_sum_sq_le_tsum_renewalStep_mul_sq (hl : 0 < invCorrLength d p)
    (ht : IsSupportingTilt p x t) (hn : invCorrLength d p ≤ d * ‖t‖) (h : Fin d → ℝ) :
    (p : ℝ) ^ 3 * (1 - p) ^ (6 * d) / (5 * d) * ∑ j, h j ^ 2 ≤
      ∑' y : Site d, renewalStep p t true y * (∑ i, h i * (y i : ℝ)) ^ 2 :=
  mul_sum_le_of_forall (dim_pos_of_invCorrLength_pos hl) fun j =>
    mul_le_tsum_renewalStep_mul (ψ := fun a => a ^ 2) (lt_one_of_invCorrLength_pos hl)
      (ne_zero_of_invCorrLength_le_mul_norm hl hn) sq_nonneg neg_sq
      (fun a b => by linarith [sq_nonneg (2 * a + b)])
      (summable_mul_sum_pow (cutLength_pos d p)
        (ht.summable_exp_mul_abs_renewalStep hl hn true) h 2) j

/-- **Aperiodicity of the step kernel**: for `θ ∈ [-π, π] ^ d` the sum
`∑ y, f(y) (1 - cos (θ · y))` is at least `2 p ^ 3 (1 - p) ^ (6 d) / (5 d π ^ 2)` times
`∑ j, θ j ^ 2`. -/
theorem mul_sum_sq_le_tsum_renewalStep_mul_one_sub_cos (hl : 0 < invCorrLength d p)
    (ht : IsSupportingTilt p x t) (hn : invCorrLength d p ≤ d * ‖t‖) {θ : Fin d → ℝ}
    (hθ : ∀ j, |θ j| ≤ Real.pi) :
    2 * ((p : ℝ) ^ 3 * (1 - p) ^ (6 * d)) / (5 * d * Real.pi ^ 2) * ∑ j, θ j ^ 2 ≤
      ∑' y : Site d, renewalStep p t true y * (1 - Real.cos (∑ i, θ i * (y i : ℝ))) := by
  have hc : 0 ≤ (p : ℝ) ^ 3 * (1 - p) ^ (6 * d) :=
    mul_nonneg (pow_nonneg p.property.1 3) (pow_nonneg (sub_nonneg.2 p.property.2) _)
  have hs : Summable fun y : Site d =>
      renewalStep p t true y * (1 - Real.cos (∑ i, θ i * (y i : ℝ))) :=
    ((ht.summable_renewalStep hl hn true).mul_right 2).of_nonneg_of_le
      (fun y => mul_nonneg (renewalStep_nonneg p t true y) (sub_nonneg.2 (Real.cos_le_one _)))
      fun y => mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (∑ i, θ i * (y i : ℝ))])
        (renewalStep_nonneg p t true y)
  have h := mul_sum_le_of_forall (dim_pos_of_invCorrLength_pos hl) fun j =>
    mul_le_tsum_renewalStep_mul (ψ := fun a => 1 - Real.cos a) (lt_one_of_invCorrLength_pos hl)
      (ne_zero_of_invCorrLength_le_mul_norm hl hn) (fun a => sub_nonneg.2 (Real.cos_le_one a))
      (fun a => by rw [Real.cos_neg]) one_sub_cos_sub_two_mul_le hs j
  refine le_trans ?_ h
  have hcos : ∑ j, 2 / Real.pi ^ 2 * θ j ^ 2 ≤ ∑ j, (1 - Real.cos (θ j)) :=
    sum_le_sum fun j _ => by linarith [Real.cos_le_one_sub_mul_cos_sq (hθ j)]
  rw [← mul_sum] at hcos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcos (by positivity))
  ring

end IsSupportingTilt

end Percolation.Lattice
