/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList

/-!
# Rounding

A polynomial with integer coefficients that is small at real numbers close to integers vanishes at
these integers, because an integer of absolute value less than `1` is `0`.

* `PolyList.UsesOnly.eval_intCast_eq_zero`: the general form, with one bound `T` for the numbers and
  for the integers;
* `PolyList.UsesOnly.eval_natCast_eq_zero`: the form for nonnegative numbers `r ≤ A`; the integers
  need no bound, and an integer next to a number `r ≥ 1` is positive.
-/

@[expose] public section

namespace PosetLaws.PolyList

variable {V : Type*} {Q : PolyList V} {S : Set V}

/-- **Rounding.** Let `Q` have degree at most `δ`, let the real numbers `r a` and the integers `k a`
have absolute value at most `T`, `T ≥ 1`, and let `|r a - k a| ≤ ε`, where `ε` is small:
`2 δ N T ^ (δ - 1) ε ≤ 1` for the sum `N` of the absolute values of the coefficients. If
`|Q(r)| < 1 / 2`, then `Q(k) = 0`. -/
theorem UsesOnly.eval_intCast_eq_zero (hQ : Q.UsesOnly S) {δ : ℕ} (hδ : Q.degree ≤ δ) {T ε : ℝ}
    (hT : 1 ≤ T) (hε : 0 ≤ ε) {r : V → ℝ} {k : V → ℤ} (hr : ∀ a ∈ S, |r a| ≤ T)
    (hk : ∀ a ∈ S, |(k a : ℝ)| ≤ T) (h : ∀ a ∈ S, |r a - k a| ≤ ε)
    (hsmall : 2 * (Q.coeffSum * δ * T ^ (δ - 1) * ε) ≤ 1) (hv : |Q.eval r| < 1 / 2) :
    Q.eval (fun a => (k a : ℝ)) = 0 := by
  have h₁ := hQ.abs_eval_sub_le hδ hT hε hr hk h
  obtain ⟨n, hn⟩ := hQ.exists_int_eval_eq (μ := fun a => (k a : ℝ)) fun a _ => ⟨k a, rfl⟩
  rw [hn] at h₁ ⊢
  have h₂ : |(n : ℝ)| < 1 := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) (Q.eval r)
    rw [abs_sub_comm] at this
    linarith
  have h₃ : |n| < 1 := by exact_mod_cast h₂
  rw [Int.abs_lt_one_iff.1 h₃, Int.cast_zero]

/-- **Rounding, for nonnegative numbers.** Let `Q` have degree at most `δ`, `δ ≥ 1`, and let `N ≥ 1`
be at least the sum of the absolute values of its coefficients. Let the real numbers `r a` lie in
`[0, A]`, `A ≥ 1`, and let the integers `k a ≥ 0` satisfy `|r a - k a| ≤ ε` with
`2 δ N (A + 1) ^ (δ - 1) ε ≤ 1`. If `|Q(r)| < 1 / 2`, then `Q(k) = 0`, and `k a ≥ 1` wherever
`r a ≥ 1`. -/
theorem UsesOnly.eval_natCast_eq_zero (hQ : Q.UsesOnly S) {δ N : ℕ} (hδ₁ : 1 ≤ δ)
    (hδ : Q.degree ≤ δ) (hN₁ : 1 ≤ N) (hN : Q.coeffSum ≤ N) {A ε : ℝ} (hA : 1 ≤ A) {r : V → ℝ}
    {k : V → ℕ} (hr₀ : ∀ a ∈ S, 0 ≤ r a) (hr : ∀ a ∈ S, r a ≤ A) (h : ∀ a ∈ S, |r a - k a| ≤ ε)
    (hsmall : 2 * δ * N * (A + 1) ^ (δ - 1) * ε ≤ 1) (hv : |Q.eval r| < 1 / 2) :
    Q.eval (fun a => (k a : ℝ)) = 0 ∧ ∀ a ∈ S, 1 ≤ r a → 1 ≤ k a := by
  have hc : (2 : ℝ) ≤ 2 * δ * N * (A + 1) ^ (δ - 1) := by
    have h₁ : (1 : ℝ) ≤ δ := by exact_mod_cast hδ₁
    have h₂ : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
    have h₃ : (1 : ℝ) ≤ (A + 1) ^ (δ - 1) := one_le_pow₀ (by linarith)
    calc (2 : ℝ) = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  -- `ε` may be negative if `S` is empty
  have hsmall' : 2 * δ * N * (A + 1) ^ (δ - 1) * max ε 0 ≤ 1 := by
    rcases le_total ε 0 with h₀ | h₀
    · simp [max_eq_right h₀]
    · rwa [max_eq_left h₀]
  have hε₀ : 0 ≤ max ε 0 := le_max_right _ _
  have hε₁ : max ε 0 ≤ 1 / 2 := by
    have := (mul_le_mul_of_nonneg_right hc hε₀).trans hsmall'
    linarith
  have h' : ∀ a ∈ S, |r a - k a| ≤ max ε 0 := fun a ha => (h a ha).trans (le_max_left _ _)
  refine ⟨?_, fun a ha hra => ?_⟩
  · refine hQ.eval_intCast_eq_zero (k := fun a => k a) hδ (T := A + 1) (by linarith) hε₀
      (fun a ha => ?_) (fun a ha => ?_) (by simpa using h') (le_trans ?_ hsmall') hv
    · rw [abs_of_nonneg (hr₀ a ha)]
      linarith [hr a ha]
    · have := (abs_le.1 (h' a ha)).1
      rw [Int.cast_natCast, Nat.abs_cast]
      linarith [hr a ha]
    · have : (Q.coeffSum : ℝ) ≤ N := by exact_mod_cast hN
      have hA₀ : 0 ≤ A + 1 := by linarith
      calc 2 * (Q.coeffSum * δ * (A + 1) ^ (δ - 1) * max ε 0)
          ≤ 2 * (N * δ * (A + 1) ^ (δ - 1) * max ε 0) := by gcongr
        _ = _ := by ring
  · have h₁ := (abs_le.1 (h' a ha)).2
    have h₂ : (0 : ℝ) < k a := by linarith
    exact_mod_cast h₂

end PosetLaws.PolyList
