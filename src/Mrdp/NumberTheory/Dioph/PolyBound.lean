/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.Dioph
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Congruences and monotone majorants of polynomials

Two facts about the integer polynomials `Poly α` of `Mathlib.NumberTheory.Dioph`:
* `Poly.modEq_of_forall_modEq`: if `v i ≡ w i [MOD n]` for every variable `i`, then
  `p v ≡ p w [ZMOD n]`;
* `Poly.exists_monotone_majorant`: every polynomial `p` has a polynomial majorant `q`,
  `|p v| ≤ q v`, which is monotone in `v`.

Both are used in the proof of the bounded universal quantifier theorem, M. Davis, *Hilbert's tenth
problem is unsolvable*, Amer. Math. Monthly 80 (1973), §5: the congruence in Lemma 5.2, the
majorant in the construction of the bound `Q` in the proof of Theorem 5.1 (Davis builds `Q` from
the absolute values of the coefficients of `P`).
-/

@[expose] public section

namespace Poly

variable {α : Type*}

/-- A polynomial respects congruences of its variables. -/
theorem modEq_of_forall_modEq (p : Poly α) {n : ℕ} {v w : α → ℕ}
    (h : ∀ i, v i ≡ w i [MOD n]) : p v ≡ p w [ZMOD n] := by
  induction p using Poly.induction with
  | H1 i =>
    exact Int.natCast_modEq_iff.mpr (h i)
  | H2 c =>
    exact Int.ModEq.refl _
  | H3 f g hf hg =>
    exact Int.ModEq.sub hf hg
  | H4 f g hf hg =>
    exact Int.ModEq.mul hf hg

/-- Every polynomial has a monotone polynomial majorant of its absolute value. -/
theorem exists_monotone_majorant (p : Poly α) :
    ∃ q : Poly α, (∀ v, |p v| ≤ q v) ∧ ∀ v w : α → ℕ, v ≤ w → q v ≤ q w := by
  induction p using Poly.induction with
  | H1 i =>
    refine ⟨Poly.proj i, fun v => ?_, fun v w hvw => ?_⟩
    · simp [Poly.proj_apply]
    · simp only [Poly.proj_apply]
      exact_mod_cast hvw i
  | H2 c =>
    refine ⟨Poly.const |c|, fun v => ?_, fun v w _ => ?_⟩
    · simp [Poly.const_apply]
    · simp [Poly.const_apply]
  | H3 f g hf hg =>
    obtain ⟨q₁, h₁, m₁⟩ := hf
    obtain ⟨q₂, h₂, m₂⟩ := hg
    refine ⟨q₁ + q₂, fun v => ?_, fun v w hvw => ?_⟩
    · calc |(f - g) v| = |f v - g v| := rfl
        _ ≤ |f v| + |g v| := abs_sub _ _
        _ ≤ q₁ v + q₂ v := add_le_add (h₁ v) (h₂ v)
    · exact add_le_add (m₁ v w hvw) (m₂ v w hvw)
  | H4 f g hf hg =>
    obtain ⟨q₁, h₁, m₁⟩ := hf
    obtain ⟨q₂, h₂, m₂⟩ := hg
    refine ⟨q₁ * q₂, fun v => ?_, fun v w hvw => ?_⟩
    · calc |(f * g) v| = |f v| * |g v| := by rw [mul_apply, abs_mul]
        _ ≤ q₁ v * q₂ v :=
          mul_le_mul (h₁ v) (h₂ v) (abs_nonneg _) ((abs_nonneg _).trans (h₁ v))
    · exact mul_le_mul (m₁ v w hvw) (m₂ v w hvw) ((abs_nonneg _).trans (h₂ v))
        ((abs_nonneg _).trans (h₁ w))

end Poly
