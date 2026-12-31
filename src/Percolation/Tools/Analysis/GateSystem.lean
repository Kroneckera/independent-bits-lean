/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import Mathlib.Tactic.LinearCombination

/-!
# Error propagation through polynomial gates

Each gate is an equation `L * u = R`, where the polynomials `L` and `R` only read inputs
and earlier gates. A lower bound on the exact multiplier and an upper bound on the combined
Lipschitz constants control the error in each output. See `GUIDE.md` §10.
-/

@[expose] public section

open PosetLaws

namespace Percolation

/-- Unit-cube evaluation is Lipschitz on the variables read by the polynomial. -/
theorem abs_eval_sub_eval_le_of_Icc {α : Type*} (P : PolyList α) {x y : α → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ t ∈ P, ∀ a ∈ t.2, x a ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ t ∈ P, ∀ a ∈ t.2, y a ∈ Set.Icc (0 : ℝ) 1)
    (hxy : ∀ t ∈ P, ∀ a ∈ t.2, |x a - y a| ≤ δ) :
    |P.eval x - P.eval y| ≤ ((P.degree : ℝ) * (P.coeffSum : ℝ)) * δ := by
  let S := {a | x a ∈ Set.Icc (0 : ℝ) 1 ∧ y a ∈ Set.Icc (0 : ℝ) 1 ∧ |x a - y a| ≤ δ}
  have hP : P.UsesOnly S := fun t ht a ha => ⟨hx t ht a ha, hy t ht a ha, hxy t ht a ha⟩
  have hu {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) : |z| ≤ 1 := (abs_of_nonneg hz.1).trans_le hz.2
  have h := hP.abs_eval_sub_le (m := P.degree) le_rfl (T := 1) le_rfl hδ
    (fun _ ha => hu ha.1) (fun _ ha => hu ha.2.1) (fun _ ha => ha.2.2)
  rwa [one_pow, mul_one, mul_comm (P.coeffSum : ℝ)] at h

private theorem gate_error_le {a b c d x y η : ℝ} (hc : 1 / 2 ≤ c) (hx : x ∈ Set.Icc 0 1)
    (h : |a * x - b| ≤ η) (he : c * y = d) :
    |x - y| ≤ 2 * (η + (|a - c| + |b - d|)) := by
  have key : c * (x - y) = (a * x - b) + (c - a) * x + (b - d) := by
    rw [← he]; ring
  have h₁ : |(c - a) * x| ≤ |a - c| := by
    rw [abs_mul, abs_sub_comm c a, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  calc |x - y| ≤ 2 * |c * (x - y)| := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hc), ← mul_assoc]
        exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    _ ≤ _ := by
        rw [key, ← add_assoc η]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add h h₁)) le_rfl)) zero_le_two

private theorem gate_scale_le {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (n : ℕ) :
    2 * (η + L * ((2 + 2 * L) ^ n * η)) ≤ (2 + 2 * L) ^ (n + 1) * η := by
  have hK : 1 ≤ (2 + 2 * L) ^ n := one_le_pow₀ (by linarith)
  have he := le_mul_of_one_le_left hη hK
  rw [pow_succ]
  linear_combination 2 * he

/-- Stability of a sequence of scaled polynomial gates. -/
theorem scaled_gate_propagation_le {α : Type*} {J : ℕ} (g : Fin J → α)
    (lhs rhs : Fin J → PolyList α) {x y : α → ℝ} {η L₀ : ℝ}
    (hη : 0 ≤ η) (hL₀ : 0 ≤ L₀)
    (hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ a, y a ∈ Set.Icc (0 : ℝ) 1)
    (hbase : ∀ a, (∀ k : Fin J, a ≠ g k) → x a = y a)
    (horder_l : ∀ k : Fin J, ∀ t ∈ lhs k, ∀ a ∈ t.2,
      (∀ i : Fin J, a ≠ g i) ∨ ∃ i : Fin J, i.val < k.val ∧ a = g i)
    (horder_r : ∀ k : Fin J, ∀ t ∈ rhs k, ∀ a ∈ t.2,
      (∀ i : Fin J, a ≠ g i) ∨ ∃ i : Fin J, i.val < k.val ∧ a = g i)
    (hlip : ∀ k : Fin J,
      ((lhs k).degree : ℝ) * ((lhs k).coeffSum : ℝ) +
      ((rhs k).degree : ℝ) * ((rhs k).coeffSum : ℝ) ≤ L₀)
    (hlhs_ge : ∀ k : Fin J, (1 / 2 : ℝ) ≤ (lhs k).eval y)
    (hgate_x : ∀ k : Fin J, |(lhs k).eval x * x (g k) - (rhs k).eval x| ≤ η)
    (hgate_y : ∀ k : Fin J, (lhs k).eval y * y (g k) = (rhs k).eval y) :
    ∀ k : Fin J, |x (g k) - y (g k)| ≤ (2 + 2 * L₀) ^ (k.val + 1) * η := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    let δ := (2 + 2 * L₀) ^ k.val * η
    have hδ : 0 ≤ δ := by unfold δ; positivity
    have hbound (P : PolyList α) (ho : ∀ t ∈ P, ∀ a ∈ t.2,
        (∀ i : Fin J, a ≠ g i) ∨ ∃ i : Fin J, i.val < k.val ∧ a = g i) :
        |P.eval x - P.eval y| ≤ P.degree * (P.coeffSum : ℝ) * δ := by
      refine abs_eval_sub_eval_le_of_Icc P hδ (fun _ _ a _ => hx a) (fun _ _ a _ => hy a) ?_
      intro t ht a ha
      rcases ho t ht a ha with h | ⟨i, hi, rfl⟩
      · rw [hbase a h, sub_self, abs_zero]; exact hδ
      · exact (ih i hi).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith only [hL₀]) hi) hη)
    refine (gate_error_le (hlhs_ge k) (hx _) (hgate_x k) (hgate_y k)).trans ?_
    refine le_trans ?_ (gate_scale_le hL₀ hη k.val)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le_two
    refine (add_le_add (hbound _ (horder_l k)) (hbound _ (horder_r k))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hlip k) hδ

end Percolation
