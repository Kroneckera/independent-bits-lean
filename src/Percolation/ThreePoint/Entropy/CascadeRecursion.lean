/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Percolation.Tools.Analysis.QuadraticRecursion

/-!
# The binary cascade: the recursion

Outline: `GUIDE.md` §7.6. Source: the tree cascades of the necessary conditions on the coefficients
of entropy bounds for the root covariance (recursion and ratio).

`IsCascade α β γ` says that `(α, β, γ)` follows the recursion of the binary cascade with fair tree
edges: `α' = α (1 - α/4 - β/2) / Z`, `β' = β (1 - β/4 - α/2) / Z`, `Z = 1 - αβ/2`,
`γ' = γ (1 - γ/4)`, from admissible initial values. This file proves the first estimates.

* `IsCascade.bounds`: the invariants `0 < β < α`, `α + β ≤ 1`, `α < γ ≤ 1`.
* `IsCascade.tendsto_gamma`, `IsCascade.sum_alpha_le`, `IsCascade.sum_gamma_sq_le`: `γ → 0`, the
  partial sums of `α` are at most `4 log (γ 0 / γ n)`, and `∑ γ²` is bounded.
* `IsCascade.exists_beta_le`: the ratio `β / α` decays like a power of `γ`, so
  `β ≤ K γ ^ (1 + θ)`.
-/

@[expose] public section

open Finset Filter Topology

namespace Percolation

/-! ### The recursion of the cascade -/

/-- Sequences that satisfy the recursion of the binary cascade with fair tree edges, from admissible
initial values. -/
structure IsCascade (α β γ : ℕ → ℝ) : Prop where
  alpha_zero_pos : 0 < α 0
  beta_zero_pos : 0 < β 0
  beta_zero_lt : β 0 < α 0
  add_zero_le_one : α 0 + β 0 ≤ 1
  alpha_zero_lt : α 0 < γ 0
  gamma_zero_le_one : γ 0 ≤ 1
  alpha_succ : ∀ n, α (n + 1) = α n * (1 - α n / 4 - β n / 2) / (1 - α n * β n / 2)
  beta_succ : ∀ n, β (n + 1) = β n * (1 - β n / 4 - α n / 2) / (1 - α n * β n / 2)
  gamma_succ : ∀ n, γ (n + 1) = γ n * (1 - γ n / 4)

namespace IsCascade

variable {α β γ : ℕ → ℝ} (h : IsCascade α β γ)
include h

/-- **The recursion of `g = γ - α`**: `g' = g (1 - α/2 - g/4) + (α β / 2) (1 - α')`. -/
theorem gamma_sub_alpha_succ (n : ℕ) (hZ : α n * β n ≠ 2) :
    γ (n + 1) - α (n + 1) =
      (γ n - α n) * (1 - α n / 2 - (γ n - α n) / 4) + α n * β n / 2 * (1 - α (n + 1)) := by
  have hZ' : 1 - α n * β n / 2 ≠ 0 := fun h0 => hZ (by linarith)
  rw [h.gamma_succ, h.alpha_succ]
  field_simp
  ring

private theorem bounds_succ_ab (n : ℕ) (ha : 0 < α n) (hb : 0 < β n) (hba : β n < α n)
    (hab : α n + β n ≤ 1) :
    0 < α (n + 1) ∧ 0 < β (n + 1) ∧ β (n + 1) < α (n + 1) ∧
      α (n + 1) + β (n + 1) ≤ 1 := by
  have hb1 : β n ≤ 1 := (le_add_of_nonneg_left ha.le).trans hab
  have ha1 : α n ≤ 1 := (le_add_of_nonneg_right hb.le).trans hab
  have hαβ : α n * β n ≤ α n := mul_le_of_le_one_right ha.le hb1
  have hZ : 0 < 1 - α n * β n / 2 := by linarith only [hαβ, ha1]
  have hDa : 0 < 1 - α n / 4 - β n / 2 := by linarith only [hab, ha, hb]
  have hDb : 0 < 1 - β n / 4 - α n / 2 := by linarith only [hab, ha, hb]
  have ha' : 0 < α (n + 1) := by rw [h.alpha_succ]; exact div_pos (mul_pos ha hDa) hZ
  have hb' : 0 < β (n + 1) := by rw [h.beta_succ]; exact div_pos (mul_pos hb hDb) hZ
  refine ⟨ha', hb', ?_, ?_⟩
  · rw [h.alpha_succ, h.beta_succ, div_lt_div_iff_of_pos_right hZ]
    have hk := mul_pos (sub_pos.2 hba)
      (by linarith only [hab, ha, hb] : (0 : ℝ) < 1 - (α n + β n) / 4)
    linarith only [hk]
  · rw [h.alpha_succ, h.beta_succ, ← add_div, div_le_one hZ]
    linarith only [sq_nonneg (α n + β n - 2)]

/-- The invariant `α < γ ≤ 1` propagates to step `n + 1`. -/
private theorem bounds_succ_g (n : ℕ) (ha : 0 < α n) (hb : 0 < β n) (hba : β n < α n)
    (hab : α n + β n ≤ 1) (hag : α n < γ n) (hg : γ n ≤ 1) :
    α (n + 1) < γ (n + 1) ∧ γ (n + 1) ≤ 1 := by
  obtain ⟨ha', hb', -, hab'⟩ := bounds_succ_ab h n ha hb hba hab
  have hb1 : β n ≤ 1 := (le_add_of_nonneg_left ha.le).trans hab
  have ha1 : α n ≤ 1 := (le_add_of_nonneg_right hb.le).trans hab
  have hαβ : α n * β n < 2 :=
    lt_of_le_of_lt (mul_le_of_le_one_right ha.le hb1) (lt_of_le_of_lt ha1 one_lt_two)
  have hγ0 : 0 ≤ γ n := (ha.trans hag).le
  refine ⟨?_, ?_⟩
  · have hs := h.gamma_sub_alpha_succ n hαβ.ne
    have h1 : 0 < 1 - α n / 2 - (γ n - α n) / 4 := by linarith only [hg, ha1]
    have h2 : 0 < 1 - α (n + 1) := sub_pos.2 ((lt_add_of_pos_right _ hb').trans_le hab')
    have h3 : 0 < (γ n - α n) * (1 - α n / 2 - (γ n - α n) / 4) +
        α n * β n / 2 * (1 - α (n + 1)) :=
      add_pos (mul_pos (sub_pos.2 hag) h1) (mul_pos (div_pos (mul_pos ha hb) two_pos) h2)
    exact sub_pos.1 (by rw [hs]; exact h3)
  · rw [h.gamma_succ]
    exact (mul_le_of_le_one_right hγ0 (sub_le_self 1 (div_nonneg hγ0 (by norm_num)))).trans hg

/-- **The invariants**: `0 < β < α`, `α + β ≤ 1`, `α < γ ≤ 1`. -/
theorem bounds (n : ℕ) :
    0 < α n ∧ 0 < β n ∧ β n < α n ∧ α n + β n ≤ 1 ∧ α n < γ n ∧ γ n ≤ 1 := by
  induction n with
  | zero => exact ⟨h.alpha_zero_pos, h.beta_zero_pos, h.beta_zero_lt, h.add_zero_le_one,
      h.alpha_zero_lt, h.gamma_zero_le_one⟩
  | succ n ih =>
    obtain ⟨ha, hb, hba, hab, hag, hg⟩ := ih
    obtain ⟨ha', hb', hba', hab'⟩ := bounds_succ_ab h n ha hb hba hab
    obtain ⟨hag', hg'⟩ := bounds_succ_g h n ha hb hba hab hag hg
    exact ⟨ha', hb', hba', hab', hag', hg'⟩

/-- The sequence `γ` is positive. -/
theorem gamma_pos (m : ℕ) : 0 < γ m :=
  lt_trans (bounds h m).1 (bounds h m).2.2.2.2.1

/-- The sequence `γ` is at most one. -/
theorem gamma_le_one (m : ℕ) : γ m ≤ 1 :=
  (bounds h m).2.2.2.2.2

/-- One step of `γ` lowers `log γ` by at least `γ / 4`. -/
theorem div_four_le_log (n : ℕ) : γ n / 4 ≤ Real.log (γ n / γ (n + 1)) := by
  have hγ0 := gamma_pos h n
  have hγ1 := gamma_le_one h n
  have hq : 0 < 1 - γ n / 4 := by linarith
  have hq' : 1 - γ n / 4 ≠ 0 := hq.ne'
  have hkey : γ n / γ (n + 1) = (1 - γ n / 4)⁻¹ := by
    rw [h.gamma_succ n, div_mul_cancel_left₀ hγ0.ne']
  rw [hkey, Real.log_inv]
  have := Real.log_le_sub_one_of_pos hq
  linarith

/-- One step of `γ` lowers `log γ` by at most `γ / 3`. -/
theorem log_le_div_three (n : ℕ) : Real.log (γ n / γ (n + 1)) ≤ γ n / 3 := by
  have hγ0 := gamma_pos h n
  have hγ1 := gamma_le_one h n
  have hq : 0 < 1 - γ n / 4 :=
    sub_pos.2 ((div_le_div_of_nonneg_right hγ1 (by norm_num : (0:ℝ) ≤ 4)).trans_lt
      (by norm_num))
  have hq' : 1 - γ n / 4 ≠ 0 := hq.ne'
  have hkey : γ n / γ (n + 1) = (1 - γ n / 4)⁻¹ := by
    rw [h.gamma_succ n, div_mul_cancel_left₀ hγ0.ne']
  have hL : 0 < γ n / γ (n + 1) := div_pos hγ0 (gamma_pos h (n + 1))
  have hL1 : γ n / γ (n + 1) * (1 - γ n / 4) = 1 := by
    rw [hkey]
    exact inv_mul_cancel₀ hq'
  have hL2 : γ n / γ (n + 1) * (3 / 4) ≤ γ n / γ (n + 1) * (1 - γ n / 4) :=
    mul_le_mul_of_nonneg_left (by linarith only [hγ1]) hL.le
  have hLle : γ n / γ (n + 1) ≤ 4 / 3 := by linarith only [hL1, hL2]
  have hLx : γ n / γ (n + 1) - 1 = γ n / γ (n + 1) * (γ n / 4) := by
    linear_combination hL1
  have hmul : γ n / γ (n + 1) * (γ n / 4) ≤ 4 / 3 * (γ n / 4) :=
    mul_le_mul_of_nonneg_right hLle (div_nonneg hγ0.le (by norm_num))
  have := Real.log_le_sub_one_of_pos hL
  linarith only [this, hLx, hmul]

/-- The partial sums of `α` are at most `4 log (γ₀ / γₙ)`. -/
theorem sum_alpha_le (n : ℕ) : ∑ j ∈ range n, α j ≤ 4 * Real.log (γ 0 / γ n) := by
  have htel : ∑ j ∈ range n, Real.log (γ j / γ (j + 1)) = Real.log (γ 0 / γ n) := by
    have hsplit : ∀ j ∈ range n, Real.log (γ j / γ (j + 1)) =
        Real.log (γ j) - Real.log (γ (j + 1)) :=
      fun j _ => Real.log_div (gamma_pos h j).ne' (gamma_pos h (j + 1)).ne'
    rw [sum_congr rfl hsplit, Real.log_div (gamma_pos h 0).ne' (gamma_pos h n).ne']
    exact sum_range_sub' (fun j => Real.log (γ j)) n
  have hbound : ∀ j ∈ range n, α j ≤ 4 * Real.log (γ j / γ (j + 1)) := by
    intro j _
    have h1 := div_four_le_log h j
    have h2 := (bounds h j).2.2.2.2.1
    linarith
  calc ∑ j ∈ range n, α j
      ≤ ∑ j ∈ range n, 4 * Real.log (γ j / γ (j + 1)) := sum_le_sum hbound
    _ = 4 * ∑ j ∈ range n, Real.log (γ j / γ (j + 1)) := by rw [mul_sum]
    _ = 4 * Real.log (γ 0 / γ n) := by rw [htel]

/-- The squares of `γ` are summable: `γ² = 4 (γ - γ')`. -/
theorem sum_gamma_sq_le (n : ℕ) : ∑ j ∈ range n, γ j ^ 2 ≤ 4 := by
  have hsq : ∀ j ∈ range n, γ j ^ 2 = 4 * (γ j - γ (j + 1)) := by
    intro j _
    rw [h.gamma_succ j]
    ring
  have hγn := gamma_pos h n
  have h0 := gamma_le_one h 0
  calc ∑ j ∈ range n, γ j ^ 2 = ∑ j ∈ range n, 4 * (γ j - γ (j + 1)) := sum_congr rfl hsq
    _ = 4 * (γ 0 - γ n) := by rw [← mul_sum, sum_range_sub' γ n]
    _ ≤ 4 := by linarith

/-- `γ` follows the recursion `y' = y (1 - c y)` with `c = 1 / 4`. -/
private theorem gamma_succ' (n : ℕ) : γ (n + 1) = γ n * (1 - 1 / 4 * γ n) := by
  rw [h.gamma_succ]
  ring

/-- `γ` tends to zero. -/
theorem tendsto_gamma : Tendsto γ atTop (𝓝 0) :=
  tendsto_zero_of_quadraticRecursion (by norm_num) (gamma_pos h 0)
    (by linarith [gamma_le_one h 0]) (gamma_succ' h)

omit h in
/-- One step of `1 / α`: `1 / α' ≤ 1 / α + 3 / 2` for `α' = α (1 - α / 4 - β / 2) / Z`. -/
private theorem inv_alpha_step_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hab : a + b ≤ 1) :
    1 / (a * (1 - a / 4 - b / 2) / (1 - a * b / 2)) ≤ 1 / a + 3 / 2 := by
  have hb1 : b ≤ 1 := (le_add_of_nonneg_left ha.le).trans hab
  have ha1 : a ≤ 1 := (le_add_of_nonneg_right hb.le).trans hab
  have hab1 : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hD : 0 < 1 - a / 4 - b / 2 := by linarith only [hab, ha, hb]
  have hZ : 0 < 1 - a * b / 2 := by linarith only [hab1, ha1]
  have haD : 0 < a * (1 - a / 4 - b / 2) := mul_pos ha hD
  have e : 1 / a * (a * (1 - a / 4 - b / 2)) = 1 - a / 4 - b / 2 := by
    rw [← mul_assoc, one_div_mul_cancel ha.ne', one_mul]
  rw [one_div_div, div_le_iff₀ haD, add_mul, e]
  have h1 : 0 ≤ a * (1 - a) := mul_nonneg ha.le (by linarith only [ha1])
  have h2 : 0 ≤ a * (1 - b) := mul_nonneg ha.le (by linarith only [hb1])
  linarith only [h1, h2, hba, ha]

/-- `1 / α n` grows at most linearly. -/
private theorem inv_alpha_le_linear (n : ℕ) : 1 / α n ≤ 1 / α 0 + 3 / 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ha, hb, hba, hab, -, -⟩ := h.bounds n
    have hstep : 1 / α (n + 1) ≤ 1 / α n + 3 / 2 := by
      rw [h.alpha_succ]
      exact inv_alpha_step_le ha hb hba hab
    push_cast
    linarith only [hstep, ih]

/-- `α` is comparable to `γ` from below. -/
theorem mul_gamma_le_alpha (n : ℕ) : α 0 / (1 + 6 * α 0) * γ n ≤ α n := by
  obtain ⟨ha, -, -, -, hag, hg⟩ := h.bounds n
  have ha0 := h.alpha_zero_pos
  have hg0 : 0 < γ 0 := lt_trans ha0 h.alpha_zero_lt
  have hgpos : 0 < γ n := lt_trans ha hag
  have h1 := inv_alpha_le_linear h n
  have h2 := add_natCast_mul_le_one_div (by norm_num) hg0 (by linarith [gamma_le_one h 0])
    (gamma_succ' h) n
  have hn : (n : ℝ) / 4 ≤ 1 / γ n := by linarith [one_div_pos.2 hg0]
  have hnx : (n : ℝ) * γ n ≤ 4 := by
    have := mul_le_mul_of_nonneg_right hn hgpos.le
    rw [one_div_mul_cancel hgpos.ne'] at this
    linarith only [this]
  have hAx : 1 / α 0 * γ n ≤ 1 / α 0 := mul_le_of_le_one_right (one_div_pos.2 ha0).le hg
  have hu : 1 / α n * γ n ≤ (1 / α 0 + 3 / 2 * n) * γ n :=
    mul_le_mul_of_nonneg_right h1 hgpos.le
  have h3 : 1 / α n * γ n ≤ 1 / α 0 + 6 :=
    calc 1 / α n * γ n ≤ (1 / α 0 + 3 / 2 * n) * γ n := hu
      _ = 1 / α 0 * γ n + 3 / 2 * (n * γ n) := by ring
      _ ≤ 1 / α 0 + 3 / 2 * 4 :=
        add_le_add hAx (mul_le_mul_of_nonneg_left hnx (by norm_num))
      _ = 1 / α 0 + 6 := by norm_num
  have key : α 0 * γ n ≤ α n * (1 + 6 * α 0) := by
    have hm := mul_le_mul_of_nonneg_left h3 (mul_pos ha0 ha).le
    have e1 : α 0 * α n * (1 / α n * γ n) = α 0 * γ n := by
      calc α 0 * α n * (1 / α n * γ n) = α 0 * (α n * (1 / α n)) * γ n := by ring
        _ = α 0 * γ n := by rw [mul_one_div_cancel ha.ne', mul_one]
    have e2 : α 0 * α n * (1 / α 0 + 6) = α n * (1 + 6 * α 0) := by
      calc α 0 * α n * (1 / α 0 + 6) = α n * (α 0 * (1 / α 0)) + 6 * α 0 * α n := by ring
        _ = α n * (1 + 6 * α 0) := by rw [mul_one_div_cancel ha0.ne']; ring
    rw [e1, e2] at hm
    exact hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact key

/-- **Telescoping powers**: `Σ γⱼ ^ (1 + η) ≤ (4 / η) γ₀ ^ η` for `0 < η ≤ 1`. -/
theorem sum_rpow_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, γ j ^ (1 + η) ≤ 4 / η * γ 0 ^ η := by
  have hstep : ∀ j : ℕ, η / 4 * γ j ^ (1 + η) ≤ γ j ^ η - γ (j + 1) ^ η := by
    intro j
    have hγ0 := gamma_pos h j
    have hγ1 := gamma_le_one h j
    have hq : 0 ≤ 1 - γ j / 4 := by linarith
    have hb : (1 - γ j / 4) ^ η ≤ 1 - η * (γ j / 4) := by
      have := rpow_one_add_le_one_add_mul_self (s := -(γ j / 4)) (by linarith) hη.le hη1
      have e : (1 : ℝ) + -(γ j / 4) = 1 - γ j / 4 := by ring
      rw [e] at this
      linarith
    have e1 : γ (j + 1) ^ η = γ j ^ η * (1 - γ j / 4) ^ η := by
      rw [h.gamma_succ j, Real.mul_rpow hγ0.le hq]
    have e2 : γ j ^ (1 + η) = γ j * γ j ^ η := by
      rw [Real.rpow_add hγ0, Real.rpow_one]
    have hmul : γ j ^ η * (1 - γ j / 4) ^ η ≤ γ j ^ η * (1 - η * (γ j / 4)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hγ0.le η)
    rw [e1, e2]
    linarith
  have hsum : ∀ n : ℕ,
      η / 4 * ∑ j ∈ range n, γ j ^ (1 + η) ≤ γ 0 ^ η - γ n ^ η := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      linarith [hstep m]
  have hnn : 0 ≤ γ n ^ η := Real.rpow_nonneg (gamma_pos h n).le η
  have hS := hsum n
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith

private theorem beta_div_alpha_succ_le (n : ℕ) :
    β (n + 1) / α (n + 1) ≤ β n / α n * (1 - (α n - β n) / 4) := by
  obtain ⟨ha, hb, hba, hab, -, -⟩ := bounds h n
  have hZ : 0 < 1 - α n * β n / 2 := by
    have hb1 : β n ≤ 1 := by linarith
    have hab1 : α n * β n ≤ 1 := (mul_le_of_le_one_right ha.le hb1).trans (by linarith)
    linarith
  have hZ' : 1 - α n * β n / 2 ≠ 0 := hZ.ne'
  have hDa : 0 < 1 - α n / 4 - β n / 2 := by linarith
  have hDa': 1 - α n / 4 - β n / 2 ≠ 0 := hDa.ne'
  have ha' : α n ≠ 0 := ha.ne'
  have hratio : β (n + 1) / α (n + 1) =
      β n / α n * ((1 - β n / 4 - α n / 2) / (1 - α n / 4 - β n / 2)) := by
    rw [h.alpha_succ n, h.beta_succ n, div_div_div_cancel_right₀ hZ']
    exact mul_div_mul_comm _ _ _ _
  have hq : (1 - β n / 4 - α n / 2) / (1 - α n / 4 - β n / 2) ≤ 1 - (α n - β n) / 4 := by
    rw [div_le_iff₀ hDa]
    have h1 : (α n - β n) / 4 * (1 - α n / 4 - β n / 2) ≤ (α n - β n) / 4 :=
      mul_le_of_le_one_right (by linarith) (by linarith)
    linarith
  rw [hratio]
  exact mul_le_mul_of_nonneg_left hq (div_nonneg hb.le ha.le)

omit h in
/-- `1 - θ x / 3 ≤ (y / x) ^ θ` when `log (x / y) ≤ x / 3`, for `θ > 0`. -/
private theorem one_sub_le_rpow_ratio {θ x y : ℝ} (hθ0 : 0 < θ) (hx : 0 < x) (hy : 0 < y)
    (hl : Real.log (x / y) ≤ x / 3) : 1 - θ * x / 3 ≤ (y / x) ^ θ := by
  have hEpos : 0 < y / x := div_pos hy hx
  have hlog : Real.log (y / x) = -Real.log (x / y) := by
    rw [← Real.log_inv, inv_div]
  rw [Real.rpow_def_of_pos hEpos, hlog]
  have e1 := Real.add_one_le_exp (-(θ * (x / 3)))
  have e2 : Real.exp (-(θ * (x / 3))) ≤ Real.exp (-(θ * Real.log (x / y))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hl hθ0.le))
  have e3 : Real.exp (-Real.log (x / y) * θ) = Real.exp (-(θ * Real.log (x / y))) := by
    congr 1
    ring
  rw [e3]
  linarith only [e1, e2]

/-- Invariant of the ratio `β / α`: it stays below `β 0 / α 0` and below
`β 0 / α 0 * (γ / γ 0) ^ θ`. -/
private theorem beta_div_alpha_le_pow (θ : ℝ)
    (hθ : θ = 3 * (α 0 / (1 + 6 * α 0)) * (1 - β 0 / α 0) / 4) (hθ0 : 0 < θ) (n : ℕ) :
    β n / α n ≤ β 0 / α 0 ∧ β n / α n ≤ β 0 / α 0 * (γ n / γ 0) ^ θ := by
  obtain ⟨ha0, hb0, hba0, -, -, -⟩ := bounds h 0
  have hρ1 : β 0 / α 0 < 1 := by
    rw [div_lt_one ha0]
    exact hba0
  have hρ0 : 0 ≤ β 0 / α 0 := div_nonneg hb0.le ha0.le
  have hg0 := gamma_pos h 0
  induction n with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    rw [div_self hg0.ne', Real.one_rpow, mul_one]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨ha, hb, hba, -, -, -⟩ := bounds h n
    have hgpos := gamma_pos h n
    have hgn' := hgpos.ne'
    have hg0' := hg0.ne'
    have hx0 : 0 ≤ β n / α n := div_nonneg hb.le ha.le
    have hβle : β n ≤ β 0 / α 0 * α n := by
      have := ih1
      rwa [div_le_iff₀ ha] at this
    have hc := mul_gamma_le_alpha h n
    have hmul : α 0 / (1 + 6 * α 0) * γ n * (1 - β 0 / α 0) ≤ α n * (1 - β 0 / α 0) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have hθγ : θ * γ n / 3 = α 0 / (1 + 6 * α 0) * γ n * (1 - β 0 / α 0) / 4 := by
      rw [hθ]
      ring
    have hq1 : 1 - (α n - β n) / 4 ≤ 1 - θ * γ n / 3 := by
      rw [hθγ]
      linarith only [hmul, hβle]
    have hlogle := log_le_div_three h n
    have hEpos : 0 < γ (n + 1) / γ n := div_pos (gamma_pos h (n + 1)) hgpos
    have hE : 1 - θ * γ n / 3 ≤ (γ (n + 1) / γ n) ^ θ :=
      one_sub_le_rpow_ratio hθ0 (gamma_pos h n) (gamma_pos h (n + 1)) hlogle
    have hq_le : 1 - (α n - β n) / 4 ≤ (γ (n + 1) / γ n) ^ θ := le_trans hq1 hE
    have hq_le1 : 1 - (α n - β n) / 4 ≤ 1 :=
      sub_le_self 1 (div_nonneg (sub_nonneg.2 hba.le) (by norm_num))
    have hEnn : 0 ≤ (γ (n + 1) / γ n) ^ θ := Real.rpow_nonneg hEpos.le θ
    have hratio := beta_div_alpha_succ_le h n
    have hgg : γ (n + 1) / γ 0 = γ n / γ 0 * (γ (n + 1) / γ n) := by
      rw [div_mul_div_comm, mul_comm (γ n) (γ (n + 1)), mul_div_mul_right _ _ hgn']
    constructor
    · calc β (n + 1) / α (n + 1) ≤ β n / α n * (1 - (α n - β n) / 4) := hratio
        _ ≤ β n / α n * 1 := mul_le_mul_of_nonneg_left hq_le1 hx0
        _ = β n / α n := mul_one _
        _ ≤ β 0 / α 0 := ih1
    · calc β (n + 1) / α (n + 1) ≤ β n / α n * (1 - (α n - β n) / 4) := hratio
        _ ≤ β n / α n * (γ (n + 1) / γ n) ^ θ := mul_le_mul_of_nonneg_left hq_le hx0
        _ ≤ β 0 / α 0 * (γ n / γ 0) ^ θ * (γ (n + 1) / γ n) ^ θ :=
            mul_le_mul_of_nonneg_right ih2 hEnn
        _ = β 0 / α 0 * (γ (n + 1) / γ 0) ^ θ := by
            rw [hgg, Real.mul_rpow (div_pos hgpos hg0).le hEpos.le]
            exact mul_assoc _ _ _

/-- **`β` decays faster than `γ`**: `β ≤ K γ ^ (1 + θ)` for some `θ ∈ (0, 1]`. -/
theorem exists_beta_le : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∃ K, ∀ n, β n ≤ K * γ n ^ (1 + θ) := by
  obtain ⟨ha0, hb0, hba0, -, -, -⟩ := bounds h 0
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 3 * (α 0 / (1 + 6 * α 0)) * (1 - β 0 / α 0) / 4 := ⟨_, rfl⟩
  have hρ1 : β 0 / α 0 < 1 := by
    rw [div_lt_one ha0]
    exact hba0
  have hc0 : 0 < α 0 / (1 + 6 * α 0) := by positivity
  have hc1 : α 0 / (1 + 6 * α 0) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [ha0]
  have hθ0 : 0 < θ := by
    rw [hθ]
    have h1 : 0 < 1 - β 0 / α 0 := by linarith only [hρ1]
    exact div_pos (mul_pos (mul_pos (by norm_num) hc0) h1) (by norm_num)
  have hθ1 : θ ≤ 1 := by
    have hm : α 0 / (1 + 6 * α 0) * (1 - β 0 / α 0) ≤ 1 :=
      (mul_le_of_le_one_right hc0.le (by linarith only [div_nonneg hb0.le ha0.le])).trans hc1
    rw [hθ]
    linarith only [hm]
  refine ⟨θ, hθ0, hθ1, β 0 / α 0 * γ 0 ^ (-θ), fun n => ?_⟩
  obtain ⟨-, hn⟩ := beta_div_alpha_le_pow h θ hθ hθ0 n
  have ha := (bounds h n).1
  have hαγ := (bounds h n).2.2.2.2.1
  have hg := gamma_pos h n
  have hg0 := gamma_pos h 0
  have hρ0 : 0 ≤ β 0 / α 0 := div_nonneg (bounds h 0).2.1.le (bounds h 0).1.le
  have hpow : 0 ≤ (γ n / γ 0) ^ θ := Real.rpow_nonneg (div_pos hg hg0).le θ
  calc β n = β n / α n * α n := (div_mul_cancel₀ _ ha.ne').symm
    _ ≤ β 0 / α 0 * (γ n / γ 0) ^ θ * α n := mul_le_mul_of_nonneg_right hn ha.le
    _ ≤ β 0 / α 0 * (γ n / γ 0) ^ θ * γ n := mul_le_mul_of_nonneg_left hαγ.le (mul_nonneg hρ0 hpow)
    _ = β 0 / α 0 * γ 0 ^ (-θ) * γ n ^ (1 + θ) := by
        rw [Real.div_rpow hg.le hg0.le, Real.rpow_neg hg0.le, Real.rpow_add hg, Real.rpow_one]
        ring

end IsCascade

end Percolation
