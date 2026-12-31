/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.CascadeRecursion

/-!
# The binary cascade: the ratio `Γ`

Outline: `GUIDE.md` §7.6. Source: the tree cascades of the necessary conditions on the coefficients
of entropy bounds for the root covariance (recursion and ratio).

For a solution `(α, β, γ)` of the recursion of the binary cascade (`IsCascade`) let
`Γ = (γ - α) / β`. Then `Γ ≤ A (1 + log (1 / γ))` (`IsCascade.exists_ratio_le`),
`log (β 0 / β) ≤ (∑ α) / 2 + F` (`IsCascade.exists_log_beta_le`) and `Γ ≥ Γ 0 + (∑ α) / 2 - E`
(`IsCascade.exists_ratio_ge`). Together with `∑ α ≤ 4 log (γ 0 / γ)` they give the coefficient two:
for `1 ≤ κ < 2`, `Γ - κ log (γ / β) → ∞` (`IsCascade.tendsto_sub_log`).
-/

@[expose] public section

open Finset Filter Topology

namespace Percolation

namespace IsCascade

variable {α β γ : ℕ → ℝ} (h : IsCascade α β γ)
include h

omit h in
/-- `1 / (1 - x) - 1 ≤ x + 2 x²` for `x ≤ 1/2`. -/
private theorem inv_one_sub_sub_one_le {x : ℝ} (hx : x ≤ 1 / 2) :
    1 / (1 - x) - 1 ≤ x + 2 * x ^ 2 := by
  have hD : 0 < 1 - x := by linarith only [hx]
  rw [div_sub_one hD.ne', div_le_iff₀ hD]
  linarith only [mul_nonneg (sq_nonneg x) (by linarith only [hx] : (0 : ℝ) ≤ 1 - 2 * x)]

private theorem log_div_beta_succ_le (n : ℕ) :
    Real.log (β n / β (n + 1)) ≤ α n / 2 + β n / 4 + 2 * γ n ^ 2 := by
  obtain ⟨ha, hb, hba, hab, hag, -⟩ := bounds h n
  have hb1 : β n ≤ 1 := (le_add_of_nonneg_left ha.le).trans hab
  have ha1 : α n ≤ 1 := (le_add_of_nonneg_right hb.le).trans hab
  have hαβ : α n * β n ≤ 1 := (mul_le_of_le_one_right ha.le hb1).trans ha1
  have hZ : 0 < 1 - α n * β n / 2 :=
    sub_pos.2 ((div_le_div_of_nonneg_right hαβ (by norm_num : (0:ℝ) ≤ 2)).trans_lt (by norm_num))
  have hZ1 : 1 - α n * β n / 2 ≤ 1 :=
    sub_le_self 1 (div_nonneg (mul_pos ha hb).le (by norm_num))
  have hx0 : 0 ≤ α n / 2 + β n / 4 :=
    add_nonneg (div_nonneg ha.le (by norm_num)) (div_nonneg hb.le (by norm_num))
  have hx : α n / 2 + β n / 4 ≤ 1 / 2 := by linarith only [hab, hb]
  have hxγ : α n / 2 + β n / 4 ≤ γ n := by linarith only [hba, hag, ha]
  have hD : 0 < 1 - (α n / 2 + β n / 4) := sub_pos.2 (hx.trans_lt (by norm_num))
  have hsplit : β n / β (n + 1) = (1 - α n * β n / 2) / (1 - (α n / 2 + β n / 4)) := by
    rw [h.beta_succ n, div_div_eq_mul_div,
      show 1 - β n / 4 - α n / 2 = 1 - (α n / 2 + β n / 4) by ring]
    exact mul_div_mul_left _ _ hb.ne'
  have hlog1 : Real.log ((1 - α n * β n / 2) / (1 - (α n / 2 + β n / 4))) ≤
      Real.log (1 / (1 - (α n / 2 + β n / 4))) :=
    Real.log_le_log (div_pos hZ hD) (div_le_div_of_nonneg_right hZ1 hD.le)
  have hlog2 := Real.log_le_sub_one_of_pos (one_div_pos.2 hD)
  have hk := inv_one_sub_sub_one_le hx
  have hsq : (α n / 2 + β n / 4) ^ 2 ≤ γ n ^ 2 := pow_le_pow_left₀ hx0 hxγ 2
  rw [hsplit]
  calc Real.log ((1 - α n * β n / 2) / (1 - (α n / 2 + β n / 4)))
      ≤ (α n / 2 + β n / 4) + 2 * (α n / 2 + β n / 4) ^ 2 := hlog1.trans (hlog2.trans hk)
    _ ≤ α n / 2 + β n / 4 + 2 * γ n ^ 2 := by linarith only [hsq]

private theorem log_beta_partial (n : ℕ) :
    Real.log (β 0 / β n) ≤ ∑ j ∈ range n, (α j / 2 + β j / 4 + 2 * γ j ^ 2) := by
  induction n with
  | zero => rw [div_self (bounds h 0).2.1.ne', Real.log_one, sum_range_zero]
  | succ n ih =>
    have hb0 := (bounds h 0).2.1
    have hbn := (bounds h n).2.1
    have hbn1 := (bounds h (n + 1)).2.1
    have hb0' := hb0.ne'
    have hbn' := hbn.ne'
    have hbn1' := hbn1.ne'
    have hsplit : Real.log (β 0 / β (n + 1)) =
        Real.log (β 0 / β n) + Real.log (β n / β (n + 1)) := by
      rw [← Real.log_mul (div_pos hb0 hbn).ne' (div_pos hbn hbn1).ne']
      congr 1
      field_simp
    rw [sum_range_succ, hsplit]
    exact add_le_add ih (log_div_beta_succ_le h n)

-- The coefficient of `β ≤ K γ ^ (1 + θ)` is nonnegative, since `0 < β 0`.
private theorem coeff_nonneg {θ K : ℝ} (hK : ∀ n, β n ≤ K * γ n ^ (1 + θ)) : 0 ≤ K := by
  by_contra hneg
  have hneg' := mul_neg_of_neg_of_pos (not_le.1 hneg)
    (Real.rpow_pos_of_pos (gamma_pos h 0) (1 + θ))
  have h0 := hK 0
  linarith [(bounds h 0).2.1]

-- Splitting `Γ' = g' / β'` along `Γ = g / β`: `Γ' = Γ F + A₂` with
-- `F = (1 - α/2 - g/4) Z / D`, `A₂ = (α/2) (1 - α') Z / D`, `Z = 1 - αβ/2`, `D = 1 - α/2 - β/4`.
private theorem ratio_succ_eq (n : ℕ) :
    (γ (n + 1) - α (n + 1)) / β (n + 1) =
      (γ n - α n) / β n * ((1 - α n / 2 - (γ n - α n) / 4) * (1 - α n * β n / 2) /
        (1 - α n / 2 - β n / 4)) +
        α n / 2 * (1 - α (n + 1)) * (1 - α n * β n / 2) / (1 - α n / 2 - β n / 4) := by
  obtain ⟨ha, hb, -, hab, -, hc⟩ := h.bounds n
  have hb1 : β n ≤ 1 := by linarith only [hab, ha]
  have hab1 : α n * β n < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right ha.le hb1) (by linarith only [hab, hb])
  have hZ : (1 - α n * β n / 2) ≠ 0 := (by linarith only [hab1] :
    (0:ℝ) < 1 - α n * β n / 2).ne'
  have hD : (1 - α n / 2 - β n / 4) ≠ 0 := (by linarith : (0:ℝ) < 1 - α n / 2 - β n / 4).ne'
  have hbne : β n ≠ 0 := hb.ne'
  have hZne : α n * β n ≠ 2 := (by linarith : α n * β n < 2).ne
  have hD_eq : 1 - β n / 4 - α n / 2 = 1 - α n / 2 - β n / 4 := by ring
  rw [h.gamma_sub_alpha_succ n hZne, h.beta_succ n, hD_eq]
  field_simp

-- `F ≤ 1 + β/2` and `A₂ ≤ α` (uses `g ≥ 0`, `α + g ≤ 1`).
omit h in
private theorem factor_le {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 ≤ g) (hab : a + b ≤ 1)
    (hag : a + g ≤ 1) :
    (1 - a / 2 - g / 4) * (1 - a * b / 2) / (1 - a / 2 - b / 4) ≤ 1 + b / 2 := by
  have hD : 0 < 1 - a / 2 - b / 4 := by linarith
  have hL : 0 ≤ 1 - a / 2 - g / 4 := by linarith
  rw [div_le_iff₀ hD]
  nlinarith [mul_nonneg hL (mul_nonneg ha.le hb.le), mul_nonneg hb.le (sub_nonneg.2 hab),
    sq_nonneg b]

omit h in
private theorem increment_le {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1)
    (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) :
    a / 2 * (1 - a') * (1 - a * b / 2) / (1 - a / 2 - b / 4) ≤ a := by
  have hD : 0 < 1 - a / 2 - b / 4 := by linarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha.le hb.le
  rw [div_le_iff₀ hD]
  have h1 : (1 - a') * (1 - a * b / 2) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha'1) hab0, mul_nonneg ha'0 hab0]
  have h2 : a / 2 * ((1 - a') * (1 - a * b / 2)) ≤ a / 2 :=
    mul_le_of_le_one_right (by linarith) h1
  nlinarith [mul_nonneg ha.le (sub_nonneg.2 hab)]

-- One-step bound `Γ' ≤ (1 + β/2) Γ + α`.
private theorem ratio_succ_le (n : ℕ) :
    (γ (n + 1) - α (n + 1)) / β (n + 1) ≤ (1 + β n / 2) * ((γ n - α n) / β n) + α n := by
  obtain ⟨ha, hb, -, hab, hac, hc⟩ := h.bounds n
  obtain ⟨ha', hb', -, hab', -, -⟩ := h.bounds (n + 1)
  have ha1' : α (n + 1) ≤ 1 := by linarith
  have hG0 : 0 ≤ (γ n - α n) / β n := div_nonneg (by linarith) hb.le
  rw [ratio_succ_eq h n]
  have hF := factor_le ha hb (by linarith : (0:ℝ) ≤ γ n - α n) hab
    (by linarith : α n + (γ n - α n) ≤ 1)
  have hA := increment_le ha hb hab ha'.le ha1'
  have hGF := mul_le_mul_of_nonneg_left hF hG0
  linarith

/-- A one-step bound for `Γ` by the partial sums of `β` and `α`. -/
private theorem ratio_le_exp_sum (n : ℕ) : (γ n - α n) / β n ≤
    Real.exp ((∑ j ∈ range n, β j) / 2) * ((γ 0 - α 0) / β 0 + ∑ j ∈ range n, α j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hGm : 0 ≤ (γ m - α m) / β m :=
      div_nonneg (sub_pos.2 (bounds h m).2.2.2.2.1).le (bounds h m).2.1.le
    have hS : 0 ≤ ∑ j ∈ range m, β j := sum_nonneg (fun j _ => (bounds h j).2.1.le)
    have hstep := ratio_succ_le h m
    have h1 : (1 + β m / 2) * ((γ m - α m) / β m) ≤
        Real.exp (β m / 2) * ((γ m - α m) / β m) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (β m / 2)]) hGm
    have h2 : Real.exp (β m / 2) * ((γ m - α m) / β m) ≤
        Real.exp (β m / 2) * (Real.exp ((∑ j ∈ range m, β j) / 2) *
          ((γ 0 - α 0) / β 0 + ∑ j ∈ range m, α j)) :=
      mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
    have hexp : Real.exp (β m / 2) * (Real.exp ((∑ j ∈ range m, β j) / 2) *
          ((γ 0 - α 0) / β 0 + ∑ j ∈ range m, α j)) =
        Real.exp ((∑ j ∈ range m, β j + β m) / 2) *
          ((γ 0 - α 0) / β 0 + ∑ j ∈ range m, α j) := by
      rw [show (∑ j ∈ range m, β j + β m) / 2 = β m / 2 + (∑ j ∈ range m, β j) / 2 by ring,
        Real.exp_add]
      ring
    have hone : 1 ≤ Real.exp ((∑ j ∈ range m, β j + β m) / 2) :=
      Real.one_le_exp (div_nonneg (add_nonneg hS (bounds h m).2.1.le) (by norm_num))
    have hαm : α m ≤ Real.exp ((∑ j ∈ range m, β j + β m) / 2) * α m :=
      le_mul_of_one_le_left (bounds h m).1.le hone
    simp only [sum_range_succ]
    linarith only [hstep, h1, h2, hexp, hαm]

/-- **`Γ` grows at most logarithmically.** -/
theorem exists_ratio_le : ∃ A, ∀ n, (γ n - α n) / β n ≤ A * (1 + Real.log (1 / γ n)) := by
  obtain ⟨θ, hθ0, hθ1, K, hK⟩ := exists_beta_le h
  have hK0 : 0 ≤ K := coeff_nonneg h hK
  have hSB : ∀ n, ∑ j ∈ range n, β j ≤ K * (4 / θ * γ 0 ^ θ) := by
    intro n
    calc ∑ j ∈ range n, β j ≤ ∑ j ∈ range n, K * γ j ^ (1 + θ) := sum_le_sum (fun j _ => hK j)
      _ = K * ∑ j ∈ range n, γ j ^ (1 + θ) := by rw [mul_sum]
      _ ≤ K * (4 / θ * γ 0 ^ θ) := mul_le_mul_of_nonneg_left (sum_rpow_le h hθ0 hθ1 n) hK0
  refine ⟨Real.exp (K * (4 / θ * γ 0 ^ θ) / 2) * ((γ 0 - α 0) / β 0 + 4), fun n => ?_⟩
  have hL : 0 ≤ Real.log (1 / γ n) :=
    Real.log_nonneg (one_le_one_div (gamma_pos h n) (gamma_le_one h n))
  have hlog : Real.log (γ 0 / γ n) ≤ Real.log (1 / γ n) :=
    Real.log_le_log (div_pos (gamma_pos h 0) (gamma_pos h n))
      (div_le_div_of_nonneg_right (gamma_le_one h 0) (gamma_pos h n).le)
  have hΓ0 : 0 ≤ (γ 0 - α 0) / β 0 :=
    div_nonneg (sub_pos.2 (bounds h 0).2.2.2.2.1).le (bounds h 0).2.1.le
  calc (γ n - α n) / β n
      ≤ Real.exp ((∑ j ∈ range n, β j) / 2) *
          ((γ 0 - α 0) / β 0 + ∑ j ∈ range n, α j) := ratio_le_exp_sum h n
    _ ≤ Real.exp (K * (4 / θ * γ 0 ^ θ) / 2) *
          ((γ 0 - α 0) / β 0 + ∑ j ∈ range n, α j) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith only [hSB n]))
          (add_nonneg hΓ0 (sum_nonneg (fun j (_ : j ∈ range n) => (bounds h j).1.le)))
    _ ≤ Real.exp (K * (4 / θ * γ 0 ^ θ) / 2) *
          ((γ 0 - α 0) / β 0 + 4 * Real.log (γ 0 / γ n)) :=
        mul_le_mul_of_nonneg_left (by linarith only [sum_alpha_le h n]) (Real.exp_pos _).le
    _ ≤ Real.exp (K * (4 / θ * γ 0 ^ θ) / 2) *
          (((γ 0 - α 0) / β 0 + 4) * (1 + Real.log (1 / γ n))) :=
        mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hΓ0 hL, hlog]) (Real.exp_pos _).le
    _ = Real.exp (K * (4 / θ * γ 0 ^ θ) / 2) * ((γ 0 - α 0) / β 0 + 4) *
          (1 + Real.log (1 / γ n)) := by ring

/-- **`log (1 / β)` grows at most like half of the partial sums of `α`.** -/
theorem exists_log_beta_le :
    ∃ F, ∀ n, Real.log (β 0 / β n) ≤ (∑ j ∈ range n, α j) / 2 + F := by
  obtain ⟨θ, hθ0, hθ1, K, hK⟩ := exists_beta_le h
  have hK0 : 0 ≤ K := by
    have h0 := hK 0
    have hp : 0 < γ 0 ^ (1 + θ) := Real.rpow_pos_of_pos (gamma_pos h 0) _
    have hb0 := (bounds h 0).2.1
    nlinarith
  refine ⟨K * (4 / θ * γ 0 ^ θ) / 4 + 8, fun n => ?_⟩
  have hsumβ : ∑ j ∈ range n, β j ≤ K * (4 / θ * γ 0 ^ θ) := by
    calc ∑ j ∈ range n, β j ≤ ∑ j ∈ range n, K * γ j ^ (1 + θ) := sum_le_sum (fun j _ => hK j)
      _ = K * ∑ j ∈ range n, γ j ^ (1 + θ) := by rw [mul_sum]
      _ ≤ K * (4 / θ * γ 0 ^ θ) := mul_le_mul_of_nonneg_left (sum_rpow_le h hθ0 hθ1 n) hK0
  have hγsq := sum_gamma_sq_le h n
  have hsumsplit : ∑ j ∈ range n, (α j / 2 + β j / 4 + 2 * γ j ^ 2) =
      (∑ j ∈ range n, α j) / 2 + (∑ j ∈ range n, β j) / 4 + 2 * ∑ j ∈ range n, γ j ^ 2 := by
    have hdiv : ∀ (f : ℕ → ℝ) (c : ℝ), ∑ j ∈ range n, f j / c = (∑ j ∈ range n, f j) / c :=
      fun f c => by simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_add_distrib, sum_add_distrib, hdiv, hdiv, ← mul_sum]
  have hfin := log_beta_partial h n
  rw [hsumsplit] at hfin
  linarith

-- `(1 + L)² x^(1+θ) ≤ (1 + 4/θ)² x^(1+θ/2)` for `0 < x ≤ 1`, with `L = log (1/x)`.
omit h in
private theorem sq_log_mul_rpow_le {x θ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hθ : 0 < θ) :
    (1 + Real.log (1 / x)) ^ 2 * x ^ (1 + θ) ≤ (1 + 4 / θ) ^ 2 * x ^ (1 + θ / 2) := by
  have hθne : θ ≠ 0 := hθ.ne'
  have hy : 1 ≤ 1 / x := one_le_one_div hx hx1
  have hL0 : 0 ≤ Real.log (1 / x) := Real.log_nonneg hy
  have hlog : Real.log (1 / x) ≤ 4 / θ * (1 / x) ^ (θ / 4) := by
    have h1 := Real.log_le_rpow_div (one_div_pos.2 hx).le (by linarith : (0:ℝ) < θ / 4)
    have e : (1 / x) ^ (θ / 4) / (θ / 4) = 4 / θ * (1 / x) ^ (θ / 4) := by ring
    linarith
  have hu1 : 1 ≤ (1 / x) ^ (θ / 4) := Real.one_le_rpow hy (by linarith)
  have hA : 1 + Real.log (1 / x) ≤ (1 + 4 / θ) * (1 / x) ^ (θ / 4) := by
    rw [add_mul, one_mul]
    linarith
  have hsq : (1 + Real.log (1 / x)) ^ 2 ≤ ((1 + 4 / θ) * (1 / x) ^ (θ / 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hA 2
  have e2 : ((1 / x) ^ (θ / 4)) ^ 2 = (1 / x) ^ (θ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (one_div_pos.2 hx).le]
    congr 1
    push_cast
    ring
  have e3 : x ^ (1 + θ) = x ^ (1 + θ / 2) * x ^ (θ / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have e4 : (1 / x) ^ (θ / 2) * x ^ (θ / 2) = 1 := by
    rw [← Real.mul_rpow (one_div_pos.2 hx).le hx.le, one_div_mul_cancel hx.ne', Real.one_rpow]
  have hpow2 : ((1 / x) ^ (θ / 4)) ^ 2 * x ^ (1 + θ) = x ^ (1 + θ / 2) := by
    rw [e2, e3]
    linear_combination (x ^ (1 + θ / 2)) * e4
  calc (1 + Real.log (1 / x)) ^ 2 * x ^ (1 + θ)
      ≤ ((1 + 4 / θ) * (1 / x) ^ (θ / 4)) ^ 2 * x ^ (1 + θ) :=
        mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hx.le _)
    _ = (1 + 4 / θ) ^ 2 * (((1 / x) ^ (θ / 4)) ^ 2 * x ^ (1 + θ)) := by ring
    _ = (1 + 4 / θ) ^ 2 * x ^ (1 + θ / 2) := by rw [hpow2]

-- `g ≥ 0` gives `F ≥ 1 - (g/2 + αβ)`.
omit h in
private theorem le_factor {a b g : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 ≤ g) (hab : a + b ≤ 1) :
    1 - (g / 2 + a * b) ≤ (1 - a / 2 - g / 4) * (1 - a * b / 2) / (1 - a / 2 - b / 4) := by
  have hD : 0 < 1 - a / 2 - b / 4 := by linarith
  have hX : 0 ≤ g / 2 + a * b := add_nonneg (by linarith) (mul_nonneg ha.le hb.le)
  have hDm : 0 ≤ 1 - a / 2 - b / 4 - 1 / 2 := by linarith
  have hq : 0 ≤ a / 2 + g / 4 := by linarith
  rw [le_div_iff₀ hD]
  nlinarith [mul_nonneg hX hDm, mul_nonneg (mul_nonneg ha.le hb.le) hq]

-- `A₂ ≥ α/2 - α α'/2 - α² β/4`.
omit h in
private theorem le_increment {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1)
    (ha'0 : 0 ≤ a') (ha'1 : a' ≤ 1) :
    a / 2 - a * a' / 2 - a ^ 2 * b / 4 ≤
      a / 2 * (1 - a') * (1 - a * b / 2) / (1 - a / 2 - b / 4) := by
  have hD : 0 < 1 - a / 2 - b / 4 := by linarith only [hab, ha, hb]
  have hD1 : 1 - a / 2 - b / 4 ≤ 1 :=
    (sub_le_self _ (div_nonneg hb.le (by norm_num))).trans
      (sub_le_self 1 (div_nonneg ha.le (by norm_num)))
  have hb1 : b ≤ 1 := (le_add_of_nonneg_left ha.le).trans hab
  have ha1 : a ≤ 1 := (le_add_of_nonneg_right hb.le).trans hab
  have hab1 : a * b ≤ 1 := (mul_le_of_le_one_right ha.le hb1).trans ha1
  have hX0 : 0 ≤ a / 2 * (1 - a') * (1 - a * b / 2) :=
    mul_nonneg (mul_nonneg (div_nonneg ha.le (by norm_num)) (sub_nonneg.2 ha'1))
      (sub_nonneg.2 ((div_le_div_of_nonneg_right hab1 (by norm_num : (0:ℝ) ≤ 2)).trans
        (by norm_num)))
  have hle : a / 2 * (1 - a') * (1 - a * b / 2) ≤
      a / 2 * (1 - a') * (1 - a * b / 2) / (1 - a / 2 - b / 4) := by
    rw [le_div_iff₀ hD]
    exact mul_le_of_le_one_right hX0 hD1
  have hpoly : a / 2 - a * a' / 2 - a ^ 2 * b / 4 ≤ a / 2 * (1 - a') * (1 - a * b / 2) := by
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg a) ha'0) hb.le]
  exact hpoly.trans hle

omit h in
/-- The algebra of one step of `Γ = (c - a) / b`, with `G = Γ`, `a = α`, `b = β`, `c = γ`. -/
private theorem ratio_step_algebra {G a a' b c c' F A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (hac : a ≤ c) (ha'0 : 0 ≤ a') (hac' : a' ≤ c') (hGb : G * b = c - a)
    (hGF : G * (1 - ((c - a) / 2 + a * b)) ≤ G * F)
    (hA : a / 2 - a * a' / 2 - a ^ 2 * b / 4 ≤ A) :
    G + a / 2 - G ^ 2 * b - c ^ 2 - c' ^ 2 ≤ G * F + A := by
  have hG : G * (c - a) = G ^ 2 * b := by rw [← hGb]; ring
  have hAM : 2 * (G * a * b) ≤ G ^ 2 * b + a ^ 2 * b := by
    linarith only [mul_nonneg hb (sq_nonneg (G - a))]
  have hsq : a * a' ≤ (a ^ 2 + a' ^ 2) / 2 := by
    linarith only [sq_nonneg (a - a')]
  have hsq1 : a ^ 2 * b ≤ a ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hb1
  have hsq2 : a ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ha hac 2
  have hsq3 : a' ^ 2 ≤ c' ^ 2 := pow_le_pow_left₀ ha'0 hac' 2
  linarith only [hGF, hA, hG, hAM, hsq, hsq1, hsq2, hsq3, sq_nonneg a', sq_nonneg a]

/-- One-step lower bound for `Γ`: `Γ' ≥ Γ + α/2 - (Γ² β + γ² + γ'²)`. -/
private theorem ratio_succ_ge (n : ℕ) :
    (γ n - α n) / β n + α n / 2 - ((γ n - α n) / β n) ^ 2 * β n - γ n ^ 2 - γ (n + 1) ^ 2 ≤
      (γ (n + 1) - α (n + 1)) / β (n + 1) := by
  obtain ⟨ha, hb, -, hab, hac, -⟩ := h.bounds n
  obtain ⟨ha', hb', -, hab', hac', -⟩ := h.bounds (n + 1)
  have ha1' : α (n + 1) ≤ 1 := (le_add_of_nonneg_right hb'.le).trans hab'
  have hb1 : β n ≤ 1 := (le_add_of_nonneg_left ha.le).trans hab
  rw [ratio_succ_eq h n]
  have hG0 : 0 ≤ (γ n - α n) / β n := div_nonneg (sub_nonneg.2 hac.le) hb.le
  have hGb : (γ n - α n) / β n * β n = γ n - α n := div_mul_cancel₀ _ hb.ne'
  have hF := le_factor ha hb (sub_nonneg.2 hac.le) hab
  exact ratio_step_algebra ha.le hb.le hb1 hac.le ha'.le hac'.le hGb
    (mul_le_mul_of_nonneg_left hF hG0) (le_increment ha hb hab ha'.le ha1')

/-- **`Γ` grows at least like half of the partial sums of `α`.** -/
theorem exists_ratio_ge :
    ∃ E, ∀ n, (γ 0 - α 0) / β 0 + (∑ j ∈ range n, α j) / 2 - E ≤ (γ n - α n) / β n := by
  obtain ⟨θ, hθ0, hθ1, K, hK⟩ := exists_beta_le h
  obtain ⟨A, hA⟩ := exists_ratio_le h
  have hK0 : 0 ≤ K := coeff_nonneg h hK
  have hC : 0 ≤ A ^ 2 * K * (1 + 4 / θ) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg A) hK0) (sq_nonneg _)
  have hpt : ∀ j, ((γ j - α j) / β j) ^ 2 * β j ≤
      A ^ 2 * K * (1 + 4 / θ) ^ 2 * γ j ^ (1 + θ / 2) := by
    intro j
    have hγ := gamma_pos h j
    have hγ1 := gamma_le_one h j
    have hGnn : 0 ≤ (γ j - α j) / β j :=
      div_nonneg (sub_pos.2 (bounds h j).2.2.2.2.1).le (bounds h j).2.1.le
    have hsq : ((γ j - α j) / β j) ^ 2 ≤ (A * (1 + Real.log (1 / γ j))) ^ 2 :=
      pow_le_pow_left₀ hGnn (hA j) 2
    have hkey := sq_log_mul_rpow_le hγ hγ1 hθ0
    calc ((γ j - α j) / β j) ^ 2 * β j
        ≤ (A * (1 + Real.log (1 / γ j))) ^ 2 * (K * γ j ^ (1 + θ)) :=
          mul_le_mul hsq (hK j) (bounds h j).2.1.le (sq_nonneg _)
      _ = A ^ 2 * K * ((1 + Real.log (1 / γ j)) ^ 2 * γ j ^ (1 + θ)) := by ring
      _ ≤ A ^ 2 * K * ((1 + 4 / θ) ^ 2 * γ j ^ (1 + θ / 2)) :=
          mul_le_mul_of_nonneg_left hkey (mul_nonneg (sq_nonneg A) hK0)
      _ = A ^ 2 * K * (1 + 4 / θ) ^ 2 * γ j ^ (1 + θ / 2) := by ring
  have hsumG : ∀ n, ∑ j ∈ range n, ((γ j - α j) / β j) ^ 2 * β j ≤
      A ^ 2 * K * (1 + 4 / θ) ^ 2 * (4 / (θ / 2) * γ 0 ^ (θ / 2)) := by
    intro n
    calc ∑ j ∈ range n, ((γ j - α j) / β j) ^ 2 * β j
        ≤ ∑ j ∈ range n, A ^ 2 * K * (1 + 4 / θ) ^ 2 * γ j ^ (1 + θ / 2) :=
          sum_le_sum (fun j _ => hpt j)
      _ = A ^ 2 * K * (1 + 4 / θ) ^ 2 * ∑ j ∈ range n, γ j ^ (1 + θ / 2) := by rw [mul_sum]
      _ ≤ A ^ 2 * K * (1 + 4 / θ) ^ 2 * (4 / (θ / 2) * γ 0 ^ (θ / 2)) :=
          mul_le_mul_of_nonneg_left
            (sum_rpow_le h (by linarith only [hθ0] : (0:ℝ) < θ / 2) (by linarith only [hθ1]) n) hC
  have hsqsum : ∀ n, ∑ j ∈ range n, γ (j + 1) ^ 2 ≤ 4 := by
    intro n
    have h1 := sum_gamma_sq_le h (n + 1)
    simp only [sum_range_succ'] at h1
    linarith only [h1, sq_nonneg (γ 0)]
  have hind : ∀ n, (γ 0 - α 0) / β 0 + (∑ j ∈ range n, α j) / 2 -
      ∑ j ∈ range n, (((γ j - α j) / β j) ^ 2 * β j + γ j ^ 2 + γ (j + 1) ^ 2) ≤
        (γ n - α n) / β n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [sum_range_succ]
      linarith only [ih, ratio_succ_ge h m]
  refine ⟨A ^ 2 * K * (1 + 4 / θ) ^ 2 * (4 / (θ / 2) * γ 0 ^ (θ / 2)) + 8, fun n => ?_⟩
  have h1 := hind n
  simp only [sum_add_distrib] at h1
  linarith only [h1, hsumG n, sum_gamma_sq_le h n, hsqsum n]

/-- **The coefficient two**: for `1 ≤ κ < 2`, `Γ - κ log (γ / β)` tends to infinity. -/
theorem tendsto_sub_log {κ : ℝ} (hκ1 : 1 ≤ κ) (hκ2 : κ < 2) :
    Tendsto (fun n => (γ n - α n) / β n - κ * Real.log (γ n / β n)) atTop atTop := by
  obtain ⟨F, hF⟩ := h.exists_log_beta_le
  obtain ⟨E, hE⟩ := h.exists_ratio_ge
  have hγ0 : 0 < γ 0 := (h.bounds 0).1.trans (h.bounds 0).2.2.2.2.1
  have hβ0 := h.beta_zero_pos
  have key : ∀ n, (γ 0 - α 0) / β 0 - E - κ * F + κ * Real.log (β 0) +
      2 * (1 - κ) * Real.log (γ 0) + (2 - κ) * -Real.log (γ n) ≤
        (γ n - α n) / β n - κ * Real.log (γ n / β n) := by
    intro n
    obtain ⟨ha, hb, -, -, hag, -⟩ := h.bounds n
    have hgpos : 0 < γ n := ha.trans hag
    have h1 := hF n
    have h2 := hE n
    have h3 := h.sum_alpha_le n
    rw [Real.log_div hβ0.ne' hb.ne'] at h1
    rw [Real.log_div hγ0.ne' hgpos.ne'] at h3
    rw [Real.log_div hgpos.ne' hb.ne']
    have h1' := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ κ)
    have h3' := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ κ - 1)
    nlinarith [h1', h3', h2]
  have hlog : Tendsto (fun n => -Real.log (γ n)) atTop atTop := by
    have hγ : Tendsto γ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h.tendsto_gamma,
      Eventually.of_forall fun n => (h.bounds n).1.trans (h.bounds n).2.2.2.2.1⟩
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hγ)
  exact tendsto_atTop_mono key
    (tendsto_atTop_add_const_left _ _ (hlog.const_mul_atTop (by linarith)))

end IsCascade

end Percolation
