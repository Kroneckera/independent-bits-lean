/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Exponential remainders on intervals

We estimate integrals of exponential remainders by polynomials and give a
parameter differentiation formula.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory

namespace Real

/-- Tail bound: for `0 ≤ y ≤ 4` the exponential series is at most its degree-`10` truncation
plus `3/2` times the next term. -/
private theorem exp_le_deg11 {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    Real.exp y ≤ (∑ k ∈ Finset.range 11, y ^ k / (k.factorial : ℝ)) +
      3 / 2 * (y ^ 11 / ((11 : ℕ).factorial : ℝ)) := by
  have hs : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have htail : HasSum (fun n : ℕ => y ^ (n + 11) / ((n + 11).factorial : ℝ))
      (Real.exp y - ∑ k ∈ Finset.range 11, y ^ k / (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff' 11).2 hs
  have hgeom : HasSum (fun n : ℕ => (y ^ 11 / ((11 : ℕ).factorial : ℝ)) * (1 / 3 : ℝ) ^ n)
      (3 / 2 * (y ^ 11 / ((11 : ℕ).factorial : ℝ))) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (y ^ 11 / ((11 : ℕ).factorial : ℝ))
    convert h using 1
    norm_num
    ring
  have hle : ∀ n : ℕ, y ^ (n + 11) / ((n + 11).factorial : ℝ) ≤
      (y ^ 11 / ((11 : ℕ).factorial : ℝ)) * (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have e1 : y ^ (m + 1 + 11) / (((m + 1 + 11).factorial : ℕ) : ℝ) =
          (y ^ (m + 11) / ((m + 11).factorial : ℝ)) * (y / ((m : ℝ) + 12)) := by
        rw [show m + 1 + 11 = (m + 11) + 1 by ring, Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
        ring
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have e2 : y / ((m : ℝ) + 12) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have e3 : 0 ≤ y / ((m : ℝ) + 12) := by positivity
      calc y ^ (m + 1 + 11) / (((m + 1 + 11).factorial : ℕ) : ℝ)
          = (y ^ (m + 11) / ((m + 11).factorial : ℝ)) * (y / ((m : ℝ) + 12)) := e1
        _ ≤ ((y ^ 11 / ((11 : ℕ).factorial : ℝ)) * (1 / 3 : ℝ) ^ m) * (1 / 3) :=
          mul_le_mul ih e2 e3 (by positivity)
        _ = (y ^ 11 / ((11 : ℕ).factorial : ℝ)) * (1 / 3 : ℝ) ^ (m + 1) := by ring
  have hsum := hasSum_le hle htail hgeom
  linarith

/-- Integrals of a nonnegative-coefficient polynomial on `[a, 1]` are at most the sum of the
coefficients divided by the degrees. -/
private theorem int_poly_le {a : ℝ} (ha : 0 ≤ a) (c : ℕ → ℝ)
    (hc : ∀ k, 0 ≤ c k) (n : ℕ) :
    ∫ x in a..1, ∑ k ∈ Finset.range n, c k * x ^ k ≤
      ∑ k ∈ Finset.range n, c k / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hcont : ∀ j : ℕ, Continuous fun x : ℝ => ∑ k ∈ Finset.range j, c k * x ^ k := by
      intro j
      fun_prop
    have hsplit : ∫ x in a..1, ∑ k ∈ Finset.range (m + 1), c k * x ^ k =
        (∫ x in a..1, ∑ k ∈ Finset.range m, c k * x ^ k) + ∫ x in a..1, c m * x ^ m := by
      have hi1 : IntervalIntegrable (fun x : ℝ => ∑ k ∈ Finset.range m, c k * x ^ k)
          MeasureTheory.volume a 1 := (hcont m).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x : ℝ => c m * x ^ m) MeasureTheory.volume a 1 :=
        (by fun_prop : Continuous fun x : ℝ => c m * x ^ m).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      congr 1
      funext x
      rw [Finset.sum_range_succ]
    have hpow : (1 : ℝ) ^ (m + 1) - a ^ (m + 1) ≤ 1 := by
      have : 0 ≤ a ^ (m + 1) := pow_nonneg ha _
      have : (1 : ℝ) ^ (m + 1) = 1 := one_pow _
      linarith
    have hint : ∫ x in a..1, c m * x ^ m = c m * ((1 ^ (m + 1) - a ^ (m + 1)) / ((m : ℝ) + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
    have hm1 : c m * ((1 ^ (m + 1) - a ^ (m + 1)) / ((m : ℝ) + 1)) ≤ c m / ((m : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]
      exact mul_le_of_le_one_right (hc m) (by simpa using hpow)
    rw [hsplit, hint, Finset.sum_range_succ]
    linarith

/-- Pointwise degree-`8` majorant of `(e^{4x} - 1 - 4x - 8x²) / x³` on `(0, 1]`. -/
private theorem R3_4x_le_poly {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3 ≤
      ∑ k ∈ Finset.range 9, (4 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) *
        (if k = 8 then 3 / 2 else 1) * x ^ k := by
  have hE := exp_le_deg11 (y := 4 * x) (by positivity) (by linarith)
  rw [div_le_iff₀ (pow_pos hx0 3), Finset.sum_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow] at hE ⊢
  norm_num [Nat.factorial] at hE ⊢
  linarith

/-- Pointwise degree-`9` majorant of `(e^{4x} - 1 - 4x) / x²` on `(0, 1]`. -/
private theorem R2_4x_le_poly {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (Real.exp (4 * x) - 1 - 4 * x) / x ^ 2 ≤
      ∑ k ∈ Finset.range 10, (4 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
        (if k = 9 then 3 / 2 else 1) * x ^ k := by
  have hE := exp_le_deg11 (y := 4 * x) (by positivity) (by linarith)
  rw [div_le_iff₀ (pow_pos hx0 2), Finset.sum_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow] at hE ⊢
  norm_num [Nat.factorial] at hE ⊢
  linarith

/-- The integral of `(e^{4x} - 1 - 4x - 8x²) / x³` over `[a, 1]` is at most `22` (the series
constant is about `21.35`). -/
theorem int_R3_4x_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ x in a..1, (Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3 ≤ 22 := by
  have hcont : ContinuousOn (fun x : ℝ => (Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3)
      (Set.Icc a 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact pow_ne_zero 3 (show (0 : ℝ) < x by linarith [hx.1]).ne'
  have hpoly : Continuous fun x : ℝ => ∑ k ∈ Finset.range 9,
      (4 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) * (if k = 8 then 3 / 2 else 1) * x ^ k := by
    fun_prop
  calc ∫ x in a..1, (Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3
      ≤ ∫ x in a..1, ∑ k ∈ Finset.range 9,
          (4 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) * (if k = 8 then 3 / 2 else 1) * x ^ k :=
        intervalIntegral.integral_mono_on ha1 (hcont.intervalIntegrable_of_Icc ha1)
          (hpoly.intervalIntegrable _ _) fun x hx =>
            R3_4x_le_poly (lt_of_lt_of_le ha hx.1) hx.2
    _ ≤ ∑ k ∈ Finset.range 9, (4 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) *
          (if k = 8 then 3 / 2 else 1) / ((k : ℝ) + 1) :=
        int_poly_le (c := fun k : ℕ => (4 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) *
          (if k = 8 then 3 / 2 else 1)) ha.le (fun k => by split_ifs <;> positivity) 9
    _ ≤ 22 := by norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The integral of `(e^{4x} - 1 - 4x) / x²` over `[a, 1]` is at most `43/2` (the series
constant is about `21.08`). -/
theorem int_R2_4x_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∫ x in a..1, (Real.exp (4 * x) - 1 - 4 * x) / x ^ 2 ≤ 43 / 2 := by
  have hcont : ContinuousOn (fun x : ℝ => (Real.exp (4 * x) - 1 - 4 * x) / x ^ 2)
      (Set.Icc a 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (show (0 : ℝ) < x by linarith [hx.1]).ne'
  have hpoly : Continuous fun x : ℝ => ∑ k ∈ Finset.range 10,
      (4 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) * (if k = 9 then 3 / 2 else 1) * x ^ k := by
    fun_prop
  calc ∫ x in a..1, (Real.exp (4 * x) - 1 - 4 * x) / x ^ 2
      ≤ ∫ x in a..1, ∑ k ∈ Finset.range 10,
          (4 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) * (if k = 9 then 3 / 2 else 1) * x ^ k :=
        intervalIntegral.integral_mono_on ha1 (hcont.intervalIntegrable_of_Icc ha1)
          (hpoly.intervalIntegrable _ _) fun x hx =>
            R2_4x_le_poly (lt_of_lt_of_le ha hx.1) hx.2
    _ ≤ ∑ k ∈ Finset.range 10, (4 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
          (if k = 9 then 3 / 2 else 1) / ((k : ℝ) + 1) :=
        int_poly_le (c := fun k : ℕ => (4 : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) *
          (if k = 9 then 3 / 2 else 1)) ha.le (fun k => by split_ifs <;> positivity) 10
    _ ≤ 43 / 2 := by norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The map `t ↦ (1 - e^{-t} (1 + t + t²/2)) / t³` is antitone on `[a, b]` for `0 < a`. -/
private theorem psi_antitone {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    AntitoneOn (fun t : ℝ => (1 - Real.exp (-t) * (1 + t + t ^ 2 / 2)) / t ^ 3)
      (Set.Icc a b) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun s : ℝ => (1 - Real.exp (-s) * (1 + s + s ^ 2 / 2)) / s ^ 3)
      ((Real.exp (-t) * t ^ 2 / 2 * t ^ 3 -
        (1 - Real.exp (-t) * (1 + t + t ^ 2 / 2)) * (3 * t ^ 2)) / (t ^ 3) ^ 2) t := by
    intro t ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hp : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1
      norm_num
    have hN : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s) * (1 + s + s ^ 2 / 2))
        (0 - (-Real.exp (-t) * (1 + t + t ^ 2 / 2) + Real.exp (-t) * (1 + t))) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (he.mul hp)
    have hD : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have h := hN.div hD (pow_ne_zero 3 ht.ne')
    convert h using 1
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro t ht
    exact (hd t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hd t (lt_trans ha ht.1)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := lt_trans ha ht.1
    rw [(hd t ht0).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hT : t ^ 3 / 2 + 3 * (1 + t + t ^ 2 / 2) ≤ 3 * Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg ht0.le 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hinv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add]
      simp
    have hk : Real.exp (-t) * (t ^ 3 / 2 + 3 * (1 + t + t ^ 2 / 2)) ≤ 3 := by
      calc Real.exp (-t) * (t ^ 3 / 2 + 3 * (1 + t + t ^ 2 / 2))
          ≤ Real.exp (-t) * (3 * Real.exp t) :=
            mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
        _ = 3 := by linear_combination 3 * hinv
    have hnum : Real.exp (-t) * t ^ 2 / 2 * t ^ 3 -
        (1 - Real.exp (-t) * (1 + t + t ^ 2 / 2)) * (3 * t ^ 2) =
        t ^ 2 * (Real.exp (-t) * (t ^ 3 / 2 + 3 * (1 + t + t ^ 2 / 2)) - 3) := by ring
    rw [hnum]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)

/-- For `0 < y₁ ≤ y₂`, the normalized remainder `(e^y - 1 - y - y²/2) / y³` satisfies
`φ(y₂) ≤ e^{y₂ - y₁} φ(y₁)`. -/
private theorem R3_ratio_le {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ ≤ y₂) :
    (Real.exp y₂ - 1 - y₂ - y₂ ^ 2 / 2) / y₂ ^ 3 ≤
      Real.exp (y₂ - y₁) * ((Real.exp y₁ - 1 - y₁ - y₁ ^ 2 / 2) / y₁ ^ 3) := by
  have hid : ∀ t : ℝ, (Real.exp t - 1 - t - t ^ 2 / 2) / t ^ 3 =
      Real.exp t * ((1 - Real.exp (-t) * (1 + t + t ^ 2 / 2)) / t ^ 3) := by
    intro t
    have hinv : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [mul_div_assoc']
    congr 1
    linear_combination (1 + t + t ^ 2 / 2) * hinv
  have hψ := psi_antitone h1 h12 ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  rw [hid y₂, hid y₁]
  calc Real.exp y₂ * ((1 - Real.exp (-y₂) * (1 + y₂ + y₂ ^ 2 / 2)) / y₂ ^ 3)
      ≤ Real.exp y₂ * ((1 - Real.exp (-y₁) * (1 + y₁ + y₁ ^ 2 / 2)) / y₁ ^ 3) :=
        mul_le_mul_of_nonneg_left hψ (Real.exp_pos _).le
    _ = Real.exp (y₂ - y₁) * (Real.exp y₁ * ((1 - Real.exp (-y₁) * (1 + y₁ + y₁ ^ 2 / 2)) /
          y₁ ^ 3)) := by
        rw [Real.exp_sub]
        field_simp

/-- Differentiation under the integral sign for `w ↦ ∫_a^b (W x e^{w x + K x} + C x) dx` with
`0 < a`, where `W`, `K`, `C` are continuous on `[a, b]`. -/
theorem hasDerivAt_expIntegral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {W K C : ℝ → ℝ}
    (hW : ContinuousOn W (Set.Icc a b)) (hK : ContinuousOn K (Set.Icc a b))
    (hC : ContinuousOn C (Set.Icc a b)) (z : ℝ) :
    HasDerivAt (fun w : ℝ => ∫ x in a..b, (W x * Real.exp (w * x + K x) + C x))
      (∫ x in a..b, W x * (x * Real.exp (z * x + K x))) z := by
  have hIoc : Set.uIoc a b ⊆ Set.Icc a b := by
    rw [Set.uIoc_of_le hab]
    exact Set.Ioc_subset_Icc_self
  have hEc : ∀ w : ℝ, ContinuousOn (fun x : ℝ => Real.exp (w * x + K x)) (Set.Icc a b) := by
    intro w
    exact Real.continuous_exp.comp_continuousOn
      (((continuous_const.mul continuous_id).continuousOn).add hK)
  have hcF : ∀ w : ℝ, ContinuousOn (fun x : ℝ => W x * Real.exp (w * x + K x) + C x)
      (Set.Icc a b) := fun w => ((hW.mul (hEc w)).add hC)
  have hcF' : ∀ w : ℝ, ContinuousOn (fun x : ℝ => W x * (x * Real.exp (w * x + K x)))
      (Set.Icc a b) := fun w => hW.mul (continuousOn_id.mul (hEc w))
  obtain ⟨CW, hCW⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hCW0 : 0 ≤ CW := le_trans (norm_nonneg _) (hCW a ⟨le_rfl, hab⟩)
  have hCK' : ∀ t ∈ Set.Icc a b, K t ≤ CK := fun t ht =>
    le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hCK t ht)
  have h_bound : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc a b → ∀ w' ∈ Metric.ball z 1,
        ‖W t * (t * Real.exp (w' * t + K t))‖ ≤
          CW * (b * Real.exp ((|z| + 1) * b + CK)) := by
    refine MeasureTheory.ae_of_all _ fun t ht w' hw' => ?_
    have ht' : t ∈ Set.Icc a b := hIoc ht
    have ht0 : 0 ≤ t := le_trans ha.le ht'.1
    have hwabs : |w'| ≤ |z| + 1 := by
      have hd1 : dist w' z < 1 := Metric.mem_ball.1 hw'
      rw [Real.dist_eq] at hd1
      linarith [abs_sub_abs_le_abs_sub w' z]
    have hw't : w' * t ≤ (|z| + 1) * b := by
      calc w' * t ≤ |w'| * t := mul_le_mul_of_nonneg_right (le_abs_self w') ht0
        _ ≤ (|z| + 1) * t := mul_le_mul_of_nonneg_right hwabs ht0
        _ ≤ (|z| + 1) * b := mul_le_mul_of_nonneg_left ht'.2 (by positivity)
    have hexp : Real.exp (w' * t + K t) ≤ Real.exp ((|z| + 1) * b + CK) :=
      Real.exp_le_exp.2 (by linarith [hCK' t ht'])
    have hWt : |W t| ≤ CW := by simpa [Real.norm_eq_abs] using hCW t ht'
    have hE0 : 0 ≤ t * Real.exp (w' * t + K t) := mul_nonneg ht0 (Real.exp_pos _).le
    have htE : t * Real.exp (w' * t + K t) ≤ b * Real.exp ((|z| + 1) * b + CK) :=
      mul_le_mul ht'.2 hexp (Real.exp_pos _).le (le_trans ht0 ht'.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hE0]
    calc |W t| * (t * Real.exp (w' * t + K t)) ≤ CW * (t * Real.exp (w' * t + K t)) :=
          mul_le_mul_of_nonneg_right hWt hE0
      _ ≤ CW * (b * Real.exp ((|z| + 1) * b + CK)) :=
          mul_le_mul_of_nonneg_left htE hCW0
  have h_diff : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      t ∈ Set.uIoc a b → ∀ w' ∈ Metric.ball z 1,
        HasDerivAt (fun w : ℝ => W t * Real.exp (w * t + K t) + C t)
          (W t * (t * Real.exp (w' * t + K t))) w' := by
    refine MeasureTheory.ae_of_all _ fun t _ w' _ => ?_
    have hd : HasDerivAt (fun w : ℝ => W t * Real.exp (w * t + K t) + C t)
        (W t * (Real.exp (w' * t + K t) * (1 * t))) w' :=
      ((((hasDerivAt_id' w').mul_const t).add_const (K t)).exp.const_mul (W t)).add_const (C t)
    convert hd using 1
    ring
  have hF_meas : ∀ᶠ w in nhds z, MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => W x * Real.exp (w * x + K x) + C x)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    Filter.Eventually.of_forall fun w =>
      (((hcF w).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
  have hF_int : IntervalIntegrable (fun x : ℝ => W x * Real.exp (z * x + K x) + C x)
      MeasureTheory.volume a b := (hcF z).intervalIntegrable_of_Icc hab
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => W x * (x * Real.exp (z * x + K x)))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (((hcF' z).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
  have bound_integrable : IntervalIntegrable (fun _ : ℝ => CW * (b * Real.exp ((|z| + 1) * b + CK)))
      MeasureTheory.volume a b := intervalIntegrable_const
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (F := fun (w : ℝ) (x : ℝ) => W x * Real.exp (w * x + K x) + C x)
    (F' := fun (w : ℝ) (x : ℝ) => W x * (x * Real.exp (w * x + K x)))
    (x₀ := z) (s := Metric.ball z 1) (a := a) (b := b)
    (bound := fun _ : ℝ => CW * (b * Real.exp ((|z| + 1) * b + CK)))
    (Metric.ball_mem_nhds z one_pos) hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2

/-- `x ↦ (x²)⁻¹` integrates to `a⁻¹ - b⁻¹` on `[a, b]` for `0 < a`. -/
theorem integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 ?_
    exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹)]
  · ring
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (show (0 : ℝ) < x by linarith [hx.1]).ne'
    convert (hasDerivAt_inv hx0).neg using 1
    simp
  · exact hcont.intervalIntegrable

/-- The remainder `e^{4x} - 1 - 4x - 8x²` over `x³` is nonnegative for `x ≥ 0`. -/
theorem R3_4x_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3 := by
  have h := Real.sum_le_exp_of_nonneg (x := 4 * x) (by linarith) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact div_nonneg (by linarith) (pow_nonneg hx 3)

/-- Scaled remainder comparison: for `x > 0` and `z ≥ 4`,
`(e^{zx} - 1 - zx - (zx)²/2)/x³ ≤ (z/4)³ e^{(z-4)x} (e^{4x} - 1 - 4x - 8x²)/x³`. -/
theorem R3_scale {x z : ℝ} (hx : 0 < x) (hz : 4 ≤ z) :
    (Real.exp (z * x) - 1 - z * x - (z * x) ^ 2 / 2) / x ^ 3 ≤
      (z / 4) ^ 3 * Real.exp ((z - 4) * x) *
        ((Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3) := by
  have hz0 : 0 < z := by linarith
  have hy1 : 0 < 4 * x := by linarith
  have hy12 : 4 * x ≤ z * x := by nlinarith
  have h := R3_ratio_le hy1 hy12
  have hx0 : x ≠ 0 := hx.ne'
  have hz0' : z ≠ 0 := hz0.ne'
  have e1 : Real.exp (z * x - 4 * x) = Real.exp ((z - 4) * x) := by
    congr 1
    ring
  have hQ : Real.exp (4 * x) - 1 - 4 * x - (4 * x) ^ 2 / 2 =
      Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2 := by ring
  rw [e1, hQ, div_le_iff₀ (pow_pos (mul_pos hz0 hx) 3)] at h
  rw [div_le_iff₀ (pow_pos hx 3)]
  have e2 : Real.exp ((z - 4) * x) * ((Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) /
      (4 * x) ^ 3) * (z * x) ^ 3 =
      (z / 4) ^ 3 * Real.exp ((z - 4) * x) *
        ((Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3) * x ^ 3 := by
    field_simp
  calc Real.exp (z * x) - 1 - z * x - (z * x) ^ 2 / 2
      ≤ Real.exp ((z - 4) * x) * ((Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) /
          (4 * x) ^ 3) * (z * x) ^ 3 := h
    _ = (z / 4) ^ 3 * Real.exp ((z - 4) * x) *
        ((Real.exp (4 * x) - 1 - 4 * x - 8 * x ^ 2) / x ^ 3) * x ^ 3 := e2

/-- `(1 + L/16)³ e^{L/4} ≤ e^{L}` for `L ≥ 0`. -/
theorem coef_le {L : ℝ} (hL : 0 ≤ L) :
    (1 + L / 16) ^ 3 * Real.exp (L / 4) ≤ Real.exp L := by
  have h1 : 1 + L / 16 ≤ Real.exp (L / 16) := by linarith [Real.add_one_le_exp (L / 16)]
  have h2 : (1 + L / 16) ^ 3 ≤ Real.exp (L / 16) ^ 3 :=
    pow_le_pow_left₀ (by linarith) h1 3
  have h3 : Real.exp (L / 16) ^ 3 * Real.exp (L / 4) = Real.exp (7 * L / 16) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h4 : Real.exp (7 * L / 16) ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)
  calc (1 + L / 16) ^ 3 * Real.exp (L / 4) ≤ Real.exp (L / 16) ^ 3 * Real.exp (L / 4) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (7 * L / 16) := h3
    _ ≤ Real.exp L := h4

end Real
