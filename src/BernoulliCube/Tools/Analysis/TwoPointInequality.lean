/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-point inequalities for power means with an exponent below one

Mathlib-only tool.

Let `0 < q ≤ 1`. The power mean of two numbers `a, b ≥ 0` satisfies

`(((a ^ q + b ^ q) / 2) ^ (1 / q)) ^ 2 ≤ ((a + b) / 2) ^ 2 - (1 - q) * ((a - b) / 2) ^ 2`

(`sq_rpow_mean_le`). The factor `1 - q` is best possible, as `b → a` shows. For `a = exp (c + x)`
and `b = exp (c - x)` this is the inequality `2 log (cosh (q x)) ≤ q log (1 + q (sinh x) ^ 2)`
between even functions that vanish at `0`; the inequality between the derivatives for `x ≥ 0`
reduces to `sinh (s y) ≤ s sinh y` for `0 ≤ s ≤ 1`, the convexity of `sinh`.

`rpow_mean_mul_rpow_mean_le` is the consequence for two signs with correlation `t`: the *reverse
hypercontractive inequality* on two points. The product of the power means of `(a, b)` and `(c, d)`
with exponents `p` and `q` is at most the mean of the product of the values at the two signs, if
`0 ≤ t` and `t ^ 2 ≤ (1 - p) * (1 - q)`.
-/

@[expose] public section

open Real

namespace BernoulliCube

/-- The hyperbolic sine is convex on `[0, ∞)`, so it grows at least linearly. -/
theorem sinh_mul_le_mul_sinh {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) :
    sinh (s * y) ≤ s * sinh y := by
  have hconv : ConvexOn ℝ (Set.Ici 0) sinh := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn (by
        rw [Real.deriv_sinh]
        exact differentiable_cosh.differentiableOn) fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    simpa using hx.le
  have h := hconv.2 (Set.mem_Ici.2 hy) Set.self_mem_Ici hs0 (sub_nonneg.2 hs1)
    (add_sub_cancel s 1)
  simpa using h

/-- The two-point inequality in the hyperbolic parametrization. -/
theorem two_mul_log_cosh_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (x : ℝ) :
    2 * log (cosh (q * x)) ≤ q * log (1 + q * sinh x ^ 2) := by
  wlog hx : 0 ≤ x generalizing x
  · simpa using this (-x) (by linarith)
  have hpos : ∀ x, 0 < 1 + q * sinh x ^ 2 := fun x => by positivity
  set F : ℝ → ℝ := fun x => q * log (1 + q * sinh x ^ 2) - 2 * log (cosh (q * x)) with hF
  have hderiv : ∀ x, HasDerivAt F (q * (q * (2 * sinh x * cosh x) / (1 + q * sinh x ^ 2)) -
      2 * (sinh (q * x) * q / cosh (q * x))) x := fun x => by
    have h1 : HasDerivAt (fun x => 1 + q * sinh x ^ 2) (q * (2 * sinh x * cosh x)) x := by
      simpa using (((hasDerivAt_sinh x).pow 2).const_mul q).const_add 1
    have h2 : HasDerivAt (fun x => cosh (q * x)) (sinh (q * x) * q) x := by
      have h : HasDerivAt (fun x => q * x) q x := by simpa using (hasDerivAt_id x).const_mul q
      exact h.cosh
    exact ((h1.log (hpos x).ne').const_mul q).sub ((h2.log (cosh_pos _).ne').const_mul 2)
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    -- `sinh (q x) ≤ q sinh x cosh (x - q x)`, by the convexity of `sinh`
    have hkey : sinh (q * x) ≤ q * (sinh x * cosh (x - q * x)) := by
      have h := sinh_mul_le_mul_sinh (s := q / (2 - q)) (y := (2 - q) * x)
        (div_nonneg hq0.le (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
        (mul_nonneg (by linarith) hx.le)
      have e1 : q / (2 - q) * ((2 - q) * x) = x - (x - q * x) := by
        field_simp [show 2 - q ≠ 0 by linarith]
        ring
      have e2 : (2 - q) * x = x + (x - q * x) := by ring
      rw [e1, e2, sinh_sub, sinh_add, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h
      have e3 : sinh (q * x) =
          sinh x * cosh (x - q * x) - cosh x * sinh (x - q * x) := by
        rw [← sinh_sub]
        ring_nf
      rw [e3]
      linarith
    rw [cosh_sub] at hkey
    rw [(hderiv x).deriv, sub_nonneg, mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (cosh_pos _) (hpos x)]
    have := mul_le_mul_of_nonneg_left hkey (mul_nonneg zero_le_two hq0.le)
    linarith
  have h := hmono Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  simp only [hF, mul_zero, sinh_zero, cosh_zero, log_one] at h
  norm_num at h
  exact h

/-- The two-point inequality for positive numbers. -/
private theorem sq_rpow_mean_exp_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (u v : ℝ) :
    (((exp u ^ q + exp v ^ q) / 2) ^ (1 / q)) ^ 2 ≤
      ((exp u + exp v) / 2) ^ 2 - (1 - q) * ((exp u - exp v) / 2) ^ 2 := by
  obtain ⟨c, x, rfl, rfl⟩ : ∃ c x, u = c + x ∧ v = c - x :=
    ⟨(u + v) / 2, (u - v) / 2, by ring, by ring⟩
  have h1 : (exp (c + x) ^ q + exp (c - x) ^ q) / 2 = exp (c * q) * cosh (q * x) := by
    rw [← exp_mul, ← exp_mul, cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add]
    ring_nf
  have h2 : (exp (c + x) + exp (c - x)) / 2 = exp c * cosh x := by
    rw [cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add, ← sub_eq_add_neg]
  have h3 : (exp (c + x) - exp (c - x)) / 2 = exp c * sinh x := by
    rw [sinh_eq, mul_div_assoc', mul_sub, ← exp_add, ← exp_add, ← sub_eq_add_neg]
  have h4 : (cosh (q * x) ^ (1 / q)) ^ 2 ≤ 1 + q * sinh x ^ 2 := by
    have hpos : 0 < 1 + q * sinh x ^ 2 := by positivity
    rw [rpow_def_of_pos (cosh_pos _), ← exp_natCast_mul, ← le_log_iff_exp_le hpos, mul_one_div,
      Nat.cast_ofNat, mul_div_assoc', div_le_iff₀' hq0]
    exact two_mul_log_cosh_le hq0 hq1 x
  have h5 : exp (c * q) ^ (1 / q) = exp c := by
    rw [← exp_mul, mul_assoc, mul_one_div_cancel hq0.ne', mul_one]
  rw [h1, h2, h3, mul_rpow (exp_pos _).le (cosh_pos _).le, h5, mul_pow, mul_pow, mul_pow, cosh_sq x]
  calc exp c ^ 2 * (cosh (q * x) ^ (1 / q)) ^ 2 ≤ exp c ^ 2 * (1 + q * sinh x ^ 2) := by gcongr
    _ = _ := by ring

/-- **The two-point inequality** for the power mean with an exponent `0 < q ≤ 1`: its square is
smaller than the square of the arithmetic mean by at least `1 - q` times the square of the half
difference. -/
theorem sq_rpow_mean_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((a ^ q + b ^ q) / 2) ^ (1 / q)) ^ 2 ≤ ((a + b) / 2) ^ 2 - (1 - q) * ((a - b) / 2) ^ 2 := by
  -- both sides are continuous, so it is enough to consider positive numbers
  have hq : Continuous fun x : ℝ => x ^ q := continuous_rpow_const hq0.le
  have hq' : Continuous fun x : ℝ => x ^ (1 / q) := continuous_rpow_const (by positivity)
  have hleft : Continuous fun x : ℝ × ℝ => (((x.1 ^ q + x.2 ^ q) / 2) ^ (1 / q)) ^ 2 :=
    (hq'.comp (((hq.comp continuous_fst).add (hq.comp continuous_snd)).div_const 2)).pow 2
  have hright : Continuous fun x : ℝ × ℝ =>
      ((x.1 + x.2) / 2) ^ 2 - (1 - q) * ((x.1 - x.2) / 2) ^ 2 := by fun_prop
  have hab : (a, b) ∈ closure (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨ha, hb⟩
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      (((x.1 ^ q + x.2 ^ q) / 2) ^ (1 / q)) ^ 2 ≤
        ((x.1 + x.2) / 2) ^ 2 - (1 - q) * ((x.1 - x.2) / 2) ^ 2 := fun x hx => by
    have h := sq_rpow_mean_exp_le hq0 hq1 (log x.1) (log x.2)
    rwa [exp_log hx.1, exp_log hx.2] at h
  have h := le_on_closure hpos hleft.continuousOn hright.continuousOn hab
  dsimp only at h
  exact h

/-- **Reverse hypercontractivity on two points.** Let two signs have mean `0` and correlation `t`,
so that they agree with probability `(1 + t) / 2`. If `0 ≤ t` and `t ^ 2 ≤ (1 - p) * (1 - q)`, then
the mean of the product of a function of the first sign, with values `a` and `b`, and a function of
the second, with values `c` and `d`, is at least the product of their power means with the exponents
`p` and `q`. -/
theorem rpow_mean_mul_rpow_mean_le {p q t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (ht0 : 0 ≤ t) (ht : t ^ 2 ≤ (1 - p) * (1 - q)) {a b c d : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((a ^ p + b ^ p) / 2) ^ (1 / p) * ((c ^ q + d ^ q) / 2) ^ (1 / q) ≤
      ((1 + t) * (a * c + b * d) + (1 - t) * (a * d + b * c)) / 4 := by
  have h1 := sq_rpow_mean_le hp0 hp1 ha hb
  have h2 := sq_rpow_mean_le hq0 hq1 hc hd
  -- the means and the half differences
  set α := (a + b) / 2
  set δ := (a - b) / 2
  set β := (c + d) / 2
  set ε := (c - d) / 2
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hδ : |δ| ≤ α := abs_le.2 ⟨by simp only [α, δ]; linarith, by simp only [α, δ]; linarith⟩
  have hε : |ε| ≤ β := abs_le.2 ⟨by simp only [β, ε]; linarith, by simp only [β, ε]; linarith⟩
  have hgoal : ((1 + t) * (a * c + b * d) + (1 - t) * (a * d + b * c)) / 4 =
      α * β + t * (δ * ε) := by
    simp only [α, β, δ, ε]
    ring
  rw [hgoal]
  set x := √(1 - p)
  set y := √(1 - q)
  have hx2 : x ^ 2 = 1 - p := sq_sqrt (by linarith)
  have hy2 : y ^ 2 = 1 - q := sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := sqrt_nonneg _
  have hy0 : 0 ≤ y := sqrt_nonneg _
  have hx1 : x ≤ 1 := sqrt_le_one.2 (by linarith)
  have hy1 : y ≤ 1 := sqrt_le_one.2 (by linarith)
  have hxy : t ≤ x * y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hx2, hy2]
    exact ht
  -- both sides are compared with `α β - x y |δ| |ε|`
  have h3 : x * |δ| ≤ α := (mul_le_of_le_one_left (abs_nonneg _) hx1).trans hδ
  have h4 : y * |ε| ≤ β := (mul_le_of_le_one_left (abs_nonneg _) hy1).trans hε
  have hnn : 0 ≤ α * β - x * |δ| * (y * |ε|) :=
    sub_nonneg.2 (mul_le_mul h3 h4 (by positivity) hα)
  have hdiff : α * β - x * |δ| * (y * |ε|) ≤ α * β + t * (δ * ε) := by
    have h5 : t * |δ * ε| ≤ x * y * |δ * ε| := by gcongr
    have h6 := mul_le_mul_of_nonneg_left (neg_abs_le (δ * ε)) ht0
    rw [abs_mul] at h5 h6
    linarith
  refine le_trans (le_of_sq_le_sq ?_ hnn) hdiff
  rw [← hx2, ← sq_abs δ] at h1
  rw [← hy2, ← sq_abs ε] at h2
  rw [mul_pow]
  refine (mul_le_mul h1 h2 (sq_nonneg _) ((sq_nonneg _).trans h1)).trans ?_
  have := sq_nonneg (α * (y * |ε|) - β * (x * |δ|))
  linarith

end BernoulliCube
