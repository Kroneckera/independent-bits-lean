/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Convexity from a quadratic form in logarithmic derivatives

Outline: `GUIDE.md` §1.10.

* `convexOn_exp_comp`: if `g'' + g' ^ 2 ≥ 0`, then `exp ∘ g` is convex, since
  `(exp ∘ g)'' = (g'' + g' ^ 2) exp ∘ g`.
* `convexOn_rpow_mul_prod_rpow`: for `0 ≤ εⱼ` with `∑ εⱼ ≤ ξ < 1`, the function
  `t ↦ (1 - t ξ) ^ s * ∏ⱼ (1 - t εⱼ) ^ (-cⱼ)` is convex on `[0, 1]` as soon as the quadratic form
  `(s X - ∑ cⱼ Eⱼ) ^ 2 - s X ^ 2 + ∑ cⱼ Eⱼ ^ 2` is nonnegative for `Eⱼ ≥ 0`, `∑ Eⱼ ≤ X`. The
  logarithmic derivatives `X = ξ / (1 - t ξ)` and `Eⱼ = εⱼ / (1 - t εⱼ)` have their own squares as
  derivatives, and `∑ Eⱼ ≤ X`.

This is the analytic step of the isolation inequalities: the probability that the root is isolated
is affine along an edge at the root, and the bound it has to exceed is convex.

* `rpow_le_prod_rpow_of_affine`: let `o`, `x`, `yⱼ` be affine in `r ∈ [0, 1]`, decreasing, with
  `o ≤ x`, `o ≤ yⱼ`, and let the relative losses satisfy `∑ⱼ (y₀ⱼ - y₁ⱼ) / y₀ⱼ ≤ (o₀ - o₁) / o₀`. If
  `0 ≤ bⱼ < β` and the form `(β X - ∑ bⱼ Eⱼ) ^ 2 - a β X ^ 2 + a ∑ bⱼ Eⱼ ^ 2` is nonnegative for
  `Eⱼ ≥ 0`, `∑ Eⱼ ≤ X`, then `o ^ β ≤ x ^ a ∏ⱼ yⱼ ^ bⱼ` passes from `r = 0, 1` to all `r`.
  For `o₁ > 0` it is the convexity above applied to `(o ^ β ∏ⱼ yⱼ ^ (-bⱼ)) ^ (1 / a)`; for `o₁ = 0`
  it is `∏ⱼ (1 - r εⱼ) ≥ 1 - r` together with `a + bⱼ ≤ β`, which is the form at a vertex of the
  simplex.
-/

@[expose] public section

open Finset

namespace Percolation

/-- **Convexity of `exp ∘ g`** from the second derivative `(g'' + g' ^ 2) exp ∘ g`. -/
theorem convexOn_exp_comp {D : Set ℝ} (hD : Convex ℝ D) {g g' g'' : ℝ → ℝ}
    (hc : ContinuousOn g D) (hg : ∀ t ∈ interior D, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ interior D, HasDerivAt g' (g'' t) t)
    (h : ∀ t ∈ interior D, 0 ≤ g'' t + g' t ^ 2) : ConvexOn ℝ D fun t => Real.exp (g t) := by
  have hf : ContinuousOn (fun t => Real.exp (g t)) D := Real.continuous_exp.comp_continuousOn hc
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => g' t * Real.exp (g t))
    (f'' := fun t => (g'' t + g' t ^ 2) * Real.exp (g t)) hD hf ?_ ?_ ?_
  · intro t ht
    convert (hg t ht).exp.hasDerivWithinAt using 1
    ring
  · intro t ht
    convert ((hg' t ht).mul (hg t ht).exp).hasDerivWithinAt using 1
    ring
  · intro t ht
    exact mul_nonneg (h t ht) (Real.exp_pos _).le

/-- Nonnegativity of `1 - t * a` on `[0, 1]` when `0 ≤ a ≤ b < 1`. -/
private theorem one_sub_mul_pos_of_le {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - t * a := by
  have := mul_le_of_le_one_left ha ht.2
  linarith

/-- Derivative of `x ↦ log (1 - x * a)` on the set where `1 - t * a > 0`. -/
private theorem hasDerivAt_log_one_sub_mul (a t : ℝ) (ht : 0 < 1 - t * a) :
    HasDerivAt (fun x => Real.log (1 - x * a)) (-a / (1 - t * a)) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have hlin : HasDerivAt (fun x => 1 - x * a) (-a) t := (hasDerivAt_mul_const a).const_sub 1
  exact (HasDerivAt.comp t hlog hlin).congr_deriv
    (show (1 - t * a)⁻¹ * -a = -a / (1 - t * a) by ring)

/-- Derivative of `x ↦ a / (1 - x * a)`, which is the square of its value. -/
private theorem hasDerivAt_div_one_sub_mul (a t : ℝ) (ht : 1 - t * a ≠ 0) :
    HasDerivAt (fun x => a / (1 - x * a)) ((a / (1 - t * a)) ^ 2) t := by
  have h := (hasDerivAt_const t a).div ((hasDerivAt_mul_const a).const_sub 1) ht
  convert h using 1
  rw [div_pow]
  ring

/-- **Convexity of a ratio of powers along a segment.** Let `0 ≤ εⱼ` and `∑ εⱼ ≤ ξ < 1`. If the
quadratic form `(s X - ∑ cⱼ Eⱼ) ^ 2 - s X ^ 2 + ∑ cⱼ Eⱼ ^ 2` is nonnegative whenever `Eⱼ ≥ 0` and
`∑ Eⱼ ≤ X`, then `t ↦ (1 - t ξ) ^ s * ∏ⱼ (1 - t εⱼ) ^ (-cⱼ)` is convex on `[0, 1]`. -/
theorem convexOn_rpow_mul_prod_rpow {ι : Type*} (J : Finset ι) {s ξ : ℝ} {c ε : ι → ℝ}
    (hε : ∀ j ∈ J, 0 ≤ ε j) (hεξ : ∑ j ∈ J, ε j ≤ ξ) (hξ : ξ < 1)
    (hQ : ∀ (X : ℝ) (E : ι → ℝ), (∀ j ∈ J, 0 ≤ E j) → ∑ j ∈ J, E j ≤ X →
      0 ≤ (s * X - ∑ j ∈ J, c j * E j) ^ 2 - s * X ^ 2 + ∑ j ∈ J, c j * E j ^ 2) :
    ConvexOn ℝ (Set.Icc 0 1) fun t => (1 - t * ξ) ^ s * ∏ j ∈ J, (1 - t * ε j) ^ (-c j) := by
  have hεξj : ∀ j ∈ J, ε j ≤ ξ := fun j hj => (Finset.single_le_sum hε hj).trans hεξ
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * ξ :=
    fun t ht => one_sub_mul_pos_of_le ((Finset.sum_nonneg hε).trans hεξ) le_rfl hξ ht
  have hposj : ∀ j ∈ J, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * ε j :=
    fun j hj t ht => one_sub_mul_pos_of_le (hε j hj) (hεξj j hj) hξ ht
  -- the logarithm `g` of the integrand and its first two derivatives on `[0, 1]`
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt
        (fun x => s * Real.log (1 - x * ξ) + ∑ j ∈ J, (-c j) * Real.log (1 - x * ε j))
        (-s * (ξ / (1 - t * ξ)) + ∑ j ∈ J, c j * (ε j / (1 - t * ε j))) t := fun t ht => by
    convert ((hasDerivAt_log_one_sub_mul ξ t (hpos t ht)).const_mul s).add
      (HasDerivAt.fun_sum fun j hj =>
        (hasDerivAt_log_one_sub_mul (ε j) t (hposj j hj t ht)).const_mul (-c j)) using 1
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x => -s * (ξ / (1 - x * ξ)) + ∑ j ∈ J, c j * (ε j / (1 - x * ε j)))
        (-s * (ξ / (1 - t * ξ)) ^ 2 + ∑ j ∈ J, c j * (ε j / (1 - t * ε j)) ^ 2) t :=
    fun t ht => ((hasDerivAt_div_one_sub_mul ξ t (hpos t ht).ne').const_mul (-s)).add
      (HasDerivAt.fun_sum fun j hj =>
        (hasDerivAt_div_one_sub_mul (ε j) t (hposj j hj t ht).ne').const_mul (c j))
  have hnn : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      0 ≤ (-s * (ξ / (1 - t * ξ)) ^ 2 + ∑ j ∈ J, c j * (ε j / (1 - t * ε j)) ^ 2)
        + (-s * (ξ / (1 - t * ξ)) + ∑ j ∈ J, c j * (ε j / (1 - t * ε j))) ^ 2 := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hEnn : ∀ j ∈ J, 0 ≤ ε j / (1 - t * ε j) :=
      fun j hj => div_nonneg (hε j hj) (hposj j hj t ht').le
    have hEsum : ∑ j ∈ J, ε j / (1 - t * ε j) ≤ ξ / (1 - t * ξ) :=
      calc ∑ j ∈ J, ε j / (1 - t * ε j) ≤ ∑ j ∈ J, ε j / (1 - t * ξ) :=
            Finset.sum_le_sum fun j hj =>
              div_le_div_of_nonneg_left (hε j hj) (hpos t ht')
                (sub_le_sub_left (mul_le_mul_of_nonneg_left (hεξj j hj) ht'.1) 1)
        _ = (∑ j ∈ J, ε j) / (1 - t * ξ) := (Finset.sum_div ..).symm
        _ ≤ ξ / (1 - t * ξ) := div_le_div_of_nonneg_right hεξ (hpos t ht').le
    exact le_of_le_of_eq (hQ (ξ / (1 - t * ξ)) (fun j => ε j / (1 - t * ε j)) hEnn hEsum)
      (by ring)
  have hconv := convexOn_exp_comp (D := Set.Icc (0 : ℝ) 1) (convex_Icc 0 1)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (interior_subset ht))
    (fun t ht => hderiv2 t (interior_subset ht)) hnn
  refine hconv.congr fun t ht => ?_
  dsimp only
  rw [Real.exp_add, Real.exp_sum, Real.rpow_def_of_pos (hpos t ht)]
  congr 1
  · congr 1
    ring
  · exact Finset.prod_congr rfl fun j hj => by
      rw [Real.rpow_def_of_pos (hposj j hj t ht)]
      congr 1
      ring

/-! ### The scalar step of the isolation inequalities -/

section Scalar

variable {ι : Type*} (s : Finset ι)

/-- At a vertex of the simplex the form of the lift gives `a + bⱼ ≤ β`, and at `0` it gives
`a ≤ β`. -/
private theorem add_le_of_liftForm {a β : ℝ} {b : ι → ℝ} (hβ : 0 < β)
    (hbβ : ∀ j ∈ s, b j < β)
    (hQ : ∀ (X : ℝ) (E : ι → ℝ), (∀ j ∈ s, 0 ≤ E j) → ∑ j ∈ s, E j ≤ X →
      0 ≤ (β * X - ∑ j ∈ s, b j * E j) ^ 2 - a * β * X ^ 2 + a * ∑ j ∈ s, b j * E j ^ 2) :
    a ≤ β ∧ ∀ j ∈ s, a + b j ≤ β := by
  classical
  have h0 := hQ 1 (fun _ => 0) (fun _ _ => le_rfl) (by simp)
  simp only [mul_zero, Finset.sum_const_zero, sub_zero, mul_one, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h0
  have hab : a ≤ β := by nlinarith
  refine ⟨hab, fun j hj => ?_⟩
  have hpos : 0 < β - b j := sub_pos.2 (hbβ j hj)
  have h1 := hQ 1 (fun k => if k = j then 1 else 0)
    (fun k _ => by split_ifs <;> norm_num) (by simp [hj])
  have e1 : ∑ k ∈ s, b k * (if k = j then (1 : ℝ) else 0) = b j := by simp [hj]
  have e2 : ∑ k ∈ s, b k * (if k = j then (1 : ℝ) else 0) ^ 2 = b j := by simp [hj]
  simp only [e1, e2] at h1
  nlinarith

/-- A product of `y ^ b` and `y ^ (-b)` over positive `y` is one. -/
private theorem prod_rpow_mul_prod_rpow_neg {ι : Type*} (s : Finset ι) {y b : ι → ℝ}
    (hy : ∀ j ∈ s, 0 < y j) : (∏ j ∈ s, y j ^ b j) * ∏ j ∈ s, y j ^ (-b j) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j hj => ?_
  rw [Real.rpow_neg (hy j hj).le, mul_inv_cancel₀ (Real.rpow_pos_of_pos (hy j hj) _).ne']

/-- Raising `g ^ (p / a) * ∏ fⱼ ^ (-(bⱼ / a))` to the power `a` gives `g ^ p * ∏ fⱼ ^ (-bⱼ)`. -/
private theorem rpow_div_mul_prod_rpow_pow {ι : Type*} (s : Finset ι) {a p g : ℝ} {b f : ι → ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (hf : ∀ j ∈ s, 0 ≤ f j) :
    (g ^ (p / a) * ∏ j ∈ s, f j ^ (-(b j / a))) ^ a = g ^ p * ∏ j ∈ s, f j ^ (-b j) := by
  have hnn : ∀ j ∈ s, 0 ≤ f j ^ (-(b j / a)) := fun j hj => Real.rpow_nonneg (hf j hj) _
  have h1 : (∏ j ∈ s, f j ^ (-(b j / a))) ^ a = ∏ j ∈ s, f j ^ (-b j) := by
    rw [← Real.finsetProd_rpow s _ hnn a]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← Real.rpow_mul (hf j hj), neg_mul, div_mul_cancel₀ _ ha.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hg (p / a)) (Finset.prod_nonneg hnn), h1,
    ← Real.rpow_mul hg, div_mul_cancel₀ _ ha.ne']

/-- If `g ^ β ≤ x ^ a * ∏ yⱼ ^ bⱼ`, then `g ^ (β / a) * ∏ yⱼ ^ (-(bⱼ / a)) ≤ x`. -/
private theorem rpow_div_mul_prod_le_of_le {ι : Type*} (s : Finset ι) {a β g x : ℝ}
    {b y : ι → ℝ} (ha : 0 < a) (hg : 0 < g) (hy : ∀ j ∈ s, 0 < y j) (hx : 0 ≤ x)
    (h : g ^ β ≤ x ^ a * ∏ j ∈ s, y j ^ b j) :
    g ^ (β / a) * ∏ j ∈ s, y j ^ (-(b j / a)) ≤ x := by
  have hM : 0 ≤ g ^ (β / a) * ∏ j ∈ s, y j ^ (-(b j / a)) :=
    mul_nonneg (Real.rpow_nonneg hg.le _)
      (Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hy j hj).le _)
  have hP : 0 ≤ ∏ j ∈ s, y j ^ (-b j) :=
    Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hy j hj).le _
  refine (Real.rpow_le_rpow_iff hM hx ha).1 ?_
  rw [rpow_div_mul_prod_rpow_pow s ha hg.le (fun j hj => (hy j hj).le)]
  calc g ^ β * ∏ j ∈ s, y j ^ (-b j) ≤ (x ^ a * ∏ j ∈ s, y j ^ b j) * ∏ j ∈ s, y j ^ (-b j) :=
        mul_le_mul_of_nonneg_right h hP
    _ = x ^ a := by rw [mul_assoc, prod_rpow_mul_prod_rpow_neg s hy, mul_one]

/-- Converse of `rpow_div_mul_prod_le_of_le`: `g ^ (β / a) * ∏ yⱼ ^ (-(bⱼ / a)) ≤ x` gives
`g ^ β ≤ x ^ a * ∏ yⱼ ^ bⱼ`. -/
private theorem le_mul_prod_of_rpow_div_mul_prod_le {ι : Type*} (s : Finset ι) {a β g x : ℝ}
    {b y : ι → ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hy : ∀ j ∈ s, 0 < y j)
    (h : g ^ (β / a) * ∏ j ∈ s, y j ^ (-(b j / a)) ≤ x) :
    g ^ β ≤ x ^ a * ∏ j ∈ s, y j ^ b j := by
  have hM : 0 ≤ g ^ (β / a) * ∏ j ∈ s, y j ^ (-(b j / a)) :=
    mul_nonneg (Real.rpow_nonneg hg _)
      (Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hy j hj).le _)
  have hA := Real.rpow_le_rpow hM h ha.le
  rw [rpow_div_mul_prod_rpow_pow s ha hg (fun j hj => (hy j hj).le)] at hA
  have hP : 0 ≤ ∏ j ∈ s, y j ^ b j :=
    Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hy j hj).le _
  calc g ^ β = g ^ β * (∏ j ∈ s, y j ^ (-b j)) * ∏ j ∈ s, y j ^ b j := by
        rw [mul_assoc, mul_comm (∏ j ∈ s, y j ^ (-b j)), prod_rpow_mul_prod_rpow_neg s hy, mul_one]
    _ ≤ x ^ a * ∏ j ∈ s, y j ^ b j := mul_le_mul_of_nonneg_right hA hP

/-- `∏ⱼ (1 - uⱼ) ≥ 1 - ∑ⱼ uⱼ` for `uⱼ ∈ [0, 1]`. -/
theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ j ∈ s, 0 ≤ u j) (hu1 : ∀ j ∈ s, u j ≤ 1) :
    1 - ∑ j ∈ s, u j ≤ ∏ j ∈ s, (1 - u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have ih' := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu1 j (Finset.mem_insert_of_mem hj))
    have hsum : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have h1 := mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 (hu1 i (Finset.mem_insert_self i s)))
    nlinarith [mul_nonneg (hu i (Finset.mem_insert_self i s)) hsum]

/-- Expansion of `(1 - t) * y₀ + t * y₁` through the relative loss `(y₀ - y₁) / y₀`. -/
private theorem affine_eq_mul_one_sub {y₀ y₁ t : ℝ} (h : y₀ ≠ 0) :
    (1 - t) * y₀ + t * y₁ = y₀ * (1 - t * ((y₀ - y₁) / y₀)) := by
  field_simp
  ring

/-- The relative losses `(y₀ j - y₁ j) / y₀ j` sum to at most `D / o₀` when the losses
`d j` dominate them in absolute terms and `∑ d j ≤ D`. -/
private theorem sum_relLoss_le {ι : Type*} (s : Finset ι) {o₀ D : ℝ} {y₀ y₁ d : ι → ℝ}
    (ho₀ : 0 < o₀) (hy₀ : ∀ j ∈ s, o₀ ≤ y₀ j)
    (hd : ∀ j ∈ s, (y₀ j - y₁ j) * o₀ ≤ y₀ j * d j) (hds : ∑ j ∈ s, d j ≤ D) :
    ∑ j ∈ s, (y₀ j - y₁ j) / y₀ j ≤ D / o₀ :=
  calc ∑ j ∈ s, (y₀ j - y₁ j) / y₀ j ≤ ∑ j ∈ s, d j / o₀ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [div_le_div_iff₀ (ho₀.trans_le (hy₀ j hj)) ho₀, mul_comm (d j)]
        exact hd j hj
    _ = (∑ j ∈ s, d j) / o₀ := (Finset.sum_div _ _ _).symm
    _ ≤ D / o₀ := div_le_div_of_nonneg_right hds ho₀.le

/-- The scalar step of the lift when the contracted network has `o₁ = 0`: then
`∏ⱼ (1 - r εⱼ) ≥ 1 - r`. -/
private theorem lift_step_of_eq_zero {a β : ℝ} {b : ι → ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hb : ∀ j ∈ s, 0 ≤ b j) (hab : a ≤ β)
    (habj : ∀ j ∈ s, a + b j ≤ β)
    {r o₀ x₀ x₁ : ℝ} {y₀ y₁ d : ι → ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (ho₀ : 0 < o₀) (hx0 : 0 ≤ x₀) (hx₁ : 0 ≤ x₁)
    (hy : ∀ j ∈ s, y₁ j ≤ y₀ j) (hy₀ : ∀ j ∈ s, o₀ ≤ y₀ j)
    (hd : ∀ j ∈ s, (y₀ j - y₁ j) * o₀ ≤ y₀ j * d j)
    (hds : ∑ j ∈ s, d j ≤ o₀) (h₀ : o₀ ^ β ≤ x₀ ^ a * ∏ j ∈ s, y₀ j ^ b j) :
    ((1 - r) * o₀) ^ β ≤
      ((1 - r) * x₀ + r * x₁) ^ a * ∏ j ∈ s, ((1 - r) * y₀ j + r * y₁ j) ^ b j := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr₁
  have ho : ∀ j ∈ s, 0 < y₀ j := fun j hj => ho₀.trans_le (hy₀ j hj)
  obtain ⟨ε, hε⟩ : ∃ ε : ι → ℝ, ∀ j, ε j = (y₀ j - y₁ j) / y₀ j := ⟨_, fun j => rfl⟩
  have hε0 : ∀ j ∈ s, 0 ≤ ε j := fun j hj => by
    rw [hε]; exact div_nonneg (sub_nonneg.2 (hy j hj)) (ho j hj).le
  have hεs : ∑ j ∈ s, ε j ≤ 1 := by
    simp only [hε]
    exact (sum_relLoss_le s ho₀ hy₀ hd hds).trans (div_self ho₀.ne').le
  have hεone : ∀ j ∈ s, ε j ≤ 1 := fun j hj => (single_le_sum hε0 hj).trans hεs
  have hyε : ∀ j ∈ s, (1 - r) * y₀ j + r * y₁ j = y₀ j * (1 - r * ε j) := fun j hj => by
    rw [hε j]; exact affine_eq_mul_one_sub (ho j hj).ne'
  have hru1 : ∀ j ∈ s, r * ε j ≤ 1 := fun j hj =>
    (mul_le_mul hr₁ (hεone j hj) (hε0 j hj) zero_le_one).trans_eq (mul_one 1)
  have hu0 : ∀ j ∈ s, 0 ≤ 1 - r * ε j := fun j hj => sub_nonneg.2 (hru1 j hj)
  have hprod_eq : ∏ j ∈ s, ((1 - r) * y₀ j + r * y₁ j) ^ b j =
      (∏ j ∈ s, y₀ j ^ b j) * ∏ j ∈ s, (1 - r * ε j) ^ b j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => by
      rw [hyε j hj, Real.mul_rpow (ho j hj).le (hu0 j hj)]
  have hP0 : 0 ≤ ∏ j ∈ s, y₀ j ^ b j :=
    Finset.prod_nonneg fun j hj => Real.rpow_nonneg (ho j hj).le _
  have hU : 1 - r ≤ ∏ j ∈ s, (1 - r * ε j) := by
    have h := prod_one_sub_ge_one_sub_sum s (fun j => r * ε j)
      (fun j hj => mul_nonneg hr₀ (hε0 j hj)) hru1
    simp only [← Finset.mul_sum] at h
    exact (sub_le_sub_left (mul_le_of_le_one_right hr₀ hεs) 1).trans h
  have hQc : (1 - r) ^ (β - a) ≤ ∏ j ∈ s, (1 - r * ε j) ^ b j :=
    calc (1 - r) ^ (β - a) ≤ (∏ j ∈ s, (1 - r * ε j)) ^ (β - a) :=
          Real.rpow_le_rpow h1r hU (sub_nonneg.2 hab)
      _ = ∏ j ∈ s, (1 - r * ε j) ^ (β - a) := (Real.finsetProd_rpow s _ hu0 _).symm
      _ ≤ ∏ j ∈ s, (1 - r * ε j) ^ b j :=
          Finset.prod_le_prod₀ (fun j hj => Real.rpow_nonneg (hu0 j hj) _) fun j hj =>
            Real.rpow_le_rpow_of_exponent_ge' (hu0 j hj)
              (sub_le_self _ (mul_nonneg hr₀ (hε0 j hj))) (hb j hj)
              (le_sub_iff_add_le'.2 (habj j hj))
  have hsplit : (1 - r) ^ β = (1 - r) ^ a * (1 - r) ^ (β - a) := by
    rw [← Real.rpow_add' h1r (by linarith : (0 : ℝ) < a + (β - a)).ne']
    congr 1
    ring
  have hX0 : 0 ≤ (1 - r) * x₀ + r * x₁ := add_nonneg (mul_nonneg h1r hx0) (mul_nonneg hr₀ hx₁)
  have hXa : ((1 - r) * x₀) ^ a ≤ ((1 - r) * x₀ + r * x₁) ^ a :=
    Real.rpow_le_rpow (mul_nonneg h1r hx0) (le_add_of_nonneg_right (mul_nonneg hr₀ hx₁)) ha.le
  rw [hprod_eq]
  calc ((1 - r) * o₀) ^ β = (1 - r) ^ a * (1 - r) ^ (β - a) * o₀ ^ β := by
        rw [Real.mul_rpow h1r ho₀.le, hsplit]
    _ ≤ (1 - r) ^ a * (1 - r) ^ (β - a) * (x₀ ^ a * ∏ j ∈ s, y₀ j ^ b j) :=
        mul_le_mul_of_nonneg_left h₀
          (mul_nonneg (Real.rpow_nonneg h1r _) (Real.rpow_nonneg h1r _))
    _ = ((1 - r) * x₀) ^ a * ((∏ j ∈ s, y₀ j ^ b j) * (1 - r) ^ (β - a)) := by
        rw [Real.mul_rpow h1r hx0]; ring
    _ ≤ ((1 - r) * x₀ + r * x₁) ^ a *
          ((∏ j ∈ s, y₀ j ^ b j) * ∏ j ∈ s, (1 - r * ε j) ^ b j) :=
        mul_le_mul hXa (mul_le_mul_of_nonneg_left hQc hP0)
          (mul_nonneg hP0 (Real.rpow_nonneg h1r _)) (Real.rpow_nonneg hX0 _)

/-- The scalar step of the lift when the contracted network has `o₁ > 0`: the bound for the root
is convex along the edge (`convexOn_rpow_mul_prod_rpow`). -/
private theorem lift_step_of_pos {a β : ℝ} {b : ι → ℝ} (ha : 0 < a)
    (hQ : ∀ (X : ℝ) (E : ι → ℝ), (∀ j ∈ s, 0 ≤ E j) → ∑ j ∈ s, E j ≤ X →
      0 ≤ (β * X - ∑ j ∈ s, b j * E j) ^ 2 - a * β * X ^ 2 + a * ∑ j ∈ s, b j * E j ^ 2)
    {r o₀ o₁ x₀ x₁ : ℝ} {y₀ y₁ d : ι → ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (ho₁ : 0 < o₁) (ho : o₁ ≤ o₀) (hx₁ : o₁ ≤ x₁) (hx : x₁ ≤ x₀)
    (hy₁ : ∀ j ∈ s, o₁ ≤ y₁ j) (hy : ∀ j ∈ s, y₁ j ≤ y₀ j) (hy₀ : ∀ j ∈ s, o₀ ≤ y₀ j)
    (hd : ∀ j ∈ s, (y₀ j - y₁ j) * o₀ ≤ y₀ j * d j) (hds : ∑ j ∈ s, d j ≤ o₀ - o₁)
    (h₀ : o₀ ^ β ≤ x₀ ^ a * ∏ j ∈ s, y₀ j ^ b j) (h₁ : o₁ ^ β ≤ x₁ ^ a * ∏ j ∈ s, y₁ j ^ b j) :
    ((1 - r) * o₀ + r * o₁) ^ β ≤
      ((1 - r) * x₀ + r * x₁) ^ a * ∏ j ∈ s, ((1 - r) * y₀ j + r * y₁ j) ^ b j := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr₁
  have ho0 : 0 < o₀ := ho₁.trans_le ho
  have hy0 : ∀ j ∈ s, 0 < y₀ j := fun j hj => ho0.trans_le (hy₀ j hj)
  have hy1 : ∀ j ∈ s, 0 < y₁ j := fun j hj => ho₁.trans_le (hy₁ j hj)
  have hx1 : 0 < x₁ := ho₁.trans_le hx₁
  have hx0 : 0 < x₀ := hx1.trans_le hx
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = (o₀ - o₁) / o₀ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ι → ℝ, ∀ j, ε j = (y₀ j - y₁ j) / y₀ j := ⟨_, fun j => rfl⟩
  have hξ0 : 0 ≤ ξ := by rw [hξ]; exact div_nonneg (by linarith) ho0.le
  have hξ1 : ξ < 1 := by rw [hξ, div_lt_one ho0]; linarith
  have hε0 : ∀ j ∈ s, 0 ≤ ε j := fun j hj => by
    rw [hε]; exact div_nonneg (sub_nonneg.2 (hy j hj)) (hy0 j hj).le
  have hεs : ∑ j ∈ s, ε j ≤ ξ := by
    simp only [hε]
    rw [hξ]
    exact sum_relLoss_le s ho0 hy₀ hd hds
  have hεlt : ∀ j ∈ s, ε j < 1 := fun j hj =>
    lt_of_le_of_lt ((Finset.single_le_sum hε0 hj).trans hεs) hξ1
  have hyε : ∀ j ∈ s, ∀ t : ℝ, (1 - t) * y₀ j + t * y₁ j = y₀ j * (1 - t * ε j) :=
    fun j hj t => by rw [hε j]; exact affine_eq_mul_one_sub (hy0 j hj).ne'
  have hoξ : ∀ t : ℝ, (1 - t) * o₀ + t * o₁ = o₀ * (1 - t * ξ) := fun t => by
    rw [hξ]; exact affine_eq_mul_one_sub ho0.ne'
  -- the convex function `F t = (1 - t ξ) ^ (β / a) * ∏ (1 - t εⱼ) ^ (-(bⱼ / a))`
  have hQ' : ∀ (X : ℝ) (E : ι → ℝ), (∀ j ∈ s, 0 ≤ E j) → ∑ j ∈ s, E j ≤ X →
      0 ≤ (β / a * X - ∑ j ∈ s, b j / a * E j) ^ 2 - β / a * X ^ 2 +
        ∑ j ∈ s, b j / a * E j ^ 2 := by
    intro X E hE hX
    have e1 : ∑ j ∈ s, b j / a * E j = (∑ j ∈ s, b j * E j) / a := by
      simp only [Finset.sum_div, div_mul_eq_mul_div]
    have e2 : ∑ j ∈ s, b j / a * E j ^ 2 = (∑ j ∈ s, b j * E j ^ 2) / a := by
      simp only [Finset.sum_div, div_mul_eq_mul_div]
    rw [e1, e2]
    convert div_nonneg (hQ X E hE hX) (sq_nonneg a) using 1
    field_simp
  have hconv := convexOn_rpow_mul_prod_rpow s (s := β / a) (ξ := ξ) (c := fun j => b j / a)
    (ε := ε) hε0 hεs hξ1 hQ'
  have hεt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ∈ s, 0 < 1 - t * ε j := fun t ht j hj =>
    one_sub_mul_pos_of_le (hε0 j hj) le_rfl (hεlt j hj) ht
  have hξt : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * ξ := fun t ht =>
    one_sub_mul_pos_of_le hξ0 le_rfl hξ1 ht
  have hMt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (o₀ * (1 - t * ξ)) ^ (β / a) *
      ∏ j ∈ s, (y₀ j * (1 - t * ε j)) ^ (-(b j / a)) =
      (o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a))) *
        ((1 - t * ξ) ^ (β / a) * ∏ j ∈ s, (1 - t * ε j) ^ (-(b j / a))) := by
    intro t ht
    have hprod : ∏ j ∈ s, (y₀ j * (1 - t * ε j)) ^ (-(b j / a)) =
        (∏ j ∈ s, y₀ j ^ (-(b j / a))) * ∏ j ∈ s, (1 - t * ε j) ^ (-(b j / a)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj =>
        Real.mul_rpow (hy0 j hj).le (hεt t ht j hj).le
    rw [hprod, Real.mul_rpow ho0.le (hξt t ht).le]
    ring
  have hK0 : o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a)) ≤ x₀ :=
    rpow_div_mul_prod_le_of_le s ha ho0 hy0 hx0.le h₀
  have hK1 : o₁ ^ (β / a) * ∏ j ∈ s, y₁ j ^ (-(b j / a)) ≤ x₁ :=
    rpow_div_mul_prod_le_of_le s ha ho₁ hy1 hx1.le h₁
  have hK : 0 ≤ o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a)) :=
    mul_nonneg (Real.rpow_nonneg ho0.le _)
      (Finset.prod_nonneg fun j hj => Real.rpow_nonneg (hy0 j hj).le _)
  -- at `t = 1` the identity gives the `o₁`-term
  have hF1 : o₁ ^ (β / a) * ∏ j ∈ s, y₁ j ^ (-(b j / a)) =
      (o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a))) *
        ((1 - ξ) ^ (β / a) * ∏ j ∈ s, (1 - ε j) ^ (-(b j / a))) := by
    have h := hMt 1 ⟨zero_le_one, le_rfl⟩
    have e1 : o₀ * (1 - 1 * ξ) = o₁ := by rw [← hoξ 1]; ring
    have e2 : ∀ j ∈ s, y₀ j * (1 - 1 * ε j) = y₁ j := fun j hj => by
      rw [← hyε j hj 1]; ring
    have hp : ∏ j ∈ s, (y₀ j * (1 - 1 * ε j)) ^ (-(b j / a)) =
        ∏ j ∈ s, y₁ j ^ (-(b j / a)) :=
      Finset.prod_congr rfl fun j hj => by rw [e2 j hj]
    rw [e1, hp] at h
    simpa only [one_mul] using h
  have hFconv := hconv.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (sub_nonneg.2 hr₁) hr₀
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_mul, sub_zero, Real.one_rpow,
    one_mul, Finset.prod_const_one] at hFconv
  have hKF : (o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a))) *
      ((1 - r * ξ) ^ (β / a) * ∏ j ∈ s, (1 - r * ε j) ^ (-(b j / a))) ≤
      (1 - r) * x₀ + r * x₁ := by
    calc _ ≤ (o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a))) *
          ((1 - r) + r * ((1 - ξ) ^ (β / a) * ∏ j ∈ s, (1 - ε j) ^ (-(b j / a)))) :=
          mul_le_mul_of_nonneg_left hFconv hK
      _ = (1 - r) * (o₀ ^ (β / a) * ∏ j ∈ s, y₀ j ^ (-(b j / a))) +
          r * (o₁ ^ (β / a) * ∏ j ∈ s, y₁ j ^ (-(b j / a))) := by rw [hF1]; ring
      _ ≤ (1 - r) * x₀ + r * x₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hK0 h1r) (mul_le_mul_of_nonneg_left hK1 hr₀)
  have hyprod : ∏ j ∈ s, ((1 - r) * y₀ j + r * y₁ j) ^ b j =
      ∏ j ∈ s, (y₀ j * (1 - r * ε j)) ^ b j :=
    Finset.prod_congr rfl fun j hj => by rw [hyε j hj r]
  rw [hoξ r, hyprod]
  exact le_mul_prod_of_rpow_div_mul_prod_le s ha (mul_nonneg ho0.le (hξt r ⟨hr₀, hr₁⟩).le)
    (fun j hj => mul_pos (hy0 j hj) (hεt r ⟨hr₀, hr₁⟩ j hj))
    (by rw [hMt r ⟨hr₀, hr₁⟩]; exact hKF)

/-- **The scalar step of the lift.** Let the quantities `o`, `x` (the root) and `yⱼ` (the other
terminals) be affine in `r`, decreasing, with `o ≤ x`, `o ≤ yⱼ`, and let the relative losses
satisfy `∑ⱼ (y₀ⱼ - y₁ⱼ) / y₀ⱼ ≤ (o₀ - o₁) / o₀`. If `o ^ β ≤ x ^ a ∏ⱼ yⱼ ^ bⱼ` at `r = 0` and
`r = 1`, it holds for every `r ∈ [0, 1]`. -/
theorem rpow_le_prod_rpow_of_affine {a β : ℝ} {b : ι → ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hb : ∀ j ∈ s, 0 ≤ b j) (hbβ : ∀ j ∈ s, b j < β)
    (hQ : ∀ (X : ℝ) (E : ι → ℝ), (∀ j ∈ s, 0 ≤ E j) → ∑ j ∈ s, E j ≤ X →
      0 ≤ (β * X - ∑ j ∈ s, b j * E j) ^ 2 - a * β * X ^ 2 + a * ∑ j ∈ s, b j * E j ^ 2)
    {r o₀ o₁ x₀ x₁ : ℝ} {y₀ y₁ d : ι → ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (ho₁ : 0 ≤ o₁) (ho : o₁ ≤ o₀) (hx₁ : o₁ ≤ x₁) (hx : x₁ ≤ x₀)
    (hy₁ : ∀ j ∈ s, o₁ ≤ y₁ j) (hy : ∀ j ∈ s, y₁ j ≤ y₀ j) (hy₀ : ∀ j ∈ s, o₀ ≤ y₀ j)
    (hd : ∀ j ∈ s, (y₀ j - y₁ j) * o₀ ≤ y₀ j * d j) (hds : ∑ j ∈ s, d j ≤ o₀ - o₁)
    (h₀ : o₀ ^ β ≤ x₀ ^ a * ∏ j ∈ s, y₀ j ^ b j) (h₁ : o₁ ^ β ≤ x₁ ^ a * ∏ j ∈ s, y₁ j ^ b j) :
    ((1 - r) * o₀ + r * o₁) ^ β ≤
      ((1 - r) * x₀ + r * x₁) ^ a * ∏ j ∈ s, ((1 - r) * y₀ j + r * y₁ j) ^ b j := by
  have hrhs : 0 ≤ ((1 - r) * x₀ + r * x₁) ^ a * ∏ j ∈ s, ((1 - r) * y₀ j + r * y₁ j) ^ b j :=
    mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (prod_nonneg fun j hj =>
      Real.rpow_nonneg (by nlinarith [hy₁ j hj, hy j hj]) _)
  rcases ho₁.eq_or_lt with h | h
  · subst h
    rcases (ho₁.trans ho).eq_or_lt with h' | h'
    · rw [← h', mul_zero, mul_zero, add_zero, Real.zero_rpow hβ.ne']
      exact hrhs
    obtain ⟨hab, habj⟩ := add_le_of_liftForm s hβ hbβ hQ
    rw [mul_zero, add_zero]
    exact lift_step_of_eq_zero s ha hβ hb hab habj hr₀ hr₁ h' (hx₁.trans hx) hx₁ hy hy₀ hd
      (by simpa using hds) h₀
  · exact lift_step_of_pos s ha hQ hr₀ hr₁ h ho hx₁ hx hy₁ hy hy₀ hd hds h₀ h₁

end Scalar

end Percolation
