/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.PoissonCounts
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The insertion identity for independent counts

Inserting one atom expresses the first moment of a weighted count. Differentiation
of the count expectation gives the corresponding add-one formula.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

/-- Splitting the Poisson weight at the edge `e`: the factor of `e` times the product over the
other edges, which does not see the count on `e`. -/
private theorem poissonWeight_update_eq [DecidableEq E] (v : ℝ) (r : E → ℝ) (k : E → ℕ) (e : E)
    (n : ℕ) : poissonWeight v r (Function.update k e n) =
      (Real.exp (-(v * r e)) * (v * r e) ^ n / (n.factorial : ℝ)) *
        ∏ x ∈ Finset.univ.erase e,
          Real.exp (-(v * r x)) * (v * r x) ^ (k x) / ((k x).factorial : ℝ) := by
  unfold poissonWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- Raising the count on `e` by one multiplies the weight by `v * r e / (k e + 1)`. -/
theorem poissonWeight_update_succ_mul [DecidableEq E] (v : ℝ) (r : E → ℝ) (k : E → ℕ)
    (e : E) :
    poissonWeight v r (Function.update k e (k e + 1)) * ((k e : ℝ) + 1) =
      v * r e * poissonWeight v r k := by
  have h := poissonWeight_update_eq v r k e (k e)
  rw [Function.update_eq_self] at h
  rw [poissonWeight_update_eq v r k e (k e + 1), h]
  have hw : Real.exp (-(v * r e)) * (v * r e) ^ (k e + 1) / ((k e + 1).factorial : ℝ) *
      ((k e : ℝ) + 1) =
      v * r e * (Real.exp (-(v * r e)) * (v * r e) ^ (k e) / ((k e).factorial : ℝ)) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  linear_combination (∏ x ∈ Finset.univ.erase e,
    Real.exp (-(v * r x)) * (v * r x) ^ (k x) / ((k x).factorial : ℝ)) * hw

/-- Palm identity on one edge: `E_v[k_e g(k)] = v r_e E_v[g(k + δ_e)]`. -/
private theorem poissonExp_palm_single [DecidableEq E] (v : ℝ) (r : E → ℝ) (e : E)
    (g : (E → ℕ) → ℝ) :
    poissonExp v r (fun k => (k e : ℝ) * g k) =
      v * r e * poissonExp v r fun k => g (Function.update k e (k e + 1)) := by
  unfold poissonExp
  have hinj : Function.Injective fun k : E → ℕ => Function.update k e (k e + 1) := by
    intro a b hab
    funext x
    by_cases hx : x = e
    · subst hx
      have h1 := congrFun hab x
      simp only [Function.update_self] at h1
      omega
    · have h1 := congrFun hab x
      simp only [Function.update_of_ne hx] at h1
      exact h1
  have hsupp : Function.support (fun k => poissonWeight v r k * ((k e : ℝ) * g k)) ⊆
      Set.range fun k : E → ℕ => Function.update k e (k e + 1) := by
    intro k hk
    rw [Function.mem_support] at hk
    have hke : k e ≠ 0 := by
      intro h0
      apply hk
      simp [h0]
    refine ⟨Function.update k e (k e - 1), ?_⟩
    have h1 : k e - 1 + 1 = k e := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hke)
    simp only [Function.update_self, Function.update_idem, h1, Function.update_eq_self]
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h := poissonWeight_update_succ_mul v r k e
  simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
  linear_combination g (Function.update k e (k e + 1)) * h

/-- Multiplying a polynomial-growth function by the count `k e` keeps polynomial growth. -/
theorem polyGrowth_natCast_mul (e : E) {g : (E → ℕ) → ℝ} (hg : PolyGrowth g) :
    PolyGrowth fun k => (k e : ℝ) * g k := by
  obtain ⟨C, d, hC, hb⟩ := hg
  refine ⟨C, d + 1, hC, fun k => ?_⟩
  have hS : (0 : ℝ) ≤ ∑ x, (k x : ℝ) := Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
  have hke : (k e : ℝ) ≤ ∑ x, (k x : ℝ) :=
    Finset.single_le_sum (f := fun x => (k x : ℝ)) (fun x _ => Nat.cast_nonneg _)
      (Finset.mem_univ e)
  have h1 : (0 : ℝ) ≤ 1 + ∑ x, (k x : ℝ) := by linarith
  rw [abs_mul, Nat.abs_cast, pow_succ]
  calc (k e : ℝ) * |g k| ≤ (1 + ∑ x, (k x : ℝ)) * (C * (1 + ∑ x, (k x : ℝ)) ^ d) :=
        mul_le_mul (by linarith) (hb k) (abs_nonneg _) h1
    _ = C * ((1 + ∑ x, (k x : ℝ)) ^ d * (1 + ∑ x, (k x : ℝ))) := by ring

/-- Raising the count on one edge keeps polynomial growth (the total count grows by one). -/
theorem polyGrowth_update_succ [DecidableEq E] (e : E) {g : (E → ℕ) → ℝ}
    (hg : PolyGrowth g) : PolyGrowth fun k => g (Function.update k e (k e + 1)) := by
  obtain ⟨C, d, hC, hb⟩ := hg
  refine ⟨C * 2 ^ d, d, mul_nonneg hC (by positivity), fun k => ?_⟩
  have hsum : ∑ x, ((Function.update k e (k e + 1) x : ℕ) : ℝ) = ∑ x, (k x : ℝ) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e),
      ← Finset.add_sum_erase _ (fun x => (k x : ℝ)) (Finset.mem_univ e)]
    have h2 : ∑ x ∈ Finset.univ.erase e, ((Function.update k e (k e + 1) x : ℕ) : ℝ) =
        ∑ x ∈ Finset.univ.erase e, (k x : ℝ) :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [h2, Function.update_self]
    push_cast
    ring
  have hS : (0 : ℝ) ≤ ∑ x, (k x : ℝ) := Finset.sum_nonneg fun x _ => Nat.cast_nonneg _
  have h1 := hb (Function.update k e (k e + 1))
  rw [hsum] at h1
  have h2 : (1 + (∑ x, (k x : ℝ) + 1)) ≤ 2 * (1 + ∑ x, (k x : ℝ)) := by linarith
  calc |g (Function.update k e (k e + 1))| ≤ C * (1 + (∑ x, (k x : ℝ) + 1)) ^ d := h1
    _ ≤ C * (2 * (1 + ∑ x, (k x : ℝ))) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h2 d) hC
    _ = C * 2 ^ d * (1 + ∑ x, (k x : ℝ)) ^ d := by rw [mul_pow]; ring

/-- **Palm / seeded-atom identity**: `E_v[∑ e, k e * g e k] = v * ∑ e, r e * E_v[g e (k + δ_e)]`. -/
theorem poissonExp_palm [DecidableEq E] {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {g : E → (E → ℕ) → ℝ} (hg : ∀ e, PolyGrowth (g e)) :
    poissonExp v r (fun k => ∑ e, (k e : ℝ) * g e k) =
      v * ∑ e, r e * poissonExp v r fun k => g e (Function.update k e (k e + 1)) := by
  rw [poissonExp_finset_sum Finset.univ hv hr (f := fun e k => (k e : ℝ) * g e k)
    (fun e _ => polyGrowth_natCast_mul e (hg e)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [poissonExp_palm_single v r e (g e)]
  ring

/-- The Poisson weight factors as `exp (-(u R)) * u ^ N * C`, with `R = ∑ r`, `N = ∑ k` and the
`u`-free constant `C = ∏ r ^ k / k!`. -/
private theorem poissonWeight_eq_exp_mul_pow (r : E → ℝ) (k : E → ℕ) (u : ℝ) :
    poissonWeight u r k = Real.exp (-(u * ∑ e, r e)) * u ^ (∑ e, k e) *
      ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ)) := by
  have hexp : Real.exp (-(u * ∑ e, r e)) = ∏ e, Real.exp (-(u * r e)) := by
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  unfold poissonWeight
  rw [hexp, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  ring

/-- `u ^ N * (N / u) = N * u ^ (N - 1)` for `u ≠ 0`. -/
private theorem pow_mul_div_eq_natCast (u : ℝ) (hu : u ≠ 0) (N : ℕ) :
    u ^ N * ((N : ℝ) / u) = (N : ℝ) * u ^ (N - 1) := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- The derivative in `u > 0` of a single Poisson weight. -/
private theorem hasDerivAt_poissonWeight (r : E → ℝ) (k : E → ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => poissonWeight u r k)
      (poissonWeight u r k * ((∑ e, (k e : ℝ)) / u - ∑ e, r e)) u := by
  have hfun : (fun u => poissonWeight u r k) = fun u => Real.exp (-(u * ∑ e, r e)) *
      u ^ (∑ e, k e) * ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ)) :=
    funext fun u => poissonWeight_eq_exp_mul_pow r k u
  have hd := ((((hasDerivAt_id' u).mul_const (∑ e, r e)).neg).exp.mul
    (hasDerivAt_pow (∑ e, k e) u)).mul_const (∏ e, (r e ^ (k e) / ((k e).factorial : ℝ)))
  have key := pow_mul_div_eq_natCast u hu.ne' (∑ e, k e)
  push_cast at key
  rw [hfun]
  convert hd using 1
  rw [poissonWeight_eq_exp_mul_pow r k u]
  push_cast
  linear_combination (Real.exp (-(u * ∑ e, r e)) *
    ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ))) * key

/-- Comparison of Poisson weights at levels `0 ≤ u ≤ 2v`. -/
private theorem poissonWeight_le_exp_mul (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (k : E → ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ 2 * v) :
    poissonWeight u r k ≤ Real.exp (2 * v * ∑ e, r e) * poissonWeight (2 * v) r k := by
  have hR : 0 ≤ ∑ e, r e := Finset.sum_nonneg fun e _ => hr e
  have hC : 0 ≤ ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ)) :=
    Finset.prod_nonneg fun e _ => div_nonneg (pow_nonneg (hr e) _) (Nat.cast_nonneg _)
  have hE : Real.exp (2 * v * ∑ e, r e) * Real.exp (-((2 * v) * ∑ e, r e)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [poissonWeight_eq_exp_mul_pow r k u, poissonWeight_eq_exp_mul_pow r k (2 * v)]
  have h1 : Real.exp (-(u * ∑ e, r e)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hR))
  have h2 : u ^ (∑ e, k e) ≤ (2 * v) ^ (∑ e, k e) := pow_le_pow_left₀ hu huv _
  calc Real.exp (-(u * ∑ e, r e)) * u ^ (∑ e, k e) * ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ))
      ≤ 1 * (2 * v) ^ (∑ e, k e) * ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hC
        exact mul_le_mul h1 h2 (pow_nonneg hu _) zero_le_one
    _ = Real.exp (2 * v * ∑ e, r e) * (Real.exp (-((2 * v) * ∑ e, r e)) * (2 * v) ^ (∑ e, k e) *
          ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ))) := by
        linear_combination (-((2 * v) ^ (∑ e, k e) *
          ∏ e, (r e ^ (k e) / ((k e).factorial : ℝ)))) * hE

/-- Polynomial growth of `(1 + ∑ e, k e) ^ m`. -/
theorem polyGrowth_one_add_sum_pow (m : ℕ) :
    PolyGrowth fun k : E → ℕ => (1 + ∑ e, (k e : ℝ)) ^ m :=
  ⟨1, m, zero_le_one, fun k => by
    rw [one_mul]
    exact le_of_eq (abs_of_nonneg (pow_nonneg (by positivity) m))⟩

/-- The atom-insertion derivative of `E_v[f]` in its Palm form: the value appearing in
`hasDerivAt_poissonExp`. -/
theorem poissonExp_deriv_value [DecidableEq E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) {v : ℝ} (hv : 0 < v) :
    ∑' n : E → ℕ, poissonWeight v r n * ((∑ e, (n e : ℝ)) / v - ∑ e, r e) * f n =
      ∑ e, r e * poissonExp v r fun k => f (Function.update k e (k e + 1)) - f k := by
  have hv0 : 0 ≤ v := hv.le
  have hS : PolyGrowth fun k : E → ℕ => ∑ e, (k e : ℝ) * f k :=
    PolyGrowth.finset_sum Finset.univ fun e _ => polyGrowth_natCast_mul e hf
  have hsplit : (fun k : E → ℕ => ((∑ e, (k e : ℝ)) / v - ∑ e, r e) * f k) =
      fun k => (1 / v) * (∑ e, (k e : ℝ) * f k) + (-∑ e, r e) * f k := by
    funext k
    rw [← Finset.sum_mul]
    ring
  have hLHS : ∑' n : E → ℕ, poissonWeight v r n * ((∑ e, (n e : ℝ)) / v - ∑ e, r e) * f n =
      poissonExp v r (fun k => (1 / v) * (∑ e, (k e : ℝ) * f k) + (-∑ e, r e) * f k) := by
    rw [← hsplit]
    unfold poissonExp
    exact tsum_congr fun n => by ring
  have hpalm : poissonExp v r (fun k => ∑ e, (k e : ℝ) * f k) =
      v * ∑ e, r e * poissonExp v r fun k => f (Function.update k e (k e + 1)) :=
    poissonExp_palm hv0 hr (fun _ => hf)
  have hsub : ∀ e : E, poissonExp v r (fun k => f (Function.update k e (k e + 1)) - f k) =
      poissonExp v r (fun k => f (Function.update k e (k e + 1))) - poissonExp v r f := by
    intro e
    have hfun : (fun k => f (Function.update k e (k e + 1)) - f k) =
        fun k => f (Function.update k e (k e + 1)) + (-1) * f k := by
      funext k
      ring
    rw [hfun, poissonExp_add hv0 hr (polyGrowth_update_succ e hf) (hf.const_mul (-1)),
      poissonExp_const_mul]
    ring
  rw [hLHS, poissonExp_add hv0 hr (hS.const_mul (1 / v)) (hf.const_mul (-∑ e, r e)),
    poissonExp_const_mul, poissonExp_const_mul, hpalm]
  simp only [hsub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [← mul_assoc, one_div_mul_cancel hv.ne', one_mul]
  ring

/-- **Atom-insertion derivative**: for polynomial-growth `f`,
`∂_v E_v[f] = ∑ e, r e * E_v[f(k + δ_e) - f(k)]`. -/
theorem hasDerivAt_poissonExp [DecidableEq E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => poissonExp u r f)
      (∑ e, r e * poissonExp v r fun k => f (Function.update k e (k e + 1)) - f k) v := by
  have hf0 := hf
  obtain ⟨C, d, hC, hfb⟩ := hf
  have hR : 0 ≤ ∑ e, r e := Finset.sum_nonneg fun e _ => hr e
  have hc0 : 0 ≤ 2 / v + ∑ e, r e := by positivity
  have hu : Summable fun n : E → ℕ =>
      (C * (2 / v + ∑ e, r e) * Real.exp (2 * v * ∑ e, r e)) *
        (poissonWeight (2 * v) r n * (1 + ∑ e, (n e : ℝ)) ^ (d + 1)) :=
    (summable_poissonWeight_mul_of_polyGrowth (by linarith : (0 : ℝ) ≤ 2 * v) hr
      (polyGrowth_one_add_sum_pow (d + 1))).mul_left _
  have hdom : ∀ (n : E → ℕ) (y : ℝ), y ∈ Set.Ioo (v / 2) (2 * v) →
      ‖poissonWeight y r n * ((∑ e, (n e : ℝ)) / y - ∑ e, r e) * f n‖ ≤
        (C * (2 / v + ∑ e, r e) * Real.exp (2 * v * ∑ e, r e)) *
          (poissonWeight (2 * v) r n * (1 + ∑ e, (n e : ℝ)) ^ (d + 1)) := by
    intro n y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy0 : 0 < y := by linarith
    have hN : 0 ≤ ∑ e, (n e : ℝ) := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
    have hN1 : 0 ≤ 1 + ∑ e, (n e : ℝ) := by linarith
    have hPy : 0 ≤ poissonWeight y r n := poissonWeight_nonneg hy0.le hr n
    have hP2 : 0 ≤ poissonWeight (2 * v) r n := poissonWeight_nonneg (by linarith) hr n
    have hPle := poissonWeight_le_exp_mul r hr n hy0.le hy2.le
    have hinv : y⁻¹ ≤ 2 / v := by
      rw [inv_eq_one_div, div_le_div_iff₀ hy0 hv]
      linarith
    have hNy : (∑ e, (n e : ℝ)) / y ≤ (2 / v) * ∑ e, (n e : ℝ) := by
      rw [div_eq_mul_inv, mul_comm (2 / v)]
      exact mul_le_mul_of_nonneg_left hinv hN
    have habs : |(∑ e, (n e : ℝ)) / y - ∑ e, r e| ≤ (2 / v + ∑ e, r e) * (1 + ∑ e, (n e : ℝ)) := by
      rw [abs_le]
      have hdiv : 0 ≤ (∑ e, (n e : ℝ)) / y := div_nonneg hN hy0.le
      have hc : (2 / v) * ∑ e, (n e : ℝ) + ∑ e, r e ≤
          (2 / v + ∑ e, r e) * (1 + ∑ e, (n e : ℝ)) := by
        nlinarith [mul_nonneg hR hN, (by positivity : (0 : ℝ) ≤ 2 / v)]
      constructor <;> linarith
    have hE2 : 0 ≤ Real.exp (2 * v * ∑ e, r e) * poissonWeight (2 * v) r n :=
      mul_nonneg (Real.exp_pos _).le hP2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hPy]
    have hfb' : |f n| ≤ C * (1 + ∑ e, (n e : ℝ)) ^ d := hfb n
    have hmid : poissonWeight y r n * |(∑ e, (n e : ℝ)) / y - ∑ e, r e| ≤
        (Real.exp (2 * v * ∑ e, r e) * poissonWeight (2 * v) r n) *
          ((2 / v + ∑ e, r e) * (1 + ∑ e, (n e : ℝ))) :=
      mul_le_mul hPle habs (abs_nonneg _) hE2
    calc poissonWeight y r n * |(∑ e, (n e : ℝ)) / y - ∑ e, r e| * |f n|
        ≤ (Real.exp (2 * v * ∑ e, r e) * poissonWeight (2 * v) r n) *
            ((2 / v + ∑ e, r e) * (1 + ∑ e, (n e : ℝ))) * (C * (1 + ∑ e, (n e : ℝ)) ^ d) :=
          mul_le_mul hmid hfb' (abs_nonneg _) (mul_nonneg hE2 (mul_nonneg hc0 hN1))
      _ = (C * (2 / v + ∑ e, r e) * Real.exp (2 * v * ∑ e, r e)) *
            (poissonWeight (2 * v) r n * (1 + ∑ e, (n e : ℝ)) ^ (d + 1)) := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n y => poissonWeight y r n * f n)
    (g' := fun n y => poissonWeight y r n * ((∑ e, (n e : ℝ)) / y - ∑ e, r e) * f n)
    (t := Set.Ioo (v / 2) (2 * v)) (y₀ := v) (y := v) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y hy => (hasDerivAt_poissonWeight r n (by linarith [hy.1])).mul_const (f n))
    (fun n y hy => hdom n y hy)
    ⟨by linarith, by linarith⟩
    (summable_poissonWeight_mul_of_polyGrowth hv.le hr hf0)
    ⟨by linarith, by linarith⟩
  rw [← poissonExp_deriv_value hr hf0 hv]
  exact hd

end ProbabilityTheory
