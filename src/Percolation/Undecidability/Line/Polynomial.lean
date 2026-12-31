/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Ring.GeomSum
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Undecidability.Codes
public import Percolation.Undecidability.Syntax.Rounding

/-!
# The polynomial of an equation, for the line

On the line two sites at the distance `g` are connected with probability `p ^ g`. If a polynomial
may contain the bias `p` itself, then it can compute
`[g] = (1 - p ^ g) / (1 - p) = ∑_{k < g} p ^ k`, which tends to `g` as `p → 1`. So an equation
`M(z) = 0` in the unknowns `0, …, b - 1` becomes an inequality between the bias `p` and the
connection probabilities `p ^ g i`; the unknown `z i` is represented by `g i + 1`.

With `q = 1 - p` and `dᵢ = 1 - p ^ g i = q [g i]` the polynomial is
`(Λ (q + ∑ dᵢ) ^ (δ + 1))² + (2 q ^ δ M(d₀ / q + 1, …))² - (q ^ δ)²`, where `δ` bounds the degree
of `M` (`Line.polynomial`). The first square says that `q` is tiny compared with the numbers that
are read, the second one that these numbers nearly solve the equation.

* `Line.eval_polynomial`: its value is `q ^ (2 δ) ((Λ q A ^ (δ + 1))² + (2 M([g] + 1))² - 1)` with
  `A = 1 + ∑ [g i]`;
* `Line.eval_eq_zero_of_eval_neg`: if it is negative, then the numbers `g i + 1` solve the equation;
* `Line.exists_forall_eval_polynomial_neg`: if the numbers `g i + 1` solve the equation, then it is
  negative for all biases `p < 1` close to `1`;
* `Line.degree_polynomial_le`: its degree is at most `2 δ + 2`.
-/

@[expose] public section

open Finset Filter
open scoped Topology
open PosetLaws

namespace Percolation.Line

open PosetLaws.PolyList

variable {n : ℕ}

/-! ### The polynomial -/

/-- The polynomial `q = 1 - p`; the variable `0` stands for the bias `p`. -/
def closedPoly (n : ℕ) : PolyList (Fin (n + 1)) :=
  PolyList.const 1 ++ (PolyList.var 0).smul (-1)

/-- The polynomial `dᵢ = 1 - τᵢ`; the variable `i + 1` stands for the probability `τᵢ` that the site
number `i + 1` is connected to the site number `0`. -/
def gapPoly (n i : ℕ) : PolyList (Fin (n + 1)) :=
  PolyList.const 1 ++ (PolyList.var (Fin.ofNat (n + 1) (i + 1))).smul (-1)

/-- The scale test `Λ (q + ∑ dᵢ) ^ (δ + 1)`. -/
def scalePoly (n b δ Λ : ℕ) : PolyList (Fin (n + 1)) :=
  ((closedPoly n ++ (List.range b).flatMap (gapPoly n)).pow (δ + 1)).smul Λ

/-- The equation test `2 q ^ δ M(d₀ / q + 1, …)`, without division. -/
def equationPoly (n δ : ℕ) (M : PolyList ℕ) : PolyList (Fin (n + 1)) :=
  M.flatMap fun m => (((closedPoly n).pow (δ - m.2.length)).mul
    (prod (m.2.map fun i => gapPoly n i ++ closedPoly n))).smul (2 * m.1)

/-- **The polynomial of the equation `M = 0`** in `b` unknowns, for `n + 1` points on the line. -/
def polynomial (n b δ Λ : ℕ) (M : PolyList ℕ) : PolyList (Fin (n + 1)) :=
  (scalePoly n b δ Λ).pow 2 ++ (equationPoly n δ M).pow 2 ++
    (((closedPoly n).pow δ).pow 2).smul (-1)

/-! ### Its values -/

section Eval

variable {b δ Λ : ℕ} {M : PolyList ℕ}

/-- The number `[g] = ∑_{k < g} p ^ k` that is read at the distance `g`. -/
noncomputable def bracket (p : ℝ) (g : ℕ) : ℝ :=
  ∑ k ∈ range g, p ^ k

/-- The size `A = 1 + ∑ [g i]` of the numbers that are read. -/
noncomputable def size (b : ℕ) (p : ℝ) (g : ℕ → ℕ) : ℝ :=
  1 + ∑ i ∈ range b, bracket p (g i)

/-- `q [g] = 1 - p ^ g`. -/
theorem one_sub_mul_bracket (p : ℝ) (g : ℕ) : (1 - p) * bracket p g = 1 - p ^ g :=
  mul_neg_geom_sum p g

/-- The number that is read is nonnegative. -/
theorem bracket_nonneg {p : ℝ} (hp : 0 ≤ p) (g : ℕ) : 0 ≤ bracket p g :=
  sum_nonneg fun k _ => pow_nonneg hp k

/-- **The value of the polynomial of an equation.** Let the variable `0` have the value `p` and the
variable `i + 1` the value `p ^ g i`, for `i < b`. -/
theorem eval_polynomial (hM : M.UsesOnly {i | i < b}) (hδ : M.degree ≤ δ) {p : ℝ}
    {g : ℕ → ℕ} {μ : Fin (n + 1) → ℝ} (hμ₀ : μ 0 = p)
    (hμ : ∀ i < b, μ (Fin.ofNat (n + 1) (i + 1)) = p ^ g i) :
    (polynomial n b δ Λ M).eval μ = (1 - p) ^ (2 * δ) *
      ((Λ * (1 - p) * size b p g ^ (δ + 1)) ^ 2 +
        (2 * M.eval fun i => bracket p (g i) + 1) ^ 2 - 1) := by
  have hq : (closedPoly n).eval μ = 1 - p := by
    simp [closedPoly, hμ₀, sub_eq_add_neg]
  have hd : ∀ i < b, (gapPoly n i).eval μ = (1 - p) * bracket p (g i) := fun i hi => by
    rw [one_sub_mul_bracket, gapPoly, eval_append, eval_const, eval_smul, eval_var, hμ i hi]
    push_cast
    ring
  have hscale : (scalePoly n b δ Λ).eval μ =
      (1 - p) ^ δ * (Λ * (1 - p) * size b p g ^ (δ + 1)) := by
    have h : PolyList.eval (closedPoly n ++ (List.range b).flatMap (gapPoly n)) μ =
        (1 - p) * size b p g := by
      rw [eval_append, eval_flatMap, List.sum_map_range, hq, size, mul_add, mul_one, mul_sum]
      exact congrArg _ (sum_congr rfl fun i hi => hd i (mem_range.1 hi))
    rw [scalePoly, eval_smul, eval_pow, h, mul_pow, pow_succ (1 - p)]
    push_cast
    ring
  have heq : (equationPoly n δ M).eval μ =
      (1 - p) ^ δ * (2 * M.eval fun i => bracket p (g i) + 1) := by
    rw [equationPoly, eval_flatMap, PolyList.eval.eq_1 M, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have h₁ : (m.2.map fun i => (gapPoly n i ++ closedPoly n).eval μ).prod =
        (1 - p) ^ m.2.length * (m.2.map fun i => bracket p (g i) + 1).prod := by
      rw [← List.prod_replicate, ← List.map_const', ← List.prod_map_mul]
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      rw [eval_append, hq, hd i (hM m hm i hi)]
      ring
    have h₂ : (1 - p) ^ δ = (1 - p) ^ (δ - m.2.length) * (1 - p) ^ m.2.length := by
      rw [← pow_add, Nat.sub_add_cancel (degree_le_iff.1 hδ m hm)]
    rw [eval_smul, eval_mul, eval_pow, hq, eval_prod, List.map_map, Function.comp_def, h₁, h₂]
    push_cast
    ring
  rw [polynomial, eval_append, eval_append, eval_pow, eval_pow, eval_smul, eval_pow, eval_pow,
    hscale, heq, hq, mul_comm 2 δ, pow_mul]
  push_cast
  ring

/-- **The numbers that are read are nearly integers.** If `(1 - p) A ≤ 1 / 2`, where `A` is at least
the number `[g]`, then `g - [g]` lies between `0` and `4 A² (1 - p)`. -/
theorem abs_bracket_sub_le {p A : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {g : ℕ} (hA : bracket p g ≤ A)
    (h : (1 - p) * A ≤ 1 / 2) : |bracket p g - g| ≤ 4 * A ^ 2 * (1 - p) := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp₁
  -- all terms are at least `1 / 2`
  have h₁ : 1 / 2 ≤ p ^ g := by
    have := (mul_le_mul_of_nonneg_left hA hq).trans h
    rw [one_sub_mul_bracket] at this
    linarith
  have h₂ : (g : ℝ) ≤ 2 * A := by
    have : (g : ℝ) * (1 / 2) ≤ bracket p g := by
      rw [← nsmul_eq_mul, ← card_range g, ← sum_const, card_range]
      exact sum_le_sum fun k hk =>
        h₁.trans (pow_le_pow_of_le_one hp₀ hp₁ (mem_range.1 hk).le)
    linarith
  have h₃ : (g : ℝ) - bracket p g = ∑ k ∈ range g, (1 - p ^ k) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, bracket]
  have h₄ : (g : ℝ) - bracket p g ≤ g * (g * (1 - p)) := by
    rw [h₃, ← nsmul_eq_mul]
    refine (sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [card_range])
    have h₅ := one_add_mul_le_pow (by linarith : -2 ≤ p - 1) k
    have h₆ : (k : ℝ) * (1 - p) ≤ g * (1 - p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.1 hk).le) hq
    rw [add_sub_cancel] at h₅
    linarith
  have h₇ : 0 ≤ (g : ℝ) - bracket p g := by
    rw [h₃]
    exact sum_nonneg fun k _ => sub_nonneg.2 (pow_le_one₀ hp₀ hp₁)
  rw [abs_sub_comm, abs_of_nonneg h₇]
  calc _ ≤ _ := h₄
    _ = (g : ℝ) ^ 2 * (1 - p) := by ring
    _ ≤ (2 * A) ^ 2 * (1 - p) := by gcongr
    _ = _ := by ring

/-- **A violation gives a zero.** Let `Λ = 2 ^ (δ + 2) δ N`, where `N ≥ 1` is at least the sum of
the absolute values of the coefficients. If the polynomial is negative, then the numbers `g i + 1`
solve the equation. -/
theorem eval_eq_zero_of_eval_neg {N : ℕ} (hM : M.UsesOnly {i | i < b}) (hδ₁ : 1 ≤ δ)
    (hδ : M.degree ≤ δ) (hN₁ : 1 ≤ N) (hN : M.coeffSum ≤ N) (hΛ : Λ = 2 ^ (δ + 2) * δ * N) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {g : ℕ → ℕ} {μ : Fin (n + 1) → ℝ} (hμ₀ : μ 0 = p)
    (hμ : ∀ i < b, μ (Fin.ofNat (n + 1) (i + 1)) = p ^ g i)
    (h : (polynomial n b δ Λ M).eval μ < 0) : M.eval (fun i => ((g i + 1 : ℕ) : ℝ)) = 0 := by
  have hq : 0 ≤ 1 - p := sub_nonneg.2 hp₁
  rw [eval_polynomial hM hδ hμ₀ hμ] at h
  have h₁ := neg_of_mul_neg_right h (pow_nonneg hq _)
  set A := size b p g with hA
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (sum_nonneg fun i _ => bracket_nonneg hp₀ _)
  have hgA : ∀ i < b, bracket p (g i) + 1 ≤ A := fun i hi => by
    rw [hA, size, add_comm]
    exact add_le_add_right (single_le_sum (f := fun i => bracket p (g i))
      (fun i _ => bracket_nonneg hp₀ _) (mem_range.2 hi)) 1
  -- the two tests are passed
  have hscale : Λ * (1 - p) * A ^ (δ + 1) < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    linarith [sq_nonneg (2 * M.eval fun i => bracket p (g i) + 1)]
  have heq : |M.eval fun i => bracket p (g i) + 1| < 1 / 2 := by
    have h₂ : (2 * M.eval fun i => bracket p (g i) + 1) ^ 2 < 1 := by
      linarith [sq_nonneg (Λ * (1 - p) * A ^ (δ + 1))]
    have h₃ := (sq_lt_one_iff_abs_lt_one _).1 h₂
    rw [abs_mul, abs_two] at h₃
    linarith
  have hΛ' : (Λ : ℝ) = 2 ^ (δ + 2) * δ * N := by exact_mod_cast hΛ
  have hsmall : 2 * δ * N * (A + 1) ^ (δ - 1) * (4 * A ^ 2 * (1 - p)) ≤ 1 := by
    refine le_trans ?_ hscale.le
    calc 2 * δ * N * (A + 1) ^ (δ - 1) * (4 * A ^ 2 * (1 - p))
        ≤ 2 * δ * N * (2 * A) ^ (δ - 1) * (4 * A ^ 2 * (1 - p)) := by gcongr; linarith
      _ = _ := by
        obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le' hδ₁
        rw [hΛ', Nat.add_sub_cancel, mul_pow]
        ring
  have hqA : (1 - p) * A ≤ 1 / 2 := by
    have h₂ : (2 : ℝ) ≤ Λ := by
      have h₃ : 2 ≤ Λ := by
        rw [hΛ, pow_succ', mul_assoc, mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast h₃
    have h₃ : A ≤ A ^ (δ + 1) := le_self_pow₀ hA₁ (Nat.succ_ne_zero _)
    have h₄ : 2 * ((1 - p) * A) ≤ Λ * (1 - p) * A ^ (δ + 1) := by
      rw [← mul_assoc]
      gcongr
    linarith
  refine (hM.eval_natCast_eq_zero (k := fun i => g i + 1) hδ₁ hδ hN₁ hN hA₁
    (fun i _ => add_nonneg (bracket_nonneg hp₀ _) zero_le_one) hgA (fun i hi => ?_) hsmall heq).1
  rw [Nat.cast_succ, add_sub_add_right_eq_sub]
  exact abs_bracket_sub_le hp₀ hp₁ (by linarith [hgA i hi]) hqA

/-- **A zero gives violations.** If the numbers `g i + 1` solve the equation, then the polynomial is
negative for all biases `p < 1` that are close enough to `1`. -/
theorem exists_forall_eval_polynomial_neg (Λ : ℕ) (hM : M.UsesOnly {i | i < b})
    (hδ : M.degree ≤ δ) {g : ℕ → ℕ} (h₀ : M.eval (fun i => ((g i + 1 : ℕ) : ℝ)) = 0) :
    ∃ p₀ < (1 : ℝ), ∀ (p : ℝ) (μ : Fin (n + 1) → ℝ), p₀ < p → p < 1 → μ 0 = p →
      (∀ i < b, μ (Fin.ofNat (n + 1) (i + 1)) = p ^ g i) →
        (polynomial n b δ Λ M).eval μ < 0 := by
  let F : ℝ → ℝ := fun p => (Λ * (1 - p) * size b p g ^ (δ + 1)) ^ 2 +
    (2 * M.eval fun i => bracket p (g i) + 1) ^ 2 - 1
  have hbr : ∀ i, Continuous fun p : ℝ => bracket p (g i) := fun i => by
    unfold bracket
    fun_prop
  have hF : Continuous F := by
    have h₁ : Continuous fun p : ℝ => size b p g :=
      continuous_const.add (continuous_finsetSum _ fun i _ => hbr i)
    have h₂ : Continuous fun p : ℝ => M.eval fun i => bracket p (g i) + 1 :=
      (PolyList.continuous_eval M).comp
        (continuous_pi fun i => (hbr i).add continuous_const)
    fun_prop
  have hF₁ : F 1 < 0 := by
    have : (fun i => bracket 1 (g i) + 1) = fun i => ((g i + 1 : ℕ) : ℝ) := by
      funext i
      simp [bracket]
    simp only [F, this, h₀]
    norm_num
  obtain ⟨p₀, hp₀, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (1 : ℝ))).1
    (mem_nhdsWithin_of_mem_nhds (hF.continuousAt.eventually_lt_const hF₁))
  refine ⟨p₀, hp₀, fun p μ hp hp₁ hμ₀ hμ => ?_⟩
  rw [eval_polynomial hM hδ hμ₀ hμ]
  exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 hp₁) _) (h ⟨hp, hp₁⟩)

end Eval

/-! ### Degree and computability -/

/-- **The degree** of the polynomial of an equation of degree at most `δ` is at most `2 δ + 2`. -/
theorem degree_polynomial_le {b δ : ℕ} {M : PolyList ℕ} (Λ : ℕ) (hδ : M.degree ≤ δ) :
    (polynomial n b δ Λ M).degree ≤ 2 * δ + 2 := by
  have hq : (closedPoly n).degree ≤ 1 := by simp [closedPoly]
  have hd : ∀ i, (gapPoly n i).degree ≤ 1 := fun i => by simp [gapPoly]
  have hscale : (scalePoly n b δ Λ).degree ≤ δ + 1 := by
    rw [scalePoly, degree_smul]
    refine (degree_pow_le _ _).trans ((Nat.mul_le_mul_left _ ?_).trans_eq (mul_one _))
    rw [degree_append]
    exact max_le hq (degree_flatMap_le fun i _ => hd i)
  have heq : (equationPoly n δ M).degree ≤ δ + 1 := by
    refine degree_flatMap_le fun m hm => ?_
    have h₁ : (prod (m.2.map fun i => gapPoly n i ++ closedPoly n)).degree ≤ m.2.length := by
      refine (degree_prod_le _).trans ((List.sum_le_length_nsmul _ 1 fun k hk => ?_).trans_eq
        (by simp))
      simp only [List.map_map, List.mem_map] at hk
      obtain ⟨i, -, rfl⟩ := hk
      rw [Function.comp_apply, degree_append]
      exact max_le (hd i) hq
    have h₂ : m.2.length ≤ δ := degree_le_iff.1 hδ m hm
    rw [degree_smul]
    calc _ ≤ (δ - m.2.length) * 1 + m.2.length := (degree_mul_le _ _).trans
          (add_le_add ((degree_pow_le _ _).trans (Nat.mul_le_mul_left _ hq)) h₁)
      _ ≤ _ := by omega
  have hsignal : ((closedPoly n).pow δ).degree ≤ δ + 1 :=
    (degree_pow_le _ _).trans ((Nat.mul_le_mul_left _ hq).trans (by omega))
  have key : ∀ N : PolyList (Fin (n + 1)), N.degree ≤ δ + 1 → (N.pow 2).degree ≤ 2 * δ + 2 :=
    fun N hN => (degree_pow_le _ _).trans (Nat.mul_le_mul_left 2 hN)
  rw [polynomial, degree_append, degree_append, degree_smul]
  exact max_le (max_le (key _ hscale) (key _ heq)) (key _ hsignal)

end Percolation.Line
