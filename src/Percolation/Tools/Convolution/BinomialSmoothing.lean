/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Field

/-!
# Powers of an average of two commuting contractions are smooth

Outline: `GUIDE.md` §1.16.

Let `x` be an element of norm at most `1` of a normed ring. The binomial theorem and the
unimodality of the binomial coefficients give `‖(1 - x) (1 + x) ^ N‖ ≤ 2 (N choose N / 2)`,
which is of order `2 ^ N / √N`. If `T = c w (1 + x) + r` with commuting `x`, `w`, `r`,
where `‖w‖ ≤ 1` and `‖r‖ ≤ 1 - 2 c`, then a power `T ^ m` contains the factor `1 + x`
about `2 c m` times, and

`‖(1 - x) T ^ m‖ ≤ √(2 / (c (m + 1)))`.

For a random walk whose step takes the two values `u` and `u + e` with probability at least `c`
each, this says that the law of the walk at the time `m` changes by `O(1 / √(c m))` in total
variation when it is translated by `e`.

* `Nat.choose_half_sq_mul_le`: `(N choose N / 2) ^ 2 (N + 1) ≤ 4 ^ N`.
* `norm_one_sub_mul_one_add_pow_le`: the bound for `(1 - x) (1 + x) ^ N`.
* `norm_one_sub_mul_pow_le`: the bound for `(1 - x) T ^ m`.
-/

@[expose] public section

open Finset

/-- Even case of `Nat.choose_half_sq_mul_le`: `centralBinom m ^ 2 * (2 m + 1) ≤ 16 ^ m`. -/
private theorem centralBinom_sq_mul_le (m : ℕ) :
    Nat.centralBinom m ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h2 : ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 =
        (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by rw [h]
    have key : (m + 1) ^ 2 * (Nat.centralBinom (m + 1) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * (Nat.centralBinom (m + 1) ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3) := by rw [h2]
        _ = 4 * ((2 * m + 1) * (2 * m + 3)) * (Nat.centralBinom m ^ 2 * (2 * m + 1)) := by ring
        _ ≤ 4 * ((2 * m + 1) * (2 * m + 3)) * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- The middle binomial coefficient is at most `2 ^ N / √(N + 1)`. -/
theorem Nat.choose_half_sq_mul_le (N : ℕ) : N.choose (N / 2) ^ 2 * (N + 1) ≤ 4 ^ N := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · have hm : 2 * m / 2 = m := by omega
    have h16 : (4 : ℕ) ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
    rw [hm, h16, ← Nat.centralBinom_eq_two_mul_choose]
    exact centralBinom_sq_mul_le m
  · have hm : (2 * m + 1) / 2 = m := by omega
    have hc : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have ev := centralBinom_sq_mul_le (m + 1)
    rw [hc, show (2 * (2 * m + 1).choose m) ^ 2 = 4 * (2 * m + 1).choose m ^ 2 by ring,
      pow_succ] at ev
    have h16 : (4 : ℕ) ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [hm, h16]
    nlinarith [ev, Nat.zero_le ((2 * m + 1).choose m ^ 2), pow_succ 16 m]

/-- The mean of `1 / (N + 1)` for a binomial variable `N`:
`∑ (m choose N) a ^ N b ^ (m - N) / (N + 1) ≤ (a + b) ^ (m + 1) / (a (m + 1))`. -/
theorem sum_choose_mul_div_succ_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    ∑ N ∈ range (m + 1), (a ^ N * b ^ (m - N) * m.choose N) * (1 / (N + 1 : ℝ)) ≤
      (a + b) ^ (m + 1) / (a * (m + 1)) := by
  have term : ∀ N ∈ range (m + 1), (a ^ N * b ^ (m - N) * m.choose N) * (1 / (N + 1 : ℝ)) =
      a ^ (N + 1) * b ^ (m - N) * ((m + 1).choose (N + 1) : ℝ) / (a * (m + 1)) := by
    intro N _
    have h := Nat.add_one_mul_choose_eq m N
    have hR : ((m : ℝ) + 1) * (m.choose N : ℝ) = ((m + 1).choose (N + 1) : ℝ) * (N + 1) := by
      exact_mod_cast h
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (a ^ N * b ^ (m - N) * a) * hR
  rw [sum_congr rfl term, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb' : ∑ N ∈ range (m + 1), a ^ (N + 1) * b ^ (m - N) * ((m + 1).choose (N + 1) : ℝ) +
      b ^ (m + 1) = (a + b) ^ (m + 1) := by
    rw [add_pow, sum_range_succ' _ (m + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun N _ => ?_
    rw [Nat.add_sub_add_right]
  have : 0 ≤ b ^ (m + 1) := pow_nonneg hb _
  linarith

/-- The row of binomial coefficients decreases once `N ≤ 2 j`. -/
private theorem choose_succ_le_choose_of_le {N j : ℕ} (h : N ≤ 2 * j) :
    N.choose (j + 1) ≤ N.choose j := by
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < j + 1)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The total variation of the binomial row `N choose j` is `2 (N choose N / 2) - 2`. -/
private theorem sum_abs_choose_sub_le (N : ℕ) :
    ∑ j ∈ range N, |(N.choose (j + 1) : ℤ) - N.choose j| ≤
      2 * (N.choose (N / 2) : ℤ) - 2 := by
  have hs : (N + 1) / 2 ≤ N := by omega
  have hC : (N.choose ((N + 1) / 2) : ℤ) = N.choose (N / 2) := by
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
        Nat.choose_symm_half]
  have hA : ∑ j ∈ range ((N + 1) / 2), |(N.choose (j + 1) : ℤ) - N.choose j| =
      (N.choose ((N + 1) / 2) : ℤ) - 1 := by
    have hnn : ∀ j ∈ range ((N + 1) / 2), |(N.choose (j + 1) : ℤ) - N.choose j| =
        (N.choose (j + 1) : ℤ) - N.choose j := by
      intro j hj
      rw [mem_range] at hj
      refine abs_of_nonneg (sub_nonneg.mpr ?_)
      rcases Nat.lt_or_ge j (N / 2) with h | h
      · exact_mod_cast Nat.choose_le_succ_of_lt_half_left h
      · -- `N = 2 j + 1`, and the two middle coefficients agree
        obtain rfl : N = 2 * j + 1 := by omega
        exact_mod_cast (Nat.choose_symm_half j).ge
    rw [sum_congr rfl hnn]
    have ht := sum_range_sub (fun j => (N.choose j : ℤ)) ((N + 1) / 2)
    rw [ht, Nat.choose_zero_right, Nat.cast_one]
  have hB : ∑ k ∈ range (N - (N + 1) / 2),
      |(N.choose ((N + 1) / 2 + k + 1) : ℤ) - N.choose ((N + 1) / 2 + k)| =
      (N.choose ((N + 1) / 2) : ℤ) - 1 := by
    have hnn : ∀ k ∈ range (N - (N + 1) / 2),
        |(N.choose ((N + 1) / 2 + k + 1) : ℤ) - N.choose ((N + 1) / 2 + k)| =
        (N.choose ((N + 1) / 2 + k) : ℤ) - N.choose ((N + 1) / 2 + (k + 1)) := by
      intro k _
      have h := choose_succ_le_choose_of_le (N := N) (j := (N + 1) / 2 + k) (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)), ← add_assoc]
      ring
    rw [sum_congr rfl hnn]
    have ht := sum_range_sub' (fun k => (N.choose ((N + 1) / 2 + k) : ℤ)) (N - (N + 1) / 2)
    rw [ht, add_zero, Nat.add_sub_of_le hs, Nat.choose_self, Nat.cast_one]
  rw [← sum_range_add_sum_Ico _ hs, sum_Ico_eq_sum_range, hA, hB, hC]
  linarith

variable {R : Type*} [NormedRing R] [NormOneClass R]

omit [NormOneClass R] in
/-- Telescoping: `(1 - x) (∑_{j ≤ n} c_j x^j)` equals
`c_0 + ∑_{j < n} (c_{j+1} - c_j) x^{j+1} - c_n x^{n+1}` for integer coefficients `c_j`. -/
private theorem one_sub_mul_sum_zsmul (x : R) (c : ℕ → ℤ) (n : ℕ) :
    (1 - x) * ∑ j ∈ range (n + 1), c j • x ^ j =
      c 0 • (1 : R) + ∑ j ∈ range n, (c (j + 1) - c j) • x ^ (j + 1) -
        c n • x ^ (n + 1) := by
  induction n with
  | zero => simp only [sum_range_one, sum_range_zero, add_zero, pow_zero, zero_add, pow_one,
      mul_smul_comm, mul_one, smul_sub]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    simp only [mul_smul_comm, sub_mul, one_mul, ← pow_succ', smul_sub, sub_smul]
    abel

/-- For `‖x‖ ≤ 1` the coefficients of `(1 - x) (1 + x) ^ N` are the differences of the
binomial coefficients, which increase up to the middle and then decrease. -/
theorem norm_one_sub_mul_one_add_pow_le {x : R} (hx : ‖x‖ ≤ 1) (N : ℕ) :
    ‖(1 - x) * (1 + x) ^ N‖ ≤ 2 * N.choose (N / 2) := by
  have hexp : (1 + x) ^ N = ∑ j ∈ range (N + 1), (N.choose j : ℤ) • x ^ j := by
    rw [add_comm, (Commute.one_right x).add_pow N]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, zsmul_eq_mul, Int.cast_natCast, Nat.cast_comm]
  have hx1 : ∀ k : ℕ, ‖x ^ k‖ ≤ 1 := fun k =>
    (norm_pow_le x k).trans (pow_le_one₀ (norm_nonneg x) hx)
  have hT : ((∑ j ∈ range N, |(N.choose (j + 1) : ℤ) - N.choose j| : ℤ) : ℝ) ≤
      2 * (N.choose (N / 2) : ℝ) - 2 := by
    have := sum_abs_choose_sub_le N
    exact_mod_cast this
  have hS : ‖∑ j ∈ range N, ((N.choose (j + 1) : ℤ) - N.choose j) • x ^ (j + 1)‖ ≤
      ((∑ j ∈ range N, |(N.choose (j + 1) : ℤ) - N.choose j| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    refine (norm_zsmul_le _ _).trans ?_
    rw [Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx1 _)
  have hc0 : ‖(N.choose 0 : ℤ) • (1 : R)‖ ≤ 1 := by simp
  have hcN : ‖(N.choose N : ℤ) • x ^ (N + 1)‖ ≤ 1 := by
    rw [Nat.choose_self, Nat.cast_one, one_zsmul]
    exact hx1 _
  rw [hexp, one_sub_mul_sum_zsmul]
  have h1 := norm_sub_le ((N.choose 0 : ℤ) • (1 : R) +
    ∑ j ∈ range N, ((N.choose (j + 1) : ℤ) - N.choose j) • x ^ (j + 1))
    ((N.choose N : ℤ) • x ^ (N + 1))
  have h2 := norm_add_le ((N.choose 0 : ℤ) • (1 : R))
    (∑ j ∈ range N, ((N.choose (j + 1) : ℤ) - N.choose j) • x ^ (j + 1))
  linarith

/-- The mean of `2 (N choose N / 2) / 2 ^ N` for a binomial variable `N` with `m` trials of
probability `2 c` is at most `√(2 / (c (m + 1)))`, by the Cauchy–Schwarz inequality. -/
private theorem sum_binomial_mul_choose_half_le {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hcb : 2 * c + b = 1) (m : ℕ) :
    ∑ N ∈ range (m + 1), ((2 * c) ^ N * b ^ (m - N) * m.choose N) *
      (2 * N.choose (N / 2) / 2 ^ N) ≤ √(2 / (c * (m + 1))) := by
  have hc2 : 0 < 2 * c := by linarith
  set P : ℕ → ℝ := fun N => (2 * c) ^ N * b ^ (m - N) * m.choose N
  set t : ℕ → ℝ := fun N => 2 * N.choose (N / 2) / 2 ^ N
  have hP : ∀ N, 0 ≤ P N := fun N =>
    mul_nonneg (mul_nonneg (pow_nonneg hc2.le _) (pow_nonneg hb _)) (Nat.cast_nonneg _)
  have hP1 : ∑ N ∈ range (m + 1), P N = 1 := by
    rw [← add_pow, hcb, one_pow]
  have ht : ∀ N : ℕ, t N ^ 2 ≤ 4 * (1 / (N + 1 : ℝ)) := fun N => by
    have h1 : (N.choose (N / 2) : ℝ) ^ 2 * (N + 1) ≤ 4 ^ N := by
      exact_mod_cast Nat.choose_half_sq_mul_le N
    have h2 : ((2 : ℝ) ^ N) ^ 2 = 4 ^ N := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [div_pow, h2, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsq : ∑ N ∈ range (m + 1), P N * t N ^ 2 ≤ 2 / (c * (m + 1)) := calc
    ∑ N ∈ range (m + 1), P N * t N ^ 2 ≤ ∑ N ∈ range (m + 1), 4 * (P N * (1 / (N + 1 : ℝ))) :=
        sum_le_sum fun N _ => (mul_le_mul_of_nonneg_left (ht N) (hP N)).trans_eq (by ring)
    _ ≤ 4 * ((2 * c + b) ^ (m + 1) / (2 * c * (m + 1))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_choose_mul_div_succ_le hc2 hb m) (by norm_num)
    _ = 2 / (c * (m + 1)) := by
        rw [hcb, one_pow]
        field_simp
        ring
  have hCS := sum_mul_sq_le_sq_mul_sq (range (m + 1)) (fun N => √(P N)) fun N => √(P N) * t N
  simp only [← mul_assoc, Real.mul_self_sqrt (hP _), mul_pow, Real.sq_sqrt (hP _), hP1,
    one_mul] at hCS
  exact Real.le_sqrt_of_sq_le (hCS.trans hsq)

/-- **Binomial smoothing.** Let `x`, `w`, `r` commute, `‖x‖ ≤ 1`, `‖w‖ ≤ 1` and
`‖r‖ ≤ 1 - 2 c`. Then the powers of `T = c w (1 + x) + r` satisfy
`‖(1 - x) T ^ m‖ ≤ √(2 / (c (m + 1)))`. -/
theorem norm_one_sub_mul_pow_le [NormedAlgebra ℝ R] {x w r : R} {c : ℝ} (hc : 0 < c)
    (hx : ‖x‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hr : ‖r‖ ≤ 1 - 2 * c) (hxw : Commute x w)
    (hxr : Commute x r) (hwr : Commute w r) (m : ℕ) :
    ‖(1 - x) * (c • (w * (1 + x)) + r) ^ m‖ ≤ √(2 / (c * (m + 1))) := by
  set b : ℝ := 1 - 2 * c with hbdef
  have hb : 0 ≤ b := (norm_nonneg r).trans hr
  have hwx : Commute w (1 + x) := (Commute.one_right w).add_right hxw.symm
  have hyr : Commute (c • (w * (1 + x))) r :=
    (hwr.mul_left ((Commute.one_left r).add_left hxr)).smul_left c
  refine le_trans ?_ (sum_binomial_mul_choose_half_le hc hb (by rw [hbdef]; ring) m)
  rw [hyr.add_pow m, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun N _ => ?_)
  -- the factor `1 - x` passes to the power of `1 + x`
  have hterm : (1 - x) * ((c • (w * (1 + x))) ^ N * r ^ (m - N) * (m.choose N : R)) =
      c ^ N • (w ^ N * ((1 - x) * (1 + x) ^ N) * (r ^ (m - N) * (m.choose N : R))) := by
    have h := ((Commute.one_left (w ^ N)).sub_left (hxw.pow_right N)).eq
    rw [smul_pow, hwx.mul_pow, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    simp only [← mul_assoc, h]
  have hwN : ‖w ^ N‖ ≤ 1 := (norm_pow_le w N).trans (pow_le_one₀ (norm_nonneg w) hw)
  have hrN : ‖r ^ (m - N)‖ ≤ b ^ (m - N) :=
    (norm_pow_le r _).trans (pow_le_pow_left₀ (norm_nonneg r) hr _)
  have hchoose : ‖(m.choose N : R)‖ ≤ m.choose N := by
    simpa using Nat.norm_cast_le (α := R) (m.choose N)
  rw [hterm, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le _)]
  calc c ^ N * ‖w ^ N * ((1 - x) * (1 + x) ^ N) * (r ^ (m - N) * (m.choose N : R))‖
      ≤ c ^ N * (1 * (2 * N.choose (N / 2)) * (b ^ (m - N) * m.choose N)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.le _)
        exact (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul hwN (norm_one_sub_mul_one_add_pow_le hx N)
            (norm_nonneg _) zero_le_one))
          ((norm_mul_le _ _).trans (mul_le_mul hrN hchoose (norm_nonneg _) (pow_nonneg hb _)))
          (norm_nonneg _) (by positivity))
    _ = ((2 * c) ^ N * b ^ (m - N) * m.choose N) * (2 * N.choose (N / 2) / 2 ^ N) := by
        rw [mul_pow]
        field_simp
