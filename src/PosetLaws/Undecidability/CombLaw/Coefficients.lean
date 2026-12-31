/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.CombLaw.Defs

/-!
# The comparison law as an integer polynomial

Outline: GUIDE.md §6.7.

Statement in words: for `s ≠ 1` and `D₀ ≠ 0`, `720 D₀³ w₁₂(s, t)(y)` is the polynomial
`∑_{a ≤ 5, j ≤ 9} combCoeff y a j · sᵃ tʲ` with integer coefficients (the factors `b` of the
count weights cancel against those of the order weights, and `k!` divides `720`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset Polynomial

theorem eval_fallPoly (k : ℕ) (s : ℝ) :
    ((fallPoly k).map (Int.castRingHom ℝ)).eval s = ∏ l ∈ range k, (1 - l * s) := by
  simp [fallPoly, Polynomial.map_prod, eval_prod]

/-- The coefficients of `fallPoly` are given by the recursion of `fallCoeff`. -/
theorem coeff_fallPoly : ∀ k i : ℕ, (fallPoly k).coeff i = fallCoeff k i
  | 0, i => by cases i <;> simp [fallPoly, fallCoeff, coeff_one]
  | k + 1, i => by
    have h : fallPoly (k + 1) = fallPoly k - (k : ℤ[X]) * (fallPoly k * X) := by
      rw [fallPoly, prod_range_succ, ← fallPoly]
      ring
    rw [h, coeff_sub, ← C_eq_natCast, coeff_C_mul]
    cases i <;> simp [fallCoeff, coeff_fallPoly k]

theorem natDegree_fallPoly_le (k : ℕ) : (fallPoly k).natDegree ≤ k - 1 := by
  induction k with
  | zero => simp [fallPoly]
  | succ k ih =>
    rcases k with _ | k
    · simp [fallPoly]
    have hdeg : (1 - ((k + 1 : ℕ) : ℤ[X]) * X).natDegree ≤ 1 := by compute_degree!
    rw [fallPoly, prod_range_succ]
    exact natDegree_mul_le.trans (by simp only [fallPoly] at ih; omega)

/-- `sᵐ p(s)` written over the monomials `sᵃ`, `a < N`. -/
theorem pow_mul_eval_eq_sum {p : ℤ[X]} {m N : ℕ} (h : m + p.natDegree < N) (s : ℝ) :
    s ^ m * (p.map (Int.castRingHom ℝ)).eval s =
      ∑ a ∈ range N, if m ≤ a then (p.coeff (a - m) : ℝ) * s ^ a else 0 := by
  have hq : (p.map (Int.castRingHom ℝ)).natDegree < N - m :=
    lt_of_le_of_lt natDegree_map_le (by omega)
  have hf : (range N).filter (fun a => m ≤ a) = Ico m N := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    exact and_comm
  rw [eval_eq_sum_range' hq, mul_sum, ← sum_filter, hf, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff_map, Nat.add_sub_cancel_left, eq_intCast, pow_add]
  ring

/-- Only the term `j = J` of the sum over `j` survives. -/
theorem sum_j_indicator {s t : ℝ} {J : ℕ} (hJ : J < 10) (m a : ℕ) (A : ℝ) :
    ∑ j ∈ range 10, (if J = j ∧ m ≤ a then A else 0) * s ^ a * t ^ j =
      t ^ J * (if m ≤ a then A * s ^ a else 0) := by
  rw [sum_eq_single_of_mem J (mem_range.2 hJ) fun j _ hj => by simp [Ne.symm hj]]
  split_ifs <;> simp_all
  ring

/-- One term of `720 D₀³ w₁₂` as a polynomial in `s, t` with the coefficients of `combCoeff`. -/
theorem term_eq_coeff {s t : ℝ} (hs : s ≠ 1) (c : Counts) (r : Ranking) :
    720 * ((∏ i, countWeight s t (c i)) * orderWeight s c r) =
      ∑ a ∈ range 6, ∑ j ∈ range 10,
        (if (∑ i, (c i : ℕ)) = j ∧ slotCount c - rankCount c r ≤ a then
          (((720 / (rankCount c r).factorial : ℕ) : ℤ) *
            fallCoeff (rankCount c r) (a - (slotCount c - rankCount c r)) : ℤ)
        else 0 : ℝ) * s ^ a * t ^ j := by
  have hkd := rankCount_le_slotCount c r
  have hd6 := slotCount_le_six c
  have hdeg : slotCount c - rankCount c r + (fallPoly (rankCount c r)).natDegree < 6 := by
    have := natDegree_fallPoly_le (rankCount c r)
    rcases Nat.eq_zero_or_pos (rankCount c r) with h0 | h0
    · have := (rankCount_eq_zero_iff c r).1 h0
      omega
    · omega
  have hfac : ((rankCount c r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- the integer constant `720 / k!`
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ((720 / (rankCount c r).factorial : ℕ) : ℤ) := ⟨_, rfl⟩
  have hKR : (K : ℝ) = 720 / ((rankCount c r).factorial : ℝ) := by
    have hdvd : (rankCount c r).factorial ∣ 720 := Nat.factorial_dvd_factorial (n := 6) (by omega)
    rw [hK, Int.cast_natCast, Nat.cast_div hdvd hfac]
    norm_num
  rw [← hK]
  have hJ : ∑ i, (c i : ℕ) < 10 := by have := sum_counts_le c; omega
  simp only [Int.cast_mul, sum_j_indicator hJ]
  have hsum := pow_mul_eval_eq_sum hdeg s
  rw [eval_fallPoly] at hsum
  simp only [coeff_fallPoly] at hsum
  have hS : ∑ a ∈ range 6, (if slotCount c - rankCount c r ≤ a then
      (K : ℝ) * (fallCoeff (rankCount c r) (a - (slotCount c - rankCount c r)) : ℝ) * s ^ a
      else 0) = (K : ℝ) *
        (s ^ (slotCount c - rankCount c r) * ∏ l ∈ range (rankCount c r), (1 - (l : ℝ) * s)) := by
    rw [hsum, mul_sum]
    exact sum_congr rfl fun a _ => by split_ifs <;> ring
  have hb : (1 - s) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hs)) two_ne_zero
  rw [← mul_sum, hS, prod_countWeight, orderWeight, hKR]
  field_simp

/-- Swap the sums over the two indices of `combCoeff` with the sums over the slots. -/
theorem sum_swap_four {M : Type*} [AddCommMonoid M] {κ ι α β : Type*} [Fintype κ] [Fintype ι]
    {A : Finset α} {B : Finset β} (f : κ → ι → α → β → M) :
    ∑ c, ∑ r, ∑ a ∈ A, ∑ j ∈ B, f c r a j = ∑ a ∈ A, ∑ j ∈ B, ∑ c, ∑ r, f c r a j := by
  calc ∑ c, ∑ r, ∑ a ∈ A, ∑ j ∈ B, f c r a j
      = ∑ c, ∑ a ∈ A, ∑ j ∈ B, ∑ r, f c r a j :=
        sum_congr rfl fun c _ => sum_comm.trans (sum_congr rfl fun a _ => sum_comm)
    _ = ∑ a ∈ A, ∑ j ∈ B, ∑ c, ∑ r, f c r a j :=
        sum_comm.trans (sum_congr rfl fun a _ => sum_comm)

/-- **The explicit polynomial**: `720 D₀³ w₁₂(s, t)(y) = ∑_{a ≤ 5, j ≤ 9} c(y, a, j) sᵃ tʲ`. -/
theorem w12_eq_combCoeff {s t : ℝ} (hs : s ≠ 1) (ht : countNorm s t ≠ 0) (y : Cube 12) :
    720 * countNorm s t ^ 3 * w12 s t y =
      ∑ a ∈ range 6, ∑ j ∈ range 10, (combCoeff y a j : ℝ) * s ^ a * t ^ j := by
  have hterm : ∀ (c : Counts) (r : Ranking),
      720 * countNorm s t ^ 3 * (if validRanking c r = true ∧ combReport c r = y then
        (∏ i, countWeight s t (c i)) / countNorm s t ^ 3 * orderWeight s c r else 0) =
      ∑ a ∈ range 6, ∑ j ∈ range 10,
        (if validRanking c r = true ∧ combReport c r = y ∧ (∑ i, (c i : ℕ)) = j ∧
            slotCount c - rankCount c r ≤ a then
          ((((720 / (rankCount c r).factorial : ℕ) : ℤ) *
            fallCoeff (rankCount c r) (a - (slotCount c - rankCount c r)) : ℤ) : ℝ)
        else 0) * s ^ a * t ^ j := fun c r => by
    by_cases hV : validRanking c r = true ∧ combReport c r = y
    · rw [ite_eq_left hV]
      simp only [hV, true_and]
      rw [← term_eq_coeff hs c r]
      field_simp
    · rw [ite_eq_right hV, mul_zero]
      exact (sum_eq_zero fun a _ => sum_eq_zero fun j _ => by
        rw [ite_eq_right fun h => hV ⟨h.1, h.2.1⟩, zero_mul, zero_mul]).symm
  simp only [w12, mul_sum, hterm]
  rw [sum_swap_four]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  simp only [combCoeff, Int.cast_sum, sum_mul]
  push_cast
  rfl

/-! ### The size of the coefficients -/

/-- The coefficients of `fallPoly k`, `k ≤ 6`, are at most `274`. -/
theorem abs_fallCoeff_le : ∀ k ≤ 6, ∀ i < 6, |fallCoeff k i| ≤ 274 := by
  decide

/-- A coefficient `c(y, a, j)` is at most `720 · 274` times the number of the pairs of counts and
rankings with report `y` and `j` names. -/
theorem abs_combCoeff_le (y : Cube 12) {a : ℕ} (ha : a < 6) (j : ℕ) :
    |combCoeff y a j| ≤ ∑ c : Counts, ∑ r : Ranking,
      if combReport c r = y then if ∑ i, (c i : ℕ) = j then 720 * 274 else 0 else 0 := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun r _ => ?_))
  have hterm : |((720 / (rankCount c r).factorial : ℕ) : ℤ) *
      fallCoeff (rankCount c r) (a - (slotCount c - rankCount c r))| ≤ 720 * 274 := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast Nat.div_le_self _ _) (abs_fallCoeff_le _
      ((rankCount_le_slotCount c r).trans (slotCount_le_six c)) _ (by omega)) (abs_nonneg _)
      (by norm_num)
  by_cases h₁ : combReport c r = y <;> by_cases h₂ : ∑ i, (c i : ℕ) = j <;>
    simp only [h₁, h₂, true_and, false_and, and_false, ite_true, ite_false, abs_zero, le_refl]
  split_ifs
  · exact hterm
  · simp

/-- The total size of the atom coefficients is at most `2⁴²`. -/
theorem combCoeffMass_le : combCoeffMass ≤ 2 ^ 42 := by
  -- every pair `(c, r)` has one report and one total count
  have hpair : ∀ (c : Counts) (r : Ranking), ∑ y : Cube 12, ∑ j ∈ range 10,
      (if combReport c r = y then if ∑ i, (c i : ℕ) = j then (720 * 274 : ℤ) else 0 else 0) ≤
        720 * 274 := by
    intro c r
    rw [sum_eq_single_of_mem (combReport c r) (mem_univ _) fun y _ hy =>
      sum_eq_zero fun j _ => ite_eq_right hy.symm]
    simp only [ite_true, sum_ite_eq]
    split_ifs <;> norm_num
  have hsum : ∀ a ∈ range 6, ∑ y : Cube 12, ∑ j ∈ range 10, |combCoeff y a j| ≤
      ∑ _c : Counts, ∑ _r : Ranking, (720 * 274 : ℤ) := fun a ha =>
    (sum_le_sum fun y _ => sum_le_sum fun j _ => abs_combCoeff_le y (mem_range.1 ha) j).trans
      ((sum_swap_four _).symm.trans_le (sum_le_sum fun c _ => sum_le_sum fun r _ => hpair c r))
  have hZ : ∑ y : Cube 12, ∑ a ∈ range 6, ∑ j ∈ range 10, |combCoeff y a j| ≤ 2 ^ 42 := by
    rw [sum_comm]
    refine (sum_le_sum hsum).trans ?_
    simp only [sum_const, card_univ, card_range, Fintype.card_fun, Fintype.card_fin]
    norm_num
  unfold combCoeffMass
  exact_mod_cast hZ

end PosetLaws.Undecidability
