/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Influence.Survival

/-!
# Survival of an arm on geometric scales

Outline: `GUIDE.md` §11.3.

The bound of `Network.sum_survivalLoss_le_of_le` has the constant
`c_θ = √(2 K² ln (1 / θ) ∑_k a_k²) + K² L ∑_j r_j η_j²` and the prefix exceptions
`∑_j e ^ {r_j} (1 - u_j + u_j / e) ^ {L r_j}`. This file estimates both for the scales
`r_j = 16 ^ j` and thinnings `0 ≤ η_j ≤ C / 4 ^ j`.

* `Network.sum_sq_probeWeight_le`: `∑_k a_k² ≤ 2 L C² #J`.
* `Network.survivalConst_le`: `c_θ ≤ (δ + L K² C²) N` for at most `N` scales, if
  `4 L K² C² ln (1 / θ) ≤ δ² N`.
* `Network.sum_exp_mul_pow_four_mul_le`: for `L = 4`, levels `u_j ≥ 0.498` and scales at least `R`
  the exceptions are at most `#J e ^ {-R / 4}`.
-/

@[expose] public section

open Finset

namespace Percolation.Network

/-! ### The constant of survival -/

/-- For a finite set `S` of scales `(∑_{j ∈ S} 4 ^ {-j})² ≤ 2 ∑_{j ∈ S} 16 ^ {-j}`, since the sum
on the left is at most `4 / 3` times its largest term. -/
private theorem sq_sum_quarter_pow_le (S : Finset ℕ) :
    (∑ j ∈ S, (1 / 4 : ℝ) ^ j) ^ 2 ≤ 2 * ∑ j ∈ S, (1 / 16 : ℝ) ^ j := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h1 : ∑ j ∈ S, (1 / 4 : ℝ) ^ j ≤ (1 / 4) ^ S.min' hS / (1 - 1 / 4) :=
    (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_Ico.2 ⟨S.min'_le j hj,
      Nat.lt_succ_of_le (S.le_max' j hj)⟩) fun _ _ _ => by positivity).trans
        (geom_sum_Ico_le_of_lt_one (n := S.max' hS + 1) (by norm_num) (by norm_num))
  have h2 : (1 / 16 : ℝ) ^ S.min' hS ≤ ∑ j ∈ S, (1 / 16 : ℝ) ^ j :=
    single_le_sum (fun _ _ => by positivity) (S.min'_mem hS)
  have h0 : 0 ≤ ∑ j ∈ S, (1 / 4 : ℝ) ^ j := sum_nonneg fun _ _ => by positivity
  calc (∑ j ∈ S, (1 / 4 : ℝ) ^ j) ^ 2 ≤ ((1 / 4) ^ S.min' hS / (1 - 1 / 4)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = 16 / 9 * (1 / 16) ^ S.min' hS := by
        rw [div_pow, ← pow_mul, mul_comm, pow_mul]
        norm_num
        ring
    _ ≤ 2 * ∑ j ∈ S, (1 / 16 : ℝ) ^ j := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) (S.min' hS)]

/-- **Probe weights of geometric scales**: for the scales `r_j = 16 ^ j` and thinnings
`0 ≤ η_j ≤ C / 4 ^ j`, `∑_k a_k² ≤ 2 L C² #J`. -/
theorem sum_sq_probeWeight_le (J : Finset ℕ) {η : ℕ → ℝ} {C : ℝ} (hη : ∀ j ∈ J, 0 ≤ η j)
    (hηC : ∀ j ∈ J, η j ≤ C / 4 ^ j) (L : ℕ) :
    ∑ k ∈ range (L * J.sup (16 ^ ·)), probeWeight J (16 ^ ·) η L k ^ 2 ≤ 2 * L * C ^ 2 * #J := by
  -- the scales whose prefix contains `k` have a geometric sum of thinnings
  have hk : ∀ k, probeWeight J (16 ^ ·) η L k ^ 2 ≤
      2 * C ^ 2 * ∑ j ∈ J, if k < L * 16 ^ j then (1 / 16 : ℝ) ^ j else 0 := fun k => by
    rw [← sum_filter]
    have h : probeWeight J (16 ^ ·) η L k ≤ C * ∑ j ∈ J with k < L * 16 ^ j, (1 / 4 : ℝ) ^ j := by
      rw [probeWeight, mul_sum]
      refine sum_le_sum fun j hj => (hηC j (mem_filter.1 hj).1).trans_eq ?_
      rw [one_div_pow, mul_one_div]
    calc probeWeight J (16 ^ ·) η L k ^ 2
        ≤ (C * ∑ j ∈ J with k < L * 16 ^ j, (1 / 4 : ℝ) ^ j) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun j hj => hη j (mem_filter.1 hj).1) h 2
      _ = C ^ 2 * (∑ j ∈ J with k < L * 16 ^ j, (1 / 4 : ℝ) ^ j) ^ 2 := mul_pow _ _ 2
      _ ≤ C ^ 2 * (2 * ∑ j ∈ J with k < L * 16 ^ j, (1 / 16 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (sq_sum_quarter_pow_le _) (sq_nonneg C)
      _ = _ := by ring
  -- the scale `j` has `L 16 ^ j` probes
  have hj : ∀ N j, ∑ k ∈ range N, (if k < L * 16 ^ j then (1 / 16 : ℝ) ^ j else 0) ≤ L :=
    fun N j => by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : #{k ∈ range N | k < L * 16 ^ j} ≤ L * 16 ^ j :=
        (card_le_card fun k hk => mem_range.2 (mem_filter.1 hk).2).trans (card_range _).le
      calc (#{k ∈ range N | k < L * 16 ^ j} : ℝ) * (1 / 16) ^ j
          ≤ (L * 16 ^ j : ℕ) * (1 / 16) ^ j :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (by positivity)
        _ = L := by
            push_cast
            rw [mul_assoc, ← mul_pow]
            norm_num
  calc _ ≤ ∑ k ∈ range (L * J.sup (16 ^ ·)),
        2 * C ^ 2 * ∑ j ∈ J, (if k < L * 16 ^ j then (1 / 16 : ℝ) ^ j else 0) :=
        sum_le_sum fun k _ => hk k
    _ = 2 * C ^ 2 * ∑ j ∈ J, ∑ k ∈ range (L * J.sup (16 ^ ·)),
          (if k < L * 16 ^ j then (1 / 16 : ℝ) ^ j else 0) := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * C ^ 2 * ∑ _j ∈ J, (L : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hj _ j) (by positivity)
    _ = 2 * L * C ^ 2 * #J := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- **The constant of survival on geometric scales**: for at most `N` scales `16 ^ j`, thinnings
`0 ≤ η_j ≤ C / 4 ^ j` and a number `δ ≥ 0` with `4 L K² C² ln θ⁻¹ ≤ δ² N`, the constant `c_θ` of
`Network.sum_survivalLoss_le_of_le` is at most `(δ + L K² C²) N`. -/
theorem survivalConst_le (J : Finset ℕ) {η : ℕ → ℝ} {N C K δ θ : ℝ} (L : ℕ) (hJ : #J ≤ N)
    (hη : ∀ j ∈ J, 0 ≤ η j ∧ η j ≤ C / 4 ^ j) (hδ : 0 ≤ δ)
    (h : 4 * L * K ^ 2 * C ^ 2 * Real.log θ⁻¹ ≤ δ ^ 2 * N) :
    √(2 * K ^ 2 * Real.log θ⁻¹ *
        ∑ k ∈ range (L * J.sup (16 ^ ·)), probeWeight J (16 ^ ·) η L k ^ 2) +
      K ^ 2 * L * ∑ j ∈ J, ((16 ^ j : ℕ) : ℝ) * η j ^ 2 ≤ (δ + L * K ^ 2 * C ^ 2) * N := by
  have hN : 0 ≤ N := (Nat.cast_nonneg _).trans hJ
  have hA := sum_sq_probeWeight_le J (fun j hj => (hη j hj).1) (fun j hj => (hη j hj).2) L
  have hrad : 2 * K ^ 2 * Real.log θ⁻¹ *
      ∑ k ∈ range (L * J.sup (16 ^ ·)), probeWeight J (16 ^ ·) η L k ^ 2 ≤ (δ * N) ^ 2 := by
    rcases le_total 0 (Real.log θ⁻¹) with hθ | hθ
    · calc _ ≤ 2 * K ^ 2 * Real.log θ⁻¹ * (2 * L * C ^ 2 * #J) := by gcongr
        _ = 4 * L * K ^ 2 * C ^ 2 * Real.log θ⁻¹ * #J := by ring
        _ ≤ δ ^ 2 * N * N := mul_le_mul h hJ (Nat.cast_nonneg _) (by positivity)
        _ = (δ * N) ^ 2 := by ring
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hθ)
        (sum_nonneg fun _ _ => sq_nonneg _)).trans (sq_nonneg _)
  have hterm : ∀ j ∈ J, ((16 ^ j : ℕ) : ℝ) * η j ^ 2 ≤ C ^ 2 := fun j hj => by
    have h4 : 4 ^ j * η j ≤ C := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).1 (hη j hj).2
    calc ((16 ^ j : ℕ) : ℝ) * η j ^ 2 = (4 ^ j * η j) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]
          norm_num
      _ ≤ C ^ 2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (hη j hj).1) h4 2
  have hsum : ∑ j ∈ J, ((16 ^ j : ℕ) : ℝ) * η j ^ 2 ≤ N * C ^ 2 :=
    (sum_le_card_nsmul _ _ _ hterm).trans (by rw [nsmul_eq_mul]; gcongr)
  calc _ ≤ δ * N + K ^ 2 * L * (N * C ^ 2) :=
        add_le_add ((Real.sqrt_le_left (mul_nonneg hδ hN)).2 hrad)
          (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

/-! ### The prefix exceptions -/

/-- **The prefix exceptions with the prefix factor `4`**: for levels `0.498 ≤ u_j ≤ 1` and scales
`r_j ≥ R`, `∑_j e ^ {r_j} (1 - u_j + u_j / e) ^ {4 r_j} ≤ #J e ^ {-R / 4}`. -/
theorem sum_exp_mul_pow_four_mul_le {α : Type*} (J : Finset α) {r : α → ℕ} {u : α → ℝ} {R : ℝ}
    (hu : ∀ j ∈ J, 0.498 ≤ u j ∧ u j ≤ 1) (hR : ∀ j ∈ J, R ≤ r j) :
    ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (4 * r j) ≤
      #J * Real.exp (-(R / 4)) := by
  have he : (Real.exp 1)⁻¹ ≤ 0.368 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h := sum_exp_mul_pow_le J (L := 4) (t := 1 / 4) (by norm_num) (fun j hj => by
    have hu0 : 0 ≤ u j := le_trans (by norm_num) (hu j hj).1
    refine ⟨hu0, (hu j hj).2, ?_⟩
    calc 1 + 1 / 4 ≤ ((4 : ℕ) : ℝ) * 0.498 * (1 - 0.368) := by norm_num
      _ ≤ ((4 : ℕ) : ℝ) * u j * (1 - (Real.exp 1)⁻¹) := by
          have := (hu j hj).1
          gcongr) hR
  rwa [one_div_mul_eq_div] at h

end Percolation.Network
