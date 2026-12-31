/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Lattice.LadderPath
public import Percolation.Lattice.WalkCount

/-!
# A ruler made of shortest paths

At a small bias `p` the two-point function `τ` of `ℤ^d` measures distances. One shortest path leads
from `0` to `a eᵢ`, and `a + 1` shortest paths lead from `eⱼ` to `a eᵢ`, `j ≠ i`. So the quotient
`τ(eⱼ, a eᵢ) / (τ(0, eᵢ) τ(0, a eᵢ))` is close to the number `a + 1`: all powers of `p` cancel. The
estimates of this file have the constant `C = rulerConst d` and hold for all distances `a` and
biases `p` with `2 d a p < 1`.

* `Lattice.pow_le_twoPoint_nsmul_step`, `Lattice.twoPoint_nsmul_step_le_rulerConst`:
  `p ^ a ≤ τ(0, a eᵢ) ≤ p ^ a (1 + C a² p²)`.
* `Lattice.le_twoPoint_step_nsmul_step` (in `Percolation.Lattice.LadderPath`),
  `Lattice.twoPoint_step_nsmul_step_le`:
  `(a + 1) p ^ (a + 1) (1 - a p²) ≤ τ(eⱼ, a eᵢ) ≤ (a + 1) p ^ (a + 1) (1 + C a² p²)`.
* `Lattice.abs_ruler_sub_le`: the quotient differs from `a + 1` by at most `C (a + 1) a² p²`.
* `Lattice.twoPoint_nsmul_step_sub_mul_le`: on the axis Harris' inequality
  `τ(0, eᵢ) τ(eᵢ, a eᵢ) ≤ τ(0, a eᵢ)` is almost an equality.

The upper bounds follow by induction on `a` from the first step of a path
(`Lattice.twoPoint_le_sum_step`). A first step that does not lead closer to the end costs a factor
`p²`, and `Lattice.twoPoint_le_zpow_mul_pow` bounds the number of the remaining paths uniformly in
`a`. The source is the chapter on thirteen points of *Monotone Functions of Independent Bits*.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### The constant of the ruler -/

/-- The constant `C = 8 d³ 9 ^ d` of the ruler: the relative error of the estimates below is at most
`C a² p²`. In the plane it is `5184`. -/
def rulerConst (d : ℕ) : ℕ := 8 * d ^ 3 * 9 ^ d

/-- The constant of the ruler is positive. -/
theorem rulerConst_pos (hd : 0 < d) : 0 < rulerConst d := by
  rw [rulerConst]
  positivity

/-- The constant of the ruler is at least `648 d` in the dimensions `d ≥ 2`. -/
theorem mul_le_rulerConst (hd : 2 ≤ d) : 648 * d ≤ rulerConst d := by
  calc 648 * d = 8 * d ^ 1 * 9 ^ 2 := by ring
    _ ≤ 8 * d ^ 3 * 9 ^ d := by gcongr; omega

/-- The constant of the ruler bounds the constant in the quotient of the ruler. -/
private theorem one_add_le_rulerConst (hd : 1 ≤ (d : ℝ)) :
    1 + 2 * ((2 * d - 1) * (2 * d * 9 ^ d)) ≤ (rulerConst d : ℝ) := by
  have h₁ : (1 : ℝ) ≤ 4 * d * 9 ^ d :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  calc (1 : ℝ) + 2 * ((2 * d - 1) * (2 * d * 9 ^ d))
      = 8 * d ^ 2 * 9 ^ d - (4 * d * 9 ^ d - 1) := by ring
    _ ≤ 8 * d ^ 2 * 9 ^ d := sub_le_self _ (sub_nonneg.2 h₁)
    _ ≤ 8 * d ^ 3 * 9 ^ d := by gcongr; norm_num
    _ = (rulerConst d : ℝ) := by rw [rulerConst]; push_cast; ring

/-- The constant of the ruler bounds the constant for the sites above the axis. -/
private theorem mul_le_rulerConst_of_add (d : ℕ) :
    (2 * d - 1 + (2 * d - 2) * (2 * d)) * (2 * d * 9 ^ d) ≤ (rulerConst d : ℝ) := by
  calc ((2 * d - 1 + (2 * d - 2) * (2 * d)) * (2 * d * 9 ^ d) : ℝ)
      = 8 * d ^ 3 * 9 ^ d - (4 * d ^ 2 + 2 * d) * 9 ^ d := by ring
    _ ≤ 8 * d ^ 3 * 9 ^ d := sub_le_self _ (by positivity)
    _ = (rulerConst d : ℝ) := by rw [rulerConst]; push_cast; ring

/-! ### Longer paths -/

/-- If the distance from `x` to `y` is at least `a + m` and the displacement in the direction `i` is
at least `a`, then `τ(x, y)` is at most `p ^ (a + m)` times a constant times `a ^ m`. The constant
does not depend on `a`. This is `twoPoint_le_zpow_mul_pow` for `s = 1 / a`. -/
private theorem twoPoint_le_of_add_le_oneNorm (p : unitInterval) (i : Fin d) {a : ℕ} (ha : 0 < a)
    (h : 2 * d * a * (p : ℝ) < 1) (m : ℕ) {x y : Site d} (hxy : (a : ℤ) ≤ (y - x) i)
    (hm : a + m ≤ oneNorm (y - x)) :
    twoPoint p x y ≤ 9 ^ d * (2 * d * a) ^ m * (p : ℝ) ^ (a + m) := by
  have hp := unitInterval.nonneg p
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha₀ : (0 : ℝ) < a := by linarith
  have hle : (a + (2 * d - 1) : ℝ) ≤ 2 * d * a := by nlinarith
  have hle' : (a + (2 * d - 1) : ℝ) ≤ a * (2 * d / a + 1) := by
    rw [mul_add, mul_div_cancel₀ _ ha₀.ne']
    linarith
  have hq : (p * ((a : ℝ)⁻¹⁻¹ + (2 * d - 1)) : ℝ) < 1 := by
    rw [inv_inv]
    nlinarith
  have h₀ : (0 : ℝ) ≤ a + (2 * d - 1) := by linarith
  have hexp : ((2 * d / a + 1 : ℝ)) ^ a ≤ 9 ^ d := by
    calc ((2 * d / a + 1 : ℝ)) ^ a ≤ Real.exp (2 * d / a) ^ a := by
          gcongr
          exact Real.add_one_le_exp _
      _ = Real.exp 1 ^ (2 * d) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          field_simp
      _ ≤ 3 ^ (2 * d) := by
          gcongr
          exact Real.exp_one_lt_three.le
      _ = 9 ^ d := by rw [pow_mul]; norm_num
  have key := twoPoint_le_zpow_mul_pow p i (inv_pos.2 ha₀) (inv_le_one_of_one_le₀ ha₁) hq x y
  rw [inv_inv] at key hq
  calc twoPoint p x y
      ≤ (a : ℝ)⁻¹ ^ (y - x) i * (p * (a + (2 * d - 1))) ^ oneNorm (y - x) := key
    _ ≤ (a : ℝ)⁻¹ ^ (a : ℤ) * (p * (a + (2 * d - 1))) ^ (a + m) := by
        refine mul_le_mul ?_ (pow_le_pow_of_le_one (mul_nonneg hp h₀) hq.le hm)
          (pow_nonneg (mul_nonneg hp h₀) _) (by positivity)
        exact zpow_le_zpow_right_of_le_one₀ (inv_pos.2 ha₀) (inv_le_one_of_one_le₀ ha₁) hxy
    _ = (a : ℝ)⁻¹ ^ a * (a + (2 * d - 1)) ^ a * (a + (2 * d - 1)) ^ m * p ^ (a + m) := by
        rw [zpow_natCast, mul_pow, pow_add (a + (2 * d - 1) : ℝ)]
        ring
    _ ≤ (a : ℝ)⁻¹ ^ a * (a * (2 * d / a + 1)) ^ a * (2 * d * a) ^ m * p ^ (a + m) := by
        gcongr
    _ = (2 * d / a + 1 : ℝ) ^ a * (2 * d * a) ^ m * p ^ (a + m) := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha₀.ne', one_pow, one_mul]
    _ ≤ 9 ^ d * (2 * d * a) ^ m * p ^ (a + m) := by gcongr

/-- The `ℓ¹` norm is at least the sum of three coordinates. -/
private theorem sum_three_natAbs_le_oneNorm {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (z : Site d) : (z i).natAbs + (z j).natAbs + (z k).natAbs ≤ oneNorm z := by
  have h := Finset.sum_le_sum_of_subset (f := fun l => (z l).natAbs)
    (Finset.subset_univ {i, j, k})
  rwa [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ← add_assoc] at h

/-- The `ℓ¹` norm is at least the sum of two coordinates. -/
private theorem sum_two_natAbs_le_oneNorm {i j : Fin d} (hij : i ≠ j) (z : Site d) :
    (z i).natAbs + (z j).natAbs ≤ oneNorm z := by
  have h := Finset.sum_le_sum_of_subset (f := fun l => (z l).natAbs) (Finset.subset_univ {i, j})
  rwa [Finset.sum_pair hij] at h

/-! ### The first step -/

/-- **The first step on the axis**: the first bond of a path from `0` to `(n + 1) eᵢ` leads to `eᵢ`,
or to one of the other `2 d - 1` neighbours, which have the distance `n + 2` from the end. -/
private theorem twoPoint_succ_nsmul_step_le (p : unitInterval) (i : Fin d) (n : ℕ)
    (h : 2 * d * (n + 1 : ℕ) * (p : ℝ) < 1) :
    twoPoint p 0 ((n + 1) • step i) ≤ p * twoPoint p 0 (n • step i) +
      (2 * d - 1) * (2 * d * 9 ^ d) * (n + 1) * p ^ (n + 3) := by
  have hp := unitInterval.nonneg p
  set M : ℝ := 9 ^ d * (2 * d * (n + 1 : ℕ)) ^ 1 * (p : ℝ) ^ (n + 1 + 1) with hM
  have hne : (0 : Site d) ≠ (n + 1) • step i := (smul_ne_zero n.succ_ne_zero (step_ne_zero i)).symm
  have hplus : ∀ j, twoPoint p (0 - step j) ((n + 1) • step i) ≤ M := fun j => by
    refine twoPoint_le_of_add_le_oneNorm p i n.succ_pos h 1 ?_ ?_
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [step_of_ne hj.symm]
    · rcases eq_or_ne j i with rfl | hj
      · rw [zero_sub, sub_neg_eq_add, ← succ_nsmul, oneNorm_nsmul, oneNorm_step, mul_one]
      · refine le_trans ?_ (sum_two_natAbs_le_oneNorm hj.symm _)
        simp [step_of_ne hj.symm, step_of_ne hj]
        omega
  have hminus : ∀ j ≠ i, twoPoint p (0 + step j) ((n + 1) • step i) ≤ M := fun j hj => by
    refine twoPoint_le_of_add_le_oneNorm p i n.succ_pos h 1 ?_ ?_
    · simp [step_of_ne hj.symm]
    · refine le_trans ?_ (sum_two_natAbs_le_oneNorm hj.symm _)
      simp [step_of_ne hj.symm, step_of_ne hj]
      omega
  have hfirst : twoPoint p (0 + step i) ((n + 1) • step i) = twoPoint p 0 (n • step i) := by
    rw [twoPoint_eq_zero_sub, zero_add, succ_nsmul, add_sub_cancel_right]
  have h₁ : ∑ j ∈ Finset.univ.erase i, twoPoint p (0 + step j) ((n + 1) • step i) ≤
      (d - 1) * M := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      hminus j (Finset.ne_of_mem_erase hj)).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pred i.pos]
  have h₂ : ∑ j, twoPoint p (0 - step j) ((n + 1) • step i) ≤ d * M := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hplus j).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc twoPoint p 0 ((n + 1) • step i) ≤ _ := twoPoint_le_sum_step p hne
    _ ≤ p * (twoPoint p 0 (n • step i) + (d - 1) * M + d * M) := by
        rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hfirst]
        gcongr
    _ = _ := by
        rw [hM]
        push_cast
        ring

/-- **The first step above the axis**: the first bond of a path from `eⱼ` to `(n + 1) eᵢ` leads to
`eⱼ + eᵢ` or to `0`, or to one of the other `2 d - 2` neighbours, which have the distance `n + 3`
from the end. -/
private theorem twoPoint_step_succ_nsmul_step_le (p : unitInterval) {i j : Fin d} (hij : i ≠ j)
    (n : ℕ) (h : 2 * d * (n + 1 : ℕ) * (p : ℝ) < 1) :
    twoPoint p (step j) ((n + 1) • step i) ≤
      p * twoPoint p (step j) (n • step i) + p * twoPoint p 0 ((n + 1) • step i) +
        (2 * d - 2) * (2 * d) * (2 * d * 9 ^ d) * (n + 1) ^ 2 * p ^ (n + 4) := by
  have hp := unitInterval.nonneg p
  set M : ℝ := 9 ^ d * (2 * d * (n + 1 : ℕ)) ^ 2 * (p : ℝ) ^ (n + 1 + 2) with hM
  have hne : step j ≠ (n + 1) • step i := fun h => by
    simpa [step_of_ne hij.symm] using congrFun h j
  have hplus : ∀ k ≠ i, twoPoint p (step j + step k) ((n + 1) • step i) ≤ M := fun k hk => by
    refine twoPoint_le_of_add_le_oneNorm p i n.succ_pos h 2 ?_ ?_
    · simp [step_of_ne hk.symm, step_of_ne hij]
    · rcases eq_or_ne k j with rfl | hkj
      · refine le_trans ?_ (sum_two_natAbs_le_oneNorm hij _)
        simp [step_of_ne hij, step_of_ne hij.symm]
        omega
      · refine le_trans ?_ (sum_three_natAbs_le_oneNorm hij hk.symm hkj.symm _)
        simp [step_of_ne hij, step_of_ne hij.symm, step_of_ne hk, step_of_ne hk.symm,
          step_of_ne hkj, step_of_ne hkj.symm]
        omega
  have hminus : ∀ k ≠ j, twoPoint p (step j - step k) ((n + 1) • step i) ≤ M := fun k hk => by
    refine twoPoint_le_of_add_le_oneNorm p i n.succ_pos h 2 ?_ ?_
    · rcases eq_or_ne k i with rfl | hki
      · simp [step_of_ne hij]
      · simp [step_of_ne hki.symm, step_of_ne hij]
    · rcases eq_or_ne k i with rfl | hki
      · refine le_trans ?_ (sum_two_natAbs_le_oneNorm hij _)
        simp [step_of_ne hij, step_of_ne hij.symm]
        omega
      · refine le_trans ?_ (sum_three_natAbs_le_oneNorm hij hki.symm hk.symm _)
        simp [step_of_ne hij, step_of_ne hij.symm, step_of_ne hk, step_of_ne hk.symm,
          step_of_ne hki, step_of_ne hki.symm]
        omega
  have hright : twoPoint p (step j + step i) ((n + 1) • step i) =
      twoPoint p (step j) (n • step i) := by
    rw [succ_nsmul, add_comm (step j), add_comm (n • step i), twoPoint_add_left]
  have hcard : ∀ k : Fin d, ((Finset.univ.erase k).card : ℝ) = d - 1 := fun k => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pred k.pos]
  have h₁ : ∑ k ∈ Finset.univ.erase i, twoPoint p (step j + step k) ((n + 1) • step i) ≤
      (d - 1) * M := by
    rw [← hcard i, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k hk => hplus k (Finset.ne_of_mem_erase hk)
  have h₂ : ∑ k ∈ Finset.univ.erase j, twoPoint p (step j - step k) ((n + 1) • step i) ≤
      (d - 1) * M := by
    rw [← hcard j, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k hk => hminus k (Finset.ne_of_mem_erase hk)
  calc twoPoint p (step j) ((n + 1) • step i) ≤ _ := twoPoint_le_sum_step p hne
    _ ≤ p * ((twoPoint p (step j) (n • step i) + (d - 1) * M) +
          (twoPoint p 0 ((n + 1) • step i) + (d - 1) * M)) := by
        rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => twoPoint p (step j - step k) _) (Finset.mem_univ j),
          hright, sub_self]
        gcongr
    _ = _ := by
        rw [hM]
        push_cast
        ring

/-- The hypothesis `2 d n p < 1` for a smaller number. -/
private theorem two_mul_lt_one_of_le {p : unitInterval} {m n : ℕ} (hmn : m ≤ n)
    (h : 2 * d * n * (p : ℝ) < 1) : 2 * d * m * (p : ℝ) < 1 := by
  have hp := unitInterval.nonneg p
  refine lt_of_le_of_lt ?_ h
  gcongr

/-- The upper bound on the axis, by induction, with a constant smaller than `rulerConst d`. -/
private theorem twoPoint_nsmul_step_le_aux (p : unitInterval) (i : Fin d) {a : ℕ}
    (h : 2 * d * a * (p : ℝ) < 1) : twoPoint p 0 (a • step i) ≤
      (p : ℝ) ^ a * (1 + (2 * d - 1) * (2 * d * 9 ^ d) * a ^ 2 * p ^ 2) := by
  have hp := unitInterval.nonneg p
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have hB : (0 : ℝ) ≤ (2 * d - 1) * (2 * d * 9 ^ d) := mul_nonneg (by linarith) (by positivity)
  induction a with
  | zero => simp
  | succ n ih =>
    have hstep := twoPoint_succ_nsmul_step_le p i n h
    have hn := ih (two_mul_lt_one_of_le n.le_succ h)
    generalize ((2 * d - 1) * (2 * d * 9 ^ d) : ℝ) = B at hB hn hstep ⊢
    calc twoPoint p 0 ((n + 1) • step i)
        ≤ p * (p ^ n * (1 + B * n ^ 2 * p ^ 2)) + B * (n + 1) * p ^ (n + 3) := by
          refine hstep.trans ?_
          gcongr
      _ = p ^ (n + 1) * (1 + B * ((n + 1) ^ 2 - n) * p ^ 2) := by ring
      _ ≤ p ^ (n + 1) * (1 + B * (n + 1 : ℕ) ^ 2 * p ^ 2) := by
          push_cast
          gcongr
          exact sub_le_self _ n.cast_nonneg

/-- The upper bound above the axis, by induction: the errors of the `a + 1` columns are at most a
constant times the squares of the columns, and the sum of these squares is at most `a ^ 3`. -/
private theorem twoPoint_step_nsmul_step_le_aux (p : unitInterval) {i j : Fin d} (hij : i ≠ j)
    {a : ℕ} (h₁ : 2 * d * (1 : ℕ) * (p : ℝ) < 1) (h : 2 * d * a * (p : ℝ) < 1)
    {A B : ℝ} (hB : B = (2 * d - 1) * (2 * d * 9 ^ d))
    (hA : A = (2 * d - 1 + (2 * d - 2) * (2 * d)) * (2 * d * 9 ^ d)) :
    twoPoint p (step j) (a • step i) ≤
      (p : ℝ) ^ (a + 1) * ((a + 1) + (B + A * a ^ 3) * p ^ 2) := by
  have hp := unitInterval.nonneg p
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have hA₀ : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity)))
      (by positivity)
  induction a with
  | zero =>
    have := twoPoint_nsmul_step_le_aux p j h₁
    rw [one_nsmul, twoPoint_comm] at this
    simpa [hB] using this
  | succ n ih =>
    have hstep := twoPoint_step_succ_nsmul_step_le p hij n h
    have hn := ih (two_mul_lt_one_of_le n.le_succ h)
    have haxis := twoPoint_nsmul_step_le_aux p i h
    rw [← hB] at haxis
    calc twoPoint p (step j) ((n + 1) • step i)
        ≤ p * (p ^ (n + 1) * ((n + 1) + (B + A * n ^ 3) * p ^ 2)) +
            p * (p ^ (n + 1) * (1 + B * (n + 1 : ℕ) ^ 2 * p ^ 2)) +
            (2 * d - 2) * (2 * d) * (2 * d * 9 ^ d) * (n + 1) ^ 2 * p ^ (n + 4) := by
          refine hstep.trans ?_
          gcongr
      _ = p ^ (n + 1 + 1) * ((n + 1 + 1) + (B + A * (n ^ 3 + (n + 1) ^ 2)) * p ^ 2) := by
          rw [hA, hB]
          push_cast
          ring
      _ ≤ p ^ (n + 1 + 1) * (((n + 1 : ℕ) + 1) + (B + A * (n + 1 : ℕ) ^ 3) * p ^ 2) := by
          push_cast
          gcongr
          nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-! ### The ruler -/

variable {p : unitInterval} {i j : Fin d} {a : ℕ}

/-- **The axis, lower bound**: `p ^ a ≤ τ(0, a eᵢ)`, by the straight path. -/
theorem pow_le_twoPoint_nsmul_step (p : unitInterval) (i : Fin d) (a : ℕ) :
    (p : ℝ) ^ a ≤ twoPoint p 0 (a • step i) := by
  simpa only [oneNorm_nsmul, oneNorm_step, mul_one] using pow_oneNorm_le_twoPoint p (a • step i)

/-- **The axis, upper bound**: `τ(0, a eᵢ) ≤ p ^ a (1 + C a² p²)` if `2 d a p < 1`, with the
constant `C = rulerConst d`. -/
theorem twoPoint_nsmul_step_le_rulerConst (p : unitInterval) (i : Fin d) {a : ℕ}
    (h : 2 * d * a * (p : ℝ) < 1) :
    twoPoint p 0 (a • step i) ≤ (p : ℝ) ^ a * (1 + rulerConst d * a ^ 2 * p ^ 2) := by
  have hp := unitInterval.nonneg p
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  refine (twoPoint_nsmul_step_le_aux p i h).trans ?_
  have hB : (0 : ℝ) ≤ (2 * d - 1) * (2 * d * 9 ^ d) := mul_nonneg (by linarith) (by positivity)
  gcongr
  linarith [one_add_le_rulerConst hd]

/-- **Above the axis, upper bound**: `τ(eⱼ, a eᵢ) ≤ (a + 1) p ^ (a + 1) (1 + C a² p²)` if
`2 d a p < 1`, with the constant `C = rulerConst d`. The lower bound is
`le_twoPoint_step_nsmul_step`. -/
theorem twoPoint_step_nsmul_step_le (p : unitInterval) (hij : i ≠ j) (ha : 0 < a)
    (h : 2 * d * a * (p : ℝ) < 1) : twoPoint p (step j) (a • step i) ≤
      (a + 1) * (p : ℝ) ^ (a + 1) * (1 + rulerConst d * a ^ 2 * p ^ 2) := by
  have hp := unitInterval.nonneg p
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine (twoPoint_step_nsmul_step_le_aux p hij (two_mul_lt_one_of_le ha h) h rfl rfl).trans ?_
  have hA := mul_le_rulerConst_of_add d
  set B : ℝ := (2 * d - 1) * (2 * d * 9 ^ d) with hB
  have hBA : B ≤ (2 * d - 1 + (2 * d - 2) * (2 * d)) * (2 * d * 9 ^ d) := by
    rw [hB]
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity))
  generalize ((2 * d - 1 + (2 * d - 2) * (2 * d)) * (2 * d * 9 ^ d) : ℝ) = A at hA hBA
  have hB₀ : 0 ≤ B := mul_nonneg (by linarith) (by positivity)
  have hA₀ : 0 ≤ A := hB₀.trans hBA
  calc (p : ℝ) ^ (a + 1) * ((a + 1) + (B + A * a ^ 3) * p ^ 2)
      ≤ (p : ℝ) ^ (a + 1) * ((a + 1) + (A * a ^ 2 + A * a ^ 3) * p ^ 2) := by
        gcongr
        exact hBA.trans (le_mul_of_one_le_right hA₀ (one_le_pow₀ ha₁))
    _ = (a + 1) * (p : ℝ) ^ (a + 1) * (1 + A * a ^ 2 * p ^ 2) := by ring
    _ ≤ (a + 1) * (p : ℝ) ^ (a + 1) * (1 + rulerConst d * a ^ 2 * p ^ 2) := by gcongr

/-- **The reading of the ruler**: the quotient `τ(eⱼ, a eᵢ) / (τ(0, eᵢ) τ(0, a eᵢ))` is `a + 1` up
to an error of at most `C (a + 1) a² p²`, if `2 d a p < 1`, with the constant `C = rulerConst d`.
The powers of `p` cancel, and the number of the shortest paths remains. -/
theorem abs_ruler_sub_le (hp : 0 < p) (hij : i ≠ j) (ha : 0 < a)
    (h : 2 * d * a * (p : ℝ) < 1) :
    |twoPoint p (step j) (a • step i) / (twoPoint p 0 (step i) * twoPoint p 0 (a • step i)) -
      (a + 1)| ≤ rulerConst d * (a + 1) * a ^ 2 * p ^ 2 := by
  have hp₀ : (0 : ℝ) < p := hp
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha₂ : (a : ℝ) ≤ a ^ 2 := le_self_pow₀ ha₁ two_ne_zero
  have hu := le_twoPoint_step p i
  have ht := pow_le_twoPoint_nsmul_step p i a
  have hu' := twoPoint_nsmul_step_le_aux p i (two_mul_lt_one_of_le ha h)
  have ht' := twoPoint_nsmul_step_le_aux p i h
  have hs := le_twoPoint_step_nsmul_step p hij a
  have hs' := twoPoint_step_nsmul_step_le p hij ha h
  have hs₀ := twoPoint_nonneg p (step j) (a • step i)
  have hC := one_add_le_rulerConst hd
  have hB : (0 : ℝ) ≤ (2 * d - 1) * (2 * d * 9 ^ d) := mul_nonneg (by linarith) (by positivity)
  rw [one_nsmul, pow_one, Nat.cast_one, one_pow, mul_one] at hu'
  generalize ((2 * d - 1) * (2 * d * 9 ^ d) : ℝ) = B at hu' ht' hC hB
  generalize (rulerConst d : ℝ) = C at hs' hC ⊢
  generalize twoPoint p 0 (step i) = u at hu hu' ⊢
  generalize twoPoint p 0 (a • step i) = t at ht ht' ⊢
  generalize twoPoint p (step j) (a • step i) = s at hs hs' hs₀ ⊢
  have hut : (p : ℝ) ^ (a + 1) ≤ u * t := by
    rw [pow_succ']
    exact mul_le_mul hu ht (by positivity) (hp₀.le.trans hu)
  have hut₀ : 0 < u * t := (by positivity : (0 : ℝ) < p ^ (a + 1)).trans_le hut
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hut₀, div_le_iff₀ hut₀]
  set x : ℝ := a ^ 2 * p ^ 2 with hx
  have hx₀ : 0 ≤ x := by positivity
  constructor
  · rcases le_total 1 (C * x) with hCx | hCx
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ hut₀.le) hs₀
      calc -(C * (a + 1) * a ^ 2 * p ^ 2) + (a + 1) = (a + 1) * (1 - C * x) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · have hu'' : u ≤ p * (1 + B * x) := hu'.trans <| by
        rw [hx]
        gcongr
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha₁)
      have ht'' : t ≤ p ^ a * (1 + B * x) := ht'.trans_eq (by ring)
      have hpoly : (1 - C * x) * (1 + B * x) ^ 2 ≤ 1 - x := by
        calc (1 - C * x) * (1 + B * x) ^ 2 ≤ (1 - (1 + 2 * B) * x) * (1 + B * x) ^ 2 := by gcongr
          _ = 1 - x - (B * (2 + 3 * B) + B ^ 2 * (1 + 2 * B) * x) * x ^ 2 := by ring
          _ ≤ 1 - x := sub_le_self _ (by positivity)
      calc (-(C * (a + 1) * a ^ 2 * p ^ 2) + (a + 1)) * (u * t)
          = (a + 1) * (1 - C * x) * (u * t) := by ring
        _ ≤ (a + 1) * (1 - C * x) * ((p * (1 + B * x)) * (p ^ a * (1 + B * x))) := by
            have : 0 ≤ 1 - C * x := by linarith
            have : 0 ≤ u := hp₀.le.trans hu
            have : 0 ≤ t := (pow_nonneg hp₀.le a).trans ht
            gcongr
        _ = (a + 1) * (p : ℝ) ^ (a + 1) * ((1 - C * x) * (1 + B * x) ^ 2) := by ring
        _ ≤ (a + 1) * (p : ℝ) ^ (a + 1) * (1 - x) := by gcongr
        _ ≤ (a + 1) * (p : ℝ) ^ (a + 1) * (1 - a * p ^ 2) := by
            rw [hx]
            gcongr
        _ ≤ s := hs
  · calc s ≤ (a + 1) * (p : ℝ) ^ (a + 1) * (1 + C * a ^ 2 * p ^ 2) := hs'
      _ = (C * (a + 1) * a ^ 2 * p ^ 2 + (a + 1)) * p ^ (a + 1) := by ring
      _ ≤ (C * (a + 1) * a ^ 2 * p ^ 2 + (a + 1)) * (u * t) := by
          have : 0 ≤ C := by linarith
          gcongr

/-- **Harris' inequality is almost sharp on the axis**: the surplus
`τ(0, a eᵢ) - τ(0, eᵢ) τ(eᵢ, a eᵢ)` is at most `C a² p ^ (a + 2)` if `2 d a p < 1`, with the
constant `C = rulerConst d`. It is nonnegative by `twoPoint_mul_twoPoint_le`. -/
theorem twoPoint_nsmul_step_sub_mul_le (p : unitInterval) (i : Fin d) (ha : 0 < a)
    (h : 2 * d * a * (p : ℝ) < 1) :
    twoPoint p 0 (a • step i) - twoPoint p 0 (step i) * twoPoint p (step i) (a • step i) ≤
      rulerConst d * a ^ 2 * (p : ℝ) ^ (a + 2) := by
  have hp := unitInterval.nonneg p
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ha.ne'
  have h₁ : twoPoint p (step i) ((n + 1) • step i) = twoPoint p 0 (n • step i) := by
    rw [twoPoint_eq_zero_sub, succ_nsmul, add_sub_cancel_right]
  have h₂ : (p : ℝ) ^ (n + 1) ≤ twoPoint p 0 (step i) * twoPoint p 0 (n • step i) := by
    rw [pow_succ']
    exact mul_le_mul (le_twoPoint_step p i) (pow_le_twoPoint_nsmul_step p i n) (by positivity)
      (twoPoint_nonneg p _ _)
  rw [h₁]
  calc _ ≤ (p : ℝ) ^ (n + 1) * (1 + rulerConst d * (n + 1 : ℕ) ^ 2 * p ^ 2) - p ^ (n + 1) :=
        sub_le_sub (twoPoint_nsmul_step_le_rulerConst p i h) h₂
    _ = _ := by ring

/-- The hypothesis of the ruler holds for all distances `a ≤ 10 p ^ (-1 / 2)` if
`p ≤ (10 C)⁻²`. -/
theorem two_mul_mul_lt_one (hd : 2 ≤ d) (hpc : (10 * rulerConst d : ℝ) ^ 2 * p ≤ 1)
    (ha : (a : ℝ) ^ 2 * p ≤ 100) : 2 * d * a * (p : ℝ) < 1 := by
  have hp := unitInterval.nonneg p
  have hC : (648 * d : ℝ) ≤ rulerConst d := by exact_mod_cast mul_le_rulerConst hd
  have h : rulerConst d * a * (p : ℝ) ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    calc (rulerConst d * a * (p : ℝ)) ^ 2 = (rulerConst d : ℝ) ^ 2 * p * (a ^ 2 * p) := by ring
      _ ≤ (rulerConst d : ℝ) ^ 2 * p * 100 := by gcongr
      _ = (10 * rulerConst d : ℝ) ^ 2 * p := by ring
      _ ≤ 1 := hpc
  have h₁ : 648 * d * a * (p : ℝ) ≤ 1 := h.trans' (by gcongr)
  linarith [show 648 * d * a * (p : ℝ) = 324 * (2 * d * a * p) by ring]

end Percolation.Lattice
