/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Subadditive
public import Percolation.Lattice.PathCounting

/-!
# The rate of decay of the two-point function

Outline: `GUIDE.md` §12.5.

By Harris' inequality `-ln τ(0, x)` is subadditive in `x`. Hence the rate
`ξ(x) = decayRate p x = inf_n -ln τ(0, n x) / n` is a limit (Fekete's lemma, `tendsto_decayRate`),
and it is a seminorm on `ℤ^d`: it is subadditive (`decayRate_add_le`), homogeneous for integer
multiples (`decayRate_zsmul`), and invariant under permutations and reflections of the coordinates
(`decayRate_signedPerm`).

* `twoPoint_le_exp_neg_decayRate`: `τ(0, x) ≤ exp (-ξ(x))`, without a constant;
  `twoPoint_le_exp_neg_mul_supNorm`: `τ(0, x) ≤ exp (-λ ‖x‖_∞)`.
* `decayRate_step`: the rate along every coordinate axis is the inverse correlation length
  `λ = invCorrLength d p`, and `λ ‖x‖_∞ ≤ ξ(x) ≤ λ ‖x‖₁` (`invCorrLength_mul_supNorm_le`,
  `decayRate_le_invCorrLength_mul_oneNorm`).
* `neg_log_mul_oneNorm_le_decayRate`, `decayRate_le_neg_log_mul_oneNorm`:
  `-ln (2 d p) ‖x‖₁ ≤ ξ(x) ≤ -ln p ‖x‖₁`.
* `two_le_subcriticalScale`, `one_div_le_subcriticalScale`,
  `one_div_invCorrLength_le_subcriticalScale`: the parameter `B = 2 + 1 / p + 1 / λ` is at least
  `2`, `1 / p` and `1 / λ`.

At the bias `0` all rates are `0`, because `Real.log 0 = 0`. With this convention every statement
holds for all biases, except the monotonicity in the bias, which needs `0 < p`.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {d : ℕ} {p q : unitInterval}

/-! ### Subadditivity of `-ln τ` -/

/-- The logarithm of the two-point function at the bias `0`. -/
theorem log_twoPoint_zero_bias (x y : Site d) : Real.log (twoPoint 0 x y) = 0 := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [twoPoint_zero_of_ne h]

/-- `-ln τ` is nonnegative. -/
theorem neg_log_twoPoint_nonneg (p : unitInterval) (x y : Site d) :
    0 ≤ -Real.log (twoPoint p x y) :=
  neg_nonneg.2 (Real.log_nonpos (twoPoint_nonneg p x y) (twoPoint_le_one p x y))

/-- `-ln τ(0, x)` is subadditive in `x`. -/
theorem neg_log_twoPoint_add_le (p : unitInterval) (x y : Site d) :
    -Real.log (twoPoint p 0 (x + y)) ≤
      -Real.log (twoPoint p 0 x) + -Real.log (twoPoint p 0 y) := by
  rcases eq_or_lt_of_le (show 0 ≤ p from unitInterval.nonneg') with rfl | hp
  · simp [log_twoPoint_zero_bias]
  · have hx := twoPoint_pos hp 0 x
    have hy := twoPoint_pos hp 0 y
    rw [← neg_add, ← Real.log_mul hx.ne' hy.ne']
    exact neg_le_neg (Real.log_le_log (mul_pos hx hy) (twoPoint_mul_le p x y))

/-- The sequence `-ln τ(0, n x)` is subadditive. -/
theorem subadditive_neg_log_twoPoint (p : unitInterval) (x : Site d) :
    Subadditive fun n : ℕ => -Real.log (twoPoint p 0 (n • x)) := fun m n => by
  simpa only [add_nsmul] using neg_log_twoPoint_add_le p (m • x) (n • x)

/-! ### The rate as a limit -/

/-- The quotients in the definition of the rate are nonnegative. -/
private theorem div_nonneg' (p : unitInterval) (x : Site d) (n : ℕ) :
    0 ≤ -Real.log (twoPoint p 0 (n • x)) / n :=
  div_nonneg (neg_log_twoPoint_nonneg p 0 _) n.cast_nonneg

/-- The rate of decay is nonnegative. -/
theorem decayRate_nonneg (p : unitInterval) (x : Site d) : 0 ≤ decayRate p x :=
  Real.iInf_nonneg fun n => div_nonneg' p x n

/-- The rate of decay is at most `-ln τ(0, n x) / n` for every `n ≥ 1`. -/
theorem decayRate_le_div (p : unitInterval) (x : Site d) {n : ℕ} (hn : n ≠ 0) :
    decayRate p x ≤ -Real.log (twoPoint p 0 (n • x)) / n :=
  ciInf_le (f := fun n : ℕ+ => -Real.log (twoPoint p 0 ((n : ℕ) • x)) / n)
    ⟨0, Set.forall_mem_range.2 fun n => div_nonneg' p x n⟩ ⟨n, Nat.pos_of_ne_zero hn⟩

/-- The rate of decay is at most `-ln τ(0, x)`. -/
theorem decayRate_le_neg_log (p : unitInterval) (x : Site d) :
    decayRate p x ≤ -Real.log (twoPoint p 0 x) := by
  simpa using decayRate_le_div p x one_ne_zero

/-- **The rate bounds the two-point function**: `τ(0, x) ≤ exp (-ξ(x))`, without a constant. -/
theorem twoPoint_le_exp_neg_decayRate (p : unitInterval) (x : Site d) :
    twoPoint p 0 x ≤ Real.exp (-decayRate p x) :=
  Real.le_exp_of_log_le (le_neg.1 (decayRate_le_neg_log p x))

/-- **The rate of decay is a limit**, by Fekete's lemma. -/
theorem tendsto_decayRate (p : unitInterval) (x : Site d) :
    Tendsto (fun n : ℕ => -Real.log (twoPoint p 0 (n • x)) / n) atTop (𝓝 (decayRate p x)) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => -Real.log (twoPoint p 0 (n • x)) / n) :=
    ⟨0, Set.forall_mem_range.2 fun n => div_nonneg' p x n⟩
  have h := subadditive_neg_log_twoPoint p x
  have hlim : h.lim = decayRate p x := by
    refine le_antisymm (le_ciInf fun n => h.lim_le_div hbdd n.pos.ne') ?_
    rw [Subadditive.lim]
    refine le_csInf (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact decayRate_le_div p x (Nat.one_le_iff_ne_zero.1 hn)
  exact hlim ▸ h.tendsto_lim hbdd

/-! ### The rate is a seminorm on `ℤ^d` -/

/-- All rates vanish at the bias `0`, by the convention `ln 0 = 0`. -/
@[simp]
theorem decayRate_zero_bias (x : Site d) : decayRate 0 x = 0 := by
  simp [decayRate, log_twoPoint_zero_bias]

/-- The rate at the site `0`. -/
@[simp]
theorem decayRate_zero (p : unitInterval) : decayRate p (0 : Site d) = 0 := by
  simp [decayRate]

/-- **The triangle inequality** for the rate of decay. -/
theorem decayRate_add_le (p : unitInterval) (x y : Site d) :
    decayRate p (x + y) ≤ decayRate p x + decayRate p y := by
  refine le_of_tendsto_of_tendsto' (tendsto_decayRate p (x + y))
    ((tendsto_decayRate p x).add (tendsto_decayRate p y)) fun n => ?_
  rw [nsmul_add, ← add_div]
  exact div_le_div_of_nonneg_right (neg_log_twoPoint_add_le p _ _) n.cast_nonneg

/-- The rate of decay is homogeneous for natural multiples. -/
theorem decayRate_nsmul (p : unitInterval) (m : ℕ) (x : Site d) :
    decayRate p (m • x) = m * decayRate p x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  refine tendsto_nhds_unique (tendsto_decayRate p (m • x)) (((tendsto_decayRate p x).comp
    (tendsto_id.atTop_mul_const' hm)).const_mul (m : ℝ) |>.congr fun n => ?_)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Function.comp_apply, id_eq, mul_nsmul', Nat.cast_mul]
  rw [mul_comm (n : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ hm']

/-- The rate of decay is even. -/
@[simp]
theorem decayRate_neg (p : unitInterval) (x : Site d) : decayRate p (-x) = decayRate p x := by
  simp only [decayRate, smul_neg, twoPoint_zero_neg]

/-- **The rate of decay is homogeneous** for integer multiples. -/
theorem decayRate_zsmul (p : unitInterval) (m : ℤ) (x : Site d) :
    decayRate p (m • x) = |(m : ℝ)| * decayRate p x := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simp only [natCast_zsmul, decayRate_nsmul, Int.cast_natCast, Nat.abs_cast]
  · simp only [neg_smul, natCast_zsmul, decayRate_neg, decayRate_nsmul, Int.cast_neg,
      Int.cast_natCast, abs_neg, Nat.abs_cast]

/-- The rate of decay is invariant under permutations and reflections of the coordinates. -/
@[simp]
theorem decayRate_signedPerm (p : unitInterval) (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)
    (x : Site d) : decayRate p (signedPerm σ ε x) = decayRate p x := by
  have h : ∀ y, twoPoint p 0 (signedPerm σ ε y) = twoPoint p 0 y := fun y => by
    simpa using twoPoint_signedPerm p σ ε 0 y
  simp only [decayRate, ← map_nsmul, h]

/-- The rate of decay does not increase with the bias, as long as the bias is positive. -/
theorem decayRate_anti (hp : 0 < p) (hpq : p ≤ q) (x : Site d) :
    decayRate q x ≤ decayRate p x :=
  le_of_tendsto_of_tendsto' (tendsto_decayRate q x) (tendsto_decayRate p x) fun n =>
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (twoPoint_pos hp _ _)
      (twoPoint_mono hpq _ _))) n.cast_nonneg

/-! ### The inverse correlation length -/

/-- The rate of decay is the same along all coordinate axes. -/
theorem decayRate_step_eq (p : unitInterval) (i j : Fin d) :
    decayRate p (step i) = decayRate p (step j) := by
  have h := decayRate_signedPerm p (Equiv.swap i j) 1 (step i)
  rw [signedPerm_step] at h
  simpa using h.symm

/-- The rate of decay along every coordinate axis is the inverse correlation length. -/
@[simp]
theorem decayRate_step (p : unitInterval) (i : Fin d) :
    decayRate p (step i) = invCorrLength d p := by
  have : Nonempty (Fin d) := ⟨i⟩
  simp only [invCorrLength, decayRate_step_eq p _ i, ciInf_const]

/-- The inverse correlation length is nonnegative. -/
theorem invCorrLength_nonneg (d : ℕ) (p : unitInterval) : 0 ≤ invCorrLength d p :=
  Real.iInf_nonneg fun i => decayRate_nonneg p (step i)

/-- In dimension zero the inverse correlation length is `0`, the infimum of no numbers. -/
@[simp]
theorem invCorrLength_dim_zero (p : unitInterval) : invCorrLength 0 p = 0 :=
  Real.iInf_of_isEmpty _

/-- The inverse correlation length at the bias `0`, by the convention `ln 0 = 0`. -/
@[simp]
theorem invCorrLength_zero_bias (d : ℕ) : invCorrLength d 0 = 0 := by
  simp only [invCorrLength, decayRate_zero_bias, Real.iInf_const_zero]

/-- If the inverse correlation length is positive, so is the bias. -/
theorem pos_of_invCorrLength_pos (h : 0 < invCorrLength d p) : 0 < p := by
  refine lt_of_le_of_ne unitInterval.nonneg' fun hp => ?_
  rw [← hp, invCorrLength_zero_bias] at h
  exact lt_irrefl 0 h

/-- If the inverse correlation length is positive, so is the dimension. -/
theorem dim_pos_of_invCorrLength_pos (h : 0 < invCorrLength d p) : 0 < d := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  simp at h

/-- The inverse correlation length does not increase with the bias, as long as the bias is
positive. -/
theorem invCorrLength_anti (hp : 0 < p) (hpq : p ≤ q) : invCorrLength d q ≤ invCorrLength d p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · simpa using decayRate_anti hp hpq (step (⟨0, hd⟩ : Fin d))

/-- The rate of decay is at most the inverse correlation length times the `ℓ¹` norm. -/
theorem decayRate_le_invCorrLength_mul_oneNorm (p : unitInterval) (x : Site d) :
    decayRate p x ≤ invCorrLength d p * oneNorm x := by
  have hx : x = ∑ i, x i • step i := by
    ext j
    simp [Finset.sum_apply, step_apply]
  calc decayRate p x = decayRate p (∑ i, x i • step i) := by rw [← hx]
    _ ≤ ∑ i, decayRate p (x i • step i) :=
      Finset.le_sum_of_subadditive _ (decayRate_zero p).le (decayRate_add_le p) _ _
    _ = invCorrLength d p * oneNorm x := by
      simp only [decayRate_zsmul, decayRate_step, ← Finset.sum_mul, oneNorm, Nat.cast_sum,
        Nat.cast_natAbs, Int.cast_abs, mul_comm]

/-- The rate of decay is at least the inverse correlation length times the sup norm. -/
theorem invCorrLength_mul_supNorm_le (p : unitInterval) (x : Site d) :
    invCorrLength d p * supNorm x ≤ decayRate p x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [decayRate_nonneg]
  obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm hd x
  -- the sum of `x` and its reflection in all coordinates but `i` lies on the axis `i`
  set ε : Fin d → ℤˣ := fun j => if j = i then 1 else -1
  have hsum : x + signedPerm (.refl _) ε x = (2 * x i) • step i := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [ε, two_mul]
    · simp [ε, hj, step_of_ne hj]
  have h := decayRate_add_le p x (signedPerm (.refl _) ε x)
  rw [hsum, decayRate_signedPerm, decayRate_zsmul, decayRate_step] at h
  have hcast : |((2 * x i : ℤ) : ℝ)| = 2 * supNorm x := by
    rw [← hi, Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rw [abs_mul, abs_two]
  rw [hcast] at h
  linarith

/-- The two-point function decays with the rate `λ` in the sup norm: `τ(0, x) ≤ exp (-λ ‖x‖)`. -/
theorem twoPoint_le_exp_neg_mul_supNorm (p : unitInterval) (x : Site d) :
    twoPoint p 0 x ≤ Real.exp (-(invCorrLength d p * supNorm x)) :=
  (twoPoint_le_exp_neg_decayRate p x).trans
    (Real.exp_le_exp.2 (neg_le_neg (invCorrLength_mul_supNorm_le p x)))

/-! ### Explicit bounds -/

/-- The open paths of length `‖x‖₁` give `ξ(x) ≤ -ln p ‖x‖₁`. -/
theorem decayRate_le_neg_log_mul_oneNorm (p : unitInterval) (x : Site d) :
    decayRate p x ≤ -Real.log p * oneNorm x := by
  rcases eq_or_lt_of_le (show 0 ≤ p from unitInterval.nonneg') with rfl | hp
  · simp
  refine (decayRate_le_neg_log p x).trans ?_
  have h := Real.log_le_log (pow_pos (show (0 : ℝ) < p from hp) _) (pow_oneNorm_le_twoPoint p x)
  rw [Real.log_pow] at h
  linarith

/-- Counting paths gives `-ln (2 d p) ‖x‖₁ ≤ ξ(x)`. -/
theorem neg_log_mul_oneNorm_le_decayRate (p : unitInterval) (x : Site d) :
    -Real.log (2 * d * p) * oneNorm x ≤ decayRate p x := by
  rcases eq_or_lt_of_le (show 0 ≤ p from unitInterval.nonneg') with rfl | hp
  · simp
  refine le_ciInf fun n => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h := Real.log_le_log (twoPoint_pos hp 0 ((n : ℕ) • x))
    (twoPoint_le_pow_oneNorm p 0 ((n : ℕ) • x))
  rw [sub_zero, oneNorm_nsmul, Real.log_pow, Nat.cast_mul] at h
  rw [le_div_iff₀ hn]
  linarith

/-- The inverse correlation length is at most `-ln p`. -/
theorem invCorrLength_le_neg_log (d : ℕ) (p : unitInterval) : invCorrLength d p ≤ -Real.log p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using Real.log_nonpos p.property.1 p.property.2
  · simpa using decayRate_le_neg_log_mul_oneNorm p (step (⟨0, hd⟩ : Fin d))

/-- The inverse correlation length is at least `-ln (2 d p)`. In particular it is positive for
`0 < p < 1 / (2 d)`. -/
theorem neg_log_le_invCorrLength (d : ℕ) (p : unitInterval) :
    -Real.log (2 * d * p) ≤ invCorrLength d p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · simpa using neg_log_mul_oneNorm_le_decayRate p (step (⟨0, hd⟩ : Fin d))

/-! ### The parameter of the subcritical phase -/

/-- The terms of `subcriticalScale` are nonnegative. -/
private theorem one_div_nonneg' (d : ℕ) (p : unitInterval) :
    0 ≤ 1 / (p : ℝ) ∧ 0 ≤ 1 / invCorrLength d p :=
  ⟨one_div_nonneg.2 p.property.1, one_div_nonneg.2 (invCorrLength_nonneg d p)⟩

/-- The parameter `B` is at least `2`. -/
theorem two_le_subcriticalScale (d : ℕ) (p : unitInterval) : 2 ≤ subcriticalScale d p := by
  have := one_div_nonneg' d p
  rw [subcriticalScale]
  linarith

/-- The parameter `B` is positive. -/
theorem subcriticalScale_pos (d : ℕ) (p : unitInterval) : 0 < subcriticalScale d p :=
  two_pos.trans_le (two_le_subcriticalScale d p)

/-- The parameter `B` is at least `1 / p`. -/
theorem one_div_le_subcriticalScale (d : ℕ) (p : unitInterval) :
    1 / (p : ℝ) ≤ subcriticalScale d p := by
  have := one_div_nonneg' d p
  rw [subcriticalScale]
  linarith

/-- The parameter `B` is at least the correlation length `1 / λ`. -/
theorem one_div_invCorrLength_le_subcriticalScale (d : ℕ) (p : unitInterval) :
    1 / invCorrLength d p ≤ subcriticalScale d p := by
  have := one_div_nonneg' d p
  rw [subcriticalScale]
  linarith

/-- A positive bias is at least `1 / B`. -/
theorem one_div_subcriticalScale_le (d : ℕ) (hp : 0 < p) : 1 / subcriticalScale d p ≤ p :=
  (one_div_le (subcriticalScale_pos d p) (show (0 : ℝ) < p from hp)).2
    (one_div_le_subcriticalScale d p)

/-- A positive inverse correlation length is at least `1 / B`. -/
theorem one_div_subcriticalScale_le_invCorrLength (h : 0 < invCorrLength d p) :
    1 / subcriticalScale d p ≤ invCorrLength d p :=
  (one_div_le (subcriticalScale_pos d p) h).2 (one_div_invCorrLength_le_subcriticalScale d p)

end Percolation.Lattice
