/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Propagation

/-!
# The finite-scale alternative

Outline: `GUIDE.md` §12.15.

Let `d ≥ 2`, and let `π_p(n)` be the one-arm probability of bond percolation on `ℤ^d`. If
`π_p(n) ≥ t > 0`, then either `n ≤ C t ^ (-A)`, or the bias `p` lies outside the subcritical phase
and the two-point function has the lower bound `p ^ a t ^ b / C` at all distances
(`Lattice.mul_pow_le_or_forall_le_twoPoint`). The constants are explicit functions of `d`
(`Percolation/Lattice/Phase/Constants.lean`), and `p` is arbitrary. In the subcritical phase only
the first case is possible, so a lower bound for the two-point function gives a bound for the
distance that is uniform in `p` (`Lattice.supNorm_mul_pow_le_of_le_twoPoint`).

If `n` is larger than `4 ^ L`, where `L` is of the order of `log (1 / t)`, there is a flat scale
between `2 ^ L` and `4 ^ L` (`Lattice.exists_faceBound`), and
`Percolation/Lattice/Phase/Propagation.lean` gives the second case. The choice of a flat scale and
the use of blocks follow Y. Feng, *Polynomial decay of the one-arm probability for critical
percolation in dimensions three and higher* (arXiv:2612.24674), Sections 3 and 4.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval}

/-- The scale `L` that belongs to the lower bound `t` of a one-arm probability: `t ^ 2 θ ^ L ≥ 1`
for the growth factor `θ = 1 + 1 / flatBase d`, and `4 ^ L` is at most of the order `t ^ (-A)`. -/
theorem exists_scale_four_pow_mul_le (d : ℕ) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ L, flatStart d ≤ L ∧ 1 ≤ t ^ 2 * (1 + 1 / flatBase d : ℝ) ^ L ∧
      4 ^ L * t ^ armExp d ≤ 4 ^ (flatStart d + 1) := by
  set θ : ℝ := 1 + 1 / flatBase d with hθ
  have h1 : 1 < θ := one_lt_one_add_div_flatBase d
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near
    ((one_le_inv₀ (pow_pos ht 2)).2 (pow_le_one₀ ht.le ht₁)) h1
  have htA : t ^ armExp d ≤ 1 := pow_le_one₀ ht.le ht₁
  -- `4 ^ n ≤ θ ^ (2 K n) ≤ t ^ (-A)`
  have h4 : (4 : ℝ) ^ n * t ^ armExp d ≤ 1 := by
    have h : t ^ armExp d = (t ^ 2) ^ (2 * flatBase d) := by
      rw [← pow_mul, ← mul_assoc]
      rfl
    calc (4 : ℝ) ^ n * t ^ armExp d ≤ (θ ^ (2 * flatBase d)) ^ n * (t ^ 2) ^ (2 * flatBase d) := by
          rw [h]
          gcongr
          exact four_le_one_add_div_flatBase_pow d
      _ = (θ ^ n * t ^ 2) ^ (2 * flatBase d) := by rw [mul_pow, pow_right_comm]
      _ ≤ 1 := pow_le_one₀ (by positivity) ((le_div_iff₀ (pow_pos ht 2)).1 (by rwa [one_div]))
  refine ⟨max (flatStart d) (n + 1), le_max_left _ _, ?_, ?_⟩
  · have h : (t ^ 2)⁻¹ ≤ θ ^ max (flatStart d) (n + 1) :=
      hn'.le.trans (pow_le_pow_right₀ h1.le (le_max_right _ _))
    rwa [inv_le_iff_one_le_mul₀' (pow_pos ht 2)] at h
  · rcases le_total (flatStart d) (n + 1) with h | h
    · rw [max_eq_right h, pow_succ, pow_succ, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (h4.trans (one_le_pow₀ (by norm_num))) (by norm_num)
    · rw [max_eq_left h]
      exact (mul_le_of_le_one_right (by positivity) htA).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

/-- **The finite-scale alternative.** Let `d ≥ 2`, `p > 0` and `0 < t ≤ 1`. If the one-arm
probability at the distance `n` is at least `t`, then `n ≤ C t ^ (-A)`, or the inverse correlation
length vanishes and `τ(0, y) ≥ p ^ a t ^ b / C` for all sites `y`. The constants `A = armExp d`, `a
= biasExp d`, `b = valueExp d` and `C = armConst d` depend only on the dimension. -/
theorem mul_pow_le_or_forall_le_twoPoint (hd : 2 ≤ d) (hp : 0 < p) {t : ℝ} (ht : 0 < t)
    (ht₁ : t ≤ 1) {n : ℕ} (hn : t ≤ armProb d p n) :
    n * t ^ armExp d ≤ armConst d ∨ invCorrLength d p = 0 ∧
      ∀ y : Site d, (p : ℝ) ^ biasExp d * t ^ valueExp d ≤ armConst d * twoPoint p 0 y := by
  obtain ⟨L, hL, htL, h4⟩ := exists_scale_four_pow_mul_le d ht ht₁
  rcases lt_or_ge n (4 ^ L) with hnL | hnL
  · refine .inl ?_
    calc (n : ℝ) * t ^ armExp d ≤ 4 ^ L * t ^ armExp d :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnL.le) (pow_nonneg ht.le _)
      _ ≤ 4 ^ (flatStart d + 1) := h4
      _ ≤ armConst d := by exact_mod_cast four_pow_flatStart_le_armConst d (by omega)
  refine .inr ?_
  have hθ : (0 : ℝ) ≤ (1 + 1 / flatBase d) ^ L :=
    pow_nonneg (zero_le_one.trans (one_lt_one_add_div_flatBase d).le) L
  obtain ⟨m, hLm, hmL, hface⟩ := exists_faceBound (p := p) (by omega) hL <|
    htL.trans <| mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht.le (hn.trans (armProb_antitone d p hnL)) 2) hθ
  -- the scale in the form `h = 2 g + 1`, `R + 1 = 2 ^ (m - (d + 5))`
  have hm : d + 5 ≤ m := by
    have : flatStart d = 2 * (flatExp d + d + 9) := rfl
    omega
  obtain ⟨g, hg⟩ : ∃ g, 2 ^ m = 2 * g + 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    exact ⟨2 ^ k - 1, by have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega⟩
  obtain ⟨R, hR⟩ : ∃ R, 2 ^ (m - (d + 5)) = R + 1 :=
    Nat.exists_eq_add_of_le' Nat.one_le_two_pow
  have hgR : 4 * (d + 5) * R ≤ 2 * g := by
    have h1 : 2 ^ m = (R + 1) * 2 ^ (d + 5) := by rw [← hR, ← pow_add, Nat.sub_add_cancel hm]
    have h2 := Nat.mul_le_mul_left (R + 1) (four_mul_add_five_le d)
    rw [← h1, hg] at h2
    have h3 : (R + 1) * (4 * (d + 5)) = 4 * (d + 5) * R + 4 * (d + 5) := by ring
    omega
  rw [hR, hg, show 2 * g + 2 - 1 = 2 * g + 1 from rfl] at hface
  have hc : (0 : ℝ) ≤ (1 / 2) ^ (d + 16) := by positivity
  have hdc := add_five_mul_half_pow_le d
  refine ⟨invCorrLength_eq_zero_of_faceBound hd hc hface hgR hdc, fun y => ?_⟩
  -- the scale is at most `4 ^ L`, that is, of the order `t ^ (-A)`
  have hh : ((2 * g + 1 : ℕ) : ℝ) * t ^ armExp d ≤ 4 ^ (flatStart d + 1) := by
    refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.le _)).trans h4
    have h1 : 2 ^ m ≤ 4 ^ L := (Nat.pow_le_pow_right two_pos hmL).trans_eq (pow_mul 2 2 L)
    exact_mod_cast (show 2 * g + 1 ≤ 4 ^ L by omega)
  calc (p : ℝ) ^ biasExp d * t ^ valueExp d
      ≤ (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d *
          ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d ^ 2 * (d + 1)) * twoPoint p 0 y * t ^ valueExp d :=
        mul_le_mul_of_nonneg_right (pow_le_mul_twoPoint_of_faceBound hd hp hc hface hgR hdc y)
          (pow_nonneg ht.le _)
    _ = (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d *
          (((2 * g + 1 : ℕ) : ℝ) * t ^ armExp d) ^ (2 * d ^ 2 * (d + 1)) * twoPoint p 0 y := by
        rw [valueExp, pow_mul t, mul_pow]
        ring
    _ ≤ (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d *
          (4 ^ (flatStart d + 1)) ^ (2 * d ^ 2 * (d + 1)) * twoPoint p 0 y := by
        have := twoPoint_nonneg p 0 y
        gcongr
    _ = armConst d * twoPoint p 0 y := by rw [armConst]; push_cast; rfl

/-- **Distances from the two-point function.** For `0 < p < p_c` and `0 < t ≤ τ_p(x, y)` the
distance of `x` and `y` is at most `C t ^ (-A)`, uniformly in `p`. -/
theorem supNorm_mul_pow_le_of_le_twoPoint (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    {t : ℝ} (ht : 0 < t) {x y : Site d} (h : t ≤ twoPoint p x y) :
    supNorm (y - x) * t ^ armExp d ≤ armConst d := by
  rw [twoPoint_eq_zero_sub] at h
  refine (mul_pow_le_or_forall_le_twoPoint hd hp ht (h.trans (twoPoint_le_one ..))
    (h.trans (twoPoint_le_armProb p _))).resolve_right fun h' => ?_
  exact (invCorrLength_pos (by omega) hp hpc).ne' h'.1

end Percolation.Lattice
