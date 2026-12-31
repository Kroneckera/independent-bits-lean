/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.PathCounting

/-!
# Counting paths with a weight

The bound `τ(x, y) ≤ (2 d p) ^ ‖y - x‖₁` of `Percolation.Lattice.PathCounting` counts all paths of a
given length. If `y - x` is almost parallel to a coordinate axis, most steps of a short path go
along this axis, and the number of paths is much smaller.

* `Lattice.twoPoint_le_zpow_mul_pow`: a weight `s ≤ 1` for the steps that do not go in the direction
  `eᵢ` gives `τ(x, y) ≤ s ^ (y - x) i * (p (1 / s + 2 d - 1)) ^ ‖y - x‖₁`, whenever
  `p (1 / s + 2 d - 1) < 1`. For `s = 1` this is the bound by all paths. For `y - x = a eᵢ` and
  `s = 1 / a` it is `p ^ a` times the constant `(1 + (2 d - 1) / a) ^ a ≤ exp (2 d - 1)`, for all
  `a` at once.

The proof does not count paths: the right side, as a function of `x`, is at least `p` times the sum
of its values at the neighbours, and the two-point function is at most this sum
(`Lattice.twoPoint_le_sum_step`).
-/

public section

open Filter

namespace Percolation.Lattice

variable {d : ℕ}

/-- **Counting paths with a weight for the steps against a direction.** For `0 < s ≤ 1` with
`q = p (1 / s + 2 d - 1) < 1` and every coordinate `i`, `τ(x, y) ≤ s ^ (y - x) i * q ^ ‖y - x‖₁`. -/
theorem twoPoint_le_zpow_mul_pow (p : unitInterval) (i : Fin d) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (hq : p * (s⁻¹ + (2 * d - 1)) < 1) (x y : Site d) :
    twoPoint p x y ≤ s ^ (y - x) i * (p * (s⁻¹ + (2 * d - 1))) ^ oneNorm (y - x) := by
  have hp := unitInterval.nonneg p
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast i.pos
  have hs : 1 ≤ s⁻¹ := (one_le_inv₀ hs₀).2 hs₁
  set q : ℝ := p * (s⁻¹ + (2 * d - 1)) with hq_def
  have hq₀ : 0 ≤ q := mul_nonneg hp (by linarith)
  have hr₀ : 0 ≤ 2 * d * (p : ℝ) := by positivity
  have hrq : 2 * d * (p : ℝ) ≤ q := by
    rw [hq_def, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hp
  set f : Site d → ℝ := fun z => s ^ z i * q ^ oneNorm z with hf
  have hf₀ : ∀ z, 0 ≤ f z := fun z => by positivity
  -- the sum of `f` over the neighbours of `z ≠ 0`, times `p`, is at most `f z`
  have hstep : ∀ z : Site d, z ≠ 0 → p * ∑ j, (f (z - step j) + f (z + step j)) ≤ f z := by
    intro z hz
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (oneNorm_eq_zero.not.2 hz)
    have hnorm : ∀ w : Site d, oneNorm (w - z) = 1 → q ^ oneNorm w ≤ q ^ n := fun w hw => by
      refine pow_le_pow_of_le_one hq₀ hq.le ?_
      have := oneNorm_add_le w (z - w)
      rw [add_sub_cancel, ← oneNorm_neg (z - w), neg_sub, hw] at this
      omega
    have hsub : ∀ j, q ^ oneNorm (z - step j) ≤ q ^ n := fun j => hnorm _ (by simp)
    have hadd : ∀ j, q ^ oneNorm (z + step j) ≤ q ^ n := fun j => hnorm _ (by simp)
    have hz₀ : 0 < s ^ z i := zpow_pos hs₀ _
    have hterm : ∀ j, f (z - step j) + f (z + step j) ≤
        (s ^ z i * q ^ n) * (2 + if j = i then s⁻¹ - 1 else 0) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · have h₁ : f (z - step j) ≤ s ^ z j * s⁻¹ * q ^ n := by
          simp only [hf, Pi.sub_apply, step_self, zpow_sub_one₀ hs₀.ne']
          exact mul_le_mul_of_nonneg_left (hsub j) (by positivity)
        have h₂ : f (z + step j) ≤ s ^ z j * 1 * q ^ n := by
          simp only [hf, Pi.add_apply, step_self, zpow_add_one₀ hs₀.ne']
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs₁ hz₀.le) (hadd j) (by positivity)
            (by positivity)
        rw [ite_eq_left rfl]
        linarith
      · have h₁ : f (z - step j) ≤ s ^ z i * q ^ n := by
          simp only [hf, Pi.sub_apply, step_of_ne hj.symm, sub_zero]
          exact mul_le_mul_of_nonneg_left (hsub j) hz₀.le
        have h₂ : f (z + step j) ≤ s ^ z i * q ^ n := by
          simp only [hf, Pi.add_apply, step_of_ne hj.symm, add_zero]
          exact mul_le_mul_of_nonneg_left (hadd j) hz₀.le
        rw [ite_eq_right hj]
        linarith
    calc p * ∑ j, (f (z - step j) + f (z + step j))
        ≤ p * ∑ j, (s ^ z i * q ^ n) * (2 + if j = i then s⁻¹ - 1 else 0) := by
          gcongr with j
          exact hterm j
      _ = s ^ z i * (q ^ n * q) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.mem_univ, ite_true, hq_def]
          ring
      _ = f z := by rw [← pow_succ, ← hn]
  -- after `n` steps of a path the error is at most `(2 d p) ^ n`
  have key : ∀ (n : ℕ) (x : Site d), twoPoint p x y ≤ f (y - x) + (2 * d * p : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact fun x => (twoPoint_le_one p x y).trans (by simpa using hf₀ (y - x))
    | succ n ih =>
      intro x
      rcases eq_or_ne x y with rfl | hxy
      · simpa [hf] using pow_nonneg hr₀ (n + 1)
      · calc twoPoint p x y
            ≤ p * ∑ j, (twoPoint p (x + step j) y + twoPoint p (x - step j) y) :=
              twoPoint_le_sum_step p hxy
          _ ≤ p * ∑ j, ((f (y - x - step j) + (2 * d * p : ℝ) ^ n) +
                (f (y - x + step j) + (2 * d * p : ℝ) ^ n)) := by
              gcongr with j
              · exact (ih _).trans_eq (by rw [sub_add_eq_sub_sub])
              · exact (ih _).trans_eq (by rw [sub_sub_eq_add_sub, add_sub_right_comm])
          _ = p * ∑ j, (f (y - x - step j) + f (y - x + step j)) +
                (2 * d * p : ℝ) ^ (n + 1) := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ f (y - x) + (2 * d * p : ℝ) ^ (n + 1) := by
              gcongr
              exact hstep _ (sub_ne_zero.2 hxy.symm)
  refine ge_of_tendsto' (x := atTop) ?_ fun n => key n x
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ (hrq.trans_lt hq)).const_add (f (y - x))
  rwa [add_zero] at this

end Percolation.Lattice
