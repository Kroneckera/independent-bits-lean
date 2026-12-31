/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.SeedVariance
public import Percolation.Influence.HyperedgeClock.Ordinary.Charge
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small components in the positive part of the ordinary bill

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

open Real (exp sqrt)

/-! The scan budget is rounded up to 24 million. The factor `1.02` in the bill
absorbs both the rounding and the quadratic correction to the variance. -/

private theorem exp_twelve_bounds : 100000 ≤ exp 12 ∧ exp 12 ≤ 163000 := by
  have hl := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 12
  rw [← Real.exp_natCast_mul, mul_one, Nat.cast_ofNat] at hl hu
  exact ⟨le_trans (by norm_num) hl, hu.trans (by norm_num)⟩

private theorem small_mass_le {y K : ℕ} (hK : (K : ℝ) = 24000000)
    (hy : exp (-12) * sqrt y < 3 / 100) : y ≤ K := by
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at hy
  have h := hy.le.trans (mul_le_mul_of_nonneg_right exp_twelve_bounds.2 (by norm_num))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact Nat.cast_le (α := ℝ) |>.mp (hsq.trans (by rw [hK]; norm_num))

private theorem small_variance {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 100000)
    {K : ℕ} (hK : (K : ℝ) = 24000000) :
    (1 + t ^ 2 / (1 - 2 * t)) ^ K - 1 ≤ (102 / 100 * t * sqrt 23840033) ^ 2 := by
  have hd : 99 / 100 ≤ 1 - 2 * t - (K : ℝ) * t ^ 2 := by
    rw [hK]
    linarith only [ht, pow_le_pow_left₀ ht0.le ht 2]
  refine scan_variance_le K (by linarith only [ht]) (by linarith only [hd]) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  rw [hK, mul_pow, Real.sq_sqrt (by norm_num), mul_pow]
  linarith only [sq_nonneg t]

variable (G : Network V E) (s : ClockState V E)

open scoped Classical in
private theorem small_loss_le {K : ℕ} (hK : (K : ℝ) = 24000000) (t : ℝ)
    {m : ℕ} (π : Fin m → E) (j : Fin m) :
    (if (G.members (π j)).Nonempty ∧ ¬isLargeAtom G s π j then
      max (edgeCompLikelihood G s.eqv s.rate π j t - 1) 0 else 0) ≤
      cappedLoss G s.eqv s.rate t K π j := by
  split_ifs with h
  · rw [cappedLoss_of_le G s.eqv K π j h.1 (small_mass_le hK (lt_of_not_ge fun hy =>
      h.2 ⟨h.1, hy⟩))]
  · unfold cappedLoss
    split_ifs <;> first | exact le_max_right _ _ | exact le_rfl

open scoped Classical in
/-- At every age above twelve, the positive likelihood excess on small components,
normalised by the total intensity, is at most `1.02 exp(-L) √23840033`. -/
theorem small_comp_pos_part_le (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    {L : ℝ} (hL : 12 < L) :
    (1 / s.totalRate) * markedPoissonExp s.rate (fun m π _ _ =>
      ∑ k : Fin m, if (G.members (π k)).Nonempty ∧ ¬isLargeAtom G s π k then
        max (edgeCompLikelihood G s.eqv s.rate π k (exp (-L)) - 1) 0 else 0) ≤
      (102 / 100 : ℝ) * exp (-L) * sqrt 23840033 := by
  let t := exp (-L)
  have ht0 : 0 < t := Real.exp_pos _
  have ht : t ≤ 1 / 100000 := by
    rw [show t = 1 / exp L by rw [one_div, ← Real.exp_neg]]
    exact one_div_le_one_div_of_le (by norm_num) (exp_twelve_bounds.1.trans
      (Real.exp_le_exp.mpr hL.le))
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 24000000 := ⟨24000000, Nat.cast_ofNat⟩
  have h1 : t ≤ 1 := by linarith only [ht]
  have hcap := markedPoissonExp_cappedLoss_le G s.eqv K hs ht0.le (by linarith only [ht])
    (by positivity) (small_variance ht0 ht hK)
  rw [one_div, inv_mul_le_iff₀ hM]
  refine le_trans ?_ hcap
  refine markedPoissonExp_le_of_summable hs (fun _ π => sum_nonneg fun j _ => ?_)
    (fun _ π => sum_le_sum fun j _ => small_loss_le G s hK t π j) ?_
  · split_ifs <;> first | exact le_max_right _ _ | exact le_rfl
  · exact summable_poissonTerm_cappedLoss G s.eqv K hs ht0.le h1

end Percolation.Influence.HyperedgeClock
