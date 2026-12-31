/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.OpenRank.RateDeriv
public import Mathlib.Analysis.Convex.Deriv

/-!
# Concavity of expected open rank

A bond contributes to the derivative while its two ends are in different classes. Increasing
all rates decreases this derivative. The chord from zero bounds the rank lost at the initial
cut. See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E}
  (hG : G.IsBond) (π : Setoid V) {r : E → ℝ}

include hG in
private theorem rank_increment_anti (hr : ∀ e, 0 ≤ r e) :
    Antitone fun O => ∑ e, r e * ((openRank G π (Function.update O e true) : ℝ) -
      openRank G π O) := by
  classical
  intro O P h
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hr e)
  rw [openRank_update_sub hG, openRank_update_sub hG]
  split_ifs with hp ho ho
  · exact le_rfl
  · exact zero_le_one
  · exact (hp (ho.trans (sup_le_sup_left (G.conn_mono h) π))).elim
  · exact le_rfl

include hG in
/-- Expected open rank is concave along each nonnegative ray of rates. -/
theorem concaveOn_expOpenRank (hr : ∀ e, 0 ≤ r e) :
    ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => expOpenRank G π fun e => x * r e) := by
  let F (O : E → Bool) := (openRank G π O : ℝ)
  let D (O : E → Bool) := ∑ e, r e * (F (Function.update O e true) - F O)
  let p (x : ℝ) := rateBias fun e => x * r e
  have hd (x : ℝ) : HasDerivAt (fun t => expOpenRank G π fun e => t * r e)
      (bernExp (p x) D) x := by
    refine hasDerivAt_bernExp_rateBias (r := fun t e => t * r e) (r' := r) (fun e => ?_) F
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const (r e)
  have hp {x : ℝ} (hx : x ∈ interior (Set.Ici (0 : ℝ))) : IsBias (p x) :=
    isBias_rateBias fun e => mul_nonneg (interior_subset hx) (hr e)
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(hd x).deriv, (hd y).deriv, ← neg_le_neg_iff, ← bernExp_neg, ← bernExp_neg]
  refine bernExp_mono_bias (hp hx) (hp hy) (fun e => ?_) (rank_increment_anti hG π hr).neg
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hxy
    (hr e)))) _

include hG in
/-- Removing the last fraction `t` of exposure costs at most that fraction of the rank. -/
theorem expOpenRank_sub_scale_le (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    expOpenRank G π r - expOpenRank G π (fun e => (1 - t) * r e) ≤ t * expOpenRank G π r := by
  have h := (concaveOn_expOpenRank hG π hr).2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel ..)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_mul, one_mul,
    show (fun _ : E => (0 : ℝ)) = 0 from rfl, expOpenRank_zero] at h
  rw [sub_mul, one_mul] at h
  exact sub_le_comm.mp h

end Percolation.Influence.BondExponent
