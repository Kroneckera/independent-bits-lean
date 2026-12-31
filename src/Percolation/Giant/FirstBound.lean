/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.TopMass

/-!
# A first bound for the variance of the mass of the largest clusters

Let the vertices of a bond network have weights of sum `1`, and let `S_k` be the mass of the `k`
largest clusters and `L_{k+1}` the mass of the next one. Then `Var S_k ≤ 24 √(E L_{k+1})`
(`Network.IsBond.bernCov_topMass_le_sqrt`). In particular the mass of the largest cluster is nearly
constant when the mean mass of the second cluster is small.

The fixed cap argument can be sharper for moderate next mass, whereas the linear
bound `Network.IsBond.bernCov_topMass_le` is sharper for small next mass.
See `GUIDE.md` §8.4.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology

namespace Percolation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E} {p : E → ℝ}
  {w : V → ℝ}

/-- **A first bound for the mass of the `k` largest clusters**: `Var S_k ≤ 24 √(E L_{k+1})` in every
bond network with weights of sum `1`. -/
theorem Network.IsBond.bernCov_topMass_le_sqrt (hG : G.IsBond) (hp : IsBias p)
    (hw : IsProbWeight w) (k : ℕ) :
    bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
      24 * √(bernExp p fun ω => (G.conn ω).nthMass w (k + 1)) := by
  classical
  set t := bernExp p fun ω => (G.conn ω).nthMass w (k + 1) with ht
  have ht0' : 0 ≤ t := bernExp_nonneg hp fun ω => Setoid.nthMass_nonneg hw.nonneg _
  rcases ht0'.eq_or_lt with h0 | ht0
  · have h := bernCov_self_le_bernExp_sub_sq p (fun ω => (G.conn ω).topMass w k) 1
    rw [bernExp_eq_zero_of_bernExp_eq_zero hp (fun ω => Setoid.nthMass_nonneg hw.nonneg _)
      h0.symm fun ω hω => by
        rw [Setoid.topMass_eq_sum_of_nthMass_eq_zero hw.nonneg hω, hw.sum_eq_one, sub_self,
          zero_pow two_ne_zero]] at h
    exact h.trans (by positivity)
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  -- the cap `η = √t / 6`
  let η := √t / 6
  have hη0 : 0 < η := by change 0 < √t / 6; positivity
  have hT := (hasCappedMergers_penalizedMass hG hw.nonneg k hη0.le).bernCov_le hG hp hw hη0.le
  -- the penalized mass differs from `S_k` only if `L_{k+1} ≥ η`
  have hD : bernExp p (fun ω => ((G.conn ω).penalizedMass w k η - (G.conn ω).topMass w k) ^ 2) ≤
      t / η := by
    refine (bernExp_mono hp fun ω => ?_).trans
      (bernProb_le_bernExp_div hp (fun ω => Setoid.nthMass_nonneg hw.nonneg _) hη0)
    by_cases h : η ≤ (G.conn ω).nthMass w (k + 1)
    · rw [Set.indicator_of_mem (by exact h), Pi.one_apply]
      have h1 : (G.conn ω).topMass w k ≤ (G.conn ω).penalizedMass w k η :=
        Setoid.topMass_le_penalizedMass
      have h2 := (Setoid.penalizedMass_le_sum (r := G.conn ω) (k := k) hw.nonneg hη0.le).trans_eq
        hw.sum_eq_one
      have h3 : 0 ≤ (G.conn ω).topMass w k := Setoid.topMass_nonneg _
      exact pow_le_one₀ (sub_nonneg.2 h1) ((sub_le_self _ h3).trans h2)
    · rw [Set.indicator_of_notMem (by exact h),
        Setoid.penalizedMass_eq_topMass hw.nonneg (not_le.1 h).le, sub_self,
        zero_pow two_ne_zero]
  have key := bernCov_sub_self_le hp (fun ω => (G.conn ω).penalizedMass w k η)
    (fun ω => (G.conn ω).penalizedMass w k η - (G.conn ω).topMass w k) one_pos
  simp only [sub_sub_cancel] at key
  have h6 : t / η = 6 * √t := by
    change t / (√t / 6) = 6 * √t
    rw [div_eq_iff (by positivity)]
    calc t = √t * √t := (Real.mul_self_sqrt ht0.le).symm
      _ = 6 * √t * (√t / 6) := by ring
  rw [h6] at hD
  rw [inv_one, one_add_one_eq_two] at key
  refine key.trans ((add_le_add (mul_le_mul_of_nonneg_left hT zero_le_two)
    (mul_le_mul_of_nonneg_left hD zero_le_two)).trans ?_)
  unfold η
  linarith only [hst]

/-- **A first bound for the largest cluster**: `Var L₁ ≤ 24 √(E L₂)` in every bond network with
weights of sum `1`. -/
theorem Network.IsBond.bernCov_nthMass_one_le_sqrt (hG : G.IsBond) (hp : IsBias p)
    (hw : IsProbWeight w) :
    bernCov p (fun ω => (G.conn ω).nthMass w 1) (fun ω => (G.conn ω).nthMass w 1) ≤
      24 * √(bernExp p fun ω => (G.conn ω).nthMass w 2) := by
  simpa only [Setoid.nthMass_one] using hG.bernCov_topMass_le_sqrt hp hw 1

end Percolation
