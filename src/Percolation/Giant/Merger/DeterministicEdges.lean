/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.Basic
public import Percolation.Giant.Defs

/-!
# Extending the merger inequality to deterministic edges

Outline: `GUIDE.md` §8. Approximate `p` by `t * p` for `0 < t < 1`. The positive edges,
and hence the pairs counted in the merger energy of each configuration, are unchanged.
Only the product law varies, so continuity suffices even when some edges are surely open.
-/

@[expose] public section

open BernoulliCube Filter Finset Topology

namespace Percolation.Network

variable {V E : Type*}

/-- To check a closed condition at `p`, it suffices to check finite rates with exactly
its positive coordinates. -/
private theorem mem_of_rateBias {p : E → ℝ} (hp : IsBias p) {S : Set (E → ℝ)} (hS : IsClosed S)
    (h : ∀ r : E → ℝ, (∀ e, 0 ≤ r e) → (∀ e, 0 < r e ↔ 0 < p e) → rateBias r ∈ S) : p ∈ S := by
  have hc : Continuous (fun t : ℝ => fun e => t * p e) :=
    continuous_pi fun _ => continuous_id.mul continuous_const
  have ht : Tendsto (fun t : ℝ => fun e => t * p e) (𝓝[<] 1) (𝓝 p) :=
    (hc.tendsto' 1 p (funext fun _ => one_mul _)).mono_left nhdsWithin_le_nhds
  refine hS.mem_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hlt (e : E) : t * p e < 1 := (mul_le_of_le_one_right ht.1.le (hp e).2).trans_lt ht.2
  rw [← rateBias_neg_log hlt]
  refine h _ (fun e => neg_nonneg.2 (Real.log_nonpos (sub_pos.2 (hlt e)).le
    (sub_le_self _ (mul_nonneg ht.1.le (hp e).1)))) fun e => ?_
  rw [neg_pos, Real.log_neg_iff (sub_pos.2 (hlt e)), sub_lt_self_iff, mul_pos_iff_of_pos_left ht.1]

variable [Fintype E] (G : Network V E)

/-- A pair has positive crossing rate precisely when some positive-rate edge spans it. -/
theorem crossingRate_pos_iff {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Setoid V)
    (P : Sym2 (Quotient π)) :
    0 < G.crossingRate r π P ↔ ∃ e, 0 < r e ∧ G.Crosses π e P := by
  classical
  rw [crossingRate_def, sum_pos_iff_of_nonneg fun e _ => hr e]
  simp only [mem_filter, mem_univ, true_and, and_comm]

/-- A merger inequality for finite rates extends with the same constant to every bias,
including `1`. The energy still counts only pairs crossed by positive-bias edges. -/
theorem bernCov_le_mergerEnergy_of_rateBias [Finite V] [DecidableEq E] {p : E → ℝ}
    (hp : IsBias p) (F : Setoid V → ℝ) {K : ℝ}
    (h : ∀ r : E → ℝ, (∀ e, 0 ≤ r e) →
      bernCov (rateBias r) (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤
        K * bernExp (rateBias r) fun ω => ∑ P ∈ (G.conn ω).classPairs,
          if 0 < G.crossingRate r (G.conn ω) P then
            (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2 else 0) :
    bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ K * bernExp p fun ω =>
      open Classical in
      ∑ P ∈ (G.conn ω).classPairs with ∃ e, 0 < p e ∧ G.Crosses (G.conn ω) e P,
        (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2 := by
  classical
  let X (ω : E → Bool) := F (G.conn ω)
  let D (ω : E → Bool) :=
    ∑ P ∈ (G.conn ω).classPairs with ∃ e, 0 < p e ∧ G.Crosses (G.conn ω) e P,
      (F ((G.conn ω).mergePair P) - X ω) ^ 2
  have hX : Continuous fun q => bernCov q X X :=
    (continuous_bernExp _).sub ((continuous_bernExp X).mul (continuous_bernExp X))
  refine mem_of_rateBias hp (isClosed_le hX (continuous_const.mul (continuous_bernExp D)))
    fun r hr hs => ?_
  change bernCov (rateBias r) X X ≤ K * bernExp (rateBias r) D
  simpa only [D, X, sum_filter, G.crossingRate_pos_iff hr, hs] using h r hr

end Percolation.Network
