/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LowerBias
public import Percolation.Influence.BondExponent.OpenRank.MergeScore

/-!
# Rate derivatives and expected rank

The expected terminal crossing rate is the derivative of the connection probability under
simultaneous scaling of the rates. For bonds its square is at most one quarter of the
expected open rank, which in turn is bounded by the total rate. See `GUIDE.md` §11.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Raising the rates cannot decrease the expected rank. -/
theorem expOpenRank_mono [Finite V] (G : Network V E) (π : Setoid V) {r s : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (hrs : r ≤ s) : expOpenRank G π r ≤ expOpenRank G π s := by
  have hs : ∀ e, 0 ≤ s e := fun e => (hr e).trans (hrs e)
  refine bernExp_mono_bias (isBias_rateBias hr) (isBias_rateBias hs) (fun e => ?_)
    (fun _ _ h => Nat.cast_le.mpr (openRank_mono G π h))
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (hrs e))) _

/-- Expected open rank is bounded by the total rate, including for networks with loops. -/
theorem expOpenRank_le_totalRate [Finite V] {G : Network V E} (hG : G.IsBond) (π : Setoid V)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) : expOpenRank G π r ≤ ∑ e, r e := by
  have h := bernExp_mono (isBias_rateBias hr) (openRank_le_sum_bitInd π hG)
  rw [bernExp_finset_sum] at h
  refine h.trans (sum_le_sum fun e _ => ?_)
  rw [bernExp_bit, rateBias_apply, sub_le_comm, sub_eq_neg_add]
  exact Real.add_one_le_exp _

omit [Fintype E] in
private theorem conn_open_iff_crosses (G : Network V E) (π : Setoid V) (ω : E → Bool) (e : E)
    (a b : V) :
    (π ⊔ G.conn (Function.update ω e true)) a b ↔
      (π ⊔ G.conn ω) a b ∨ G.Crosses (π ⊔ G.conn ω) e s(⟦a⟧, ⟦b⟧) := by
  rw [G.conn_update_true_eq_sup, ← sup_assoc, G.crosses_mk]
  refine Setoid.sup_block_iff.trans ?_
  simp only [Quotient.eq, mem_coe, (π ⊔ G.conn ω).comm' (x := a)]

/-- For any hyperedge network the terminal crossing rate is the rate-weighted sum of the
one-edge increments of the connection indicator. -/
theorem termCrossRate_eq_sum_increment (G : Network V E) (π : Setoid V) (r : E → ℝ)
    (ω : E → Bool) (a b : V) :
    termCrossRate G π r ω a b =
      ∑ e, r e * ({x | (π ⊔ G.conn x) a b}.indicator 1 (Function.update ω e true) -
        {x | (π ⊔ G.conn x) a b}.indicator 1 ω) := by
  classical
  by_cases h : (π ⊔ G.conn ω) a b
  · rw [termCrossRate_of_rel G π r h]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, conn_open_iff_crosses, h, true_or,
      ↓reduceIte, Pi.one_apply, sub_self, mul_zero, sum_const_zero]
  rw [termCrossRate_def, ite_eq_right h, Network.crossingRate_def, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, conn_open_iff_crosses, h, false_or,
    ↓reduceIte, Pi.one_apply, sub_zero, mul_ite, mul_zero, mul_one]

/-- The mean terminal crossing rate equals the connection derivative. No bond assumption or
positivity of the rates is needed for this algebraic identity. -/
theorem bernExp_termCrossRate_eq_rateDeriv (G : Network V E) (π : Setoid V) (r : E → ℝ)
    (a b : V) :
    bernExp (rateBias r) (fun ω => termCrossRate G π r ω a b) =
      rateDeriv r ({ω | (π ⊔ G.conn ω) a b}.indicator 1) := by
  simp only [termCrossRate_eq_sum_increment, bernExp_finset_sum, bernExp_const_mul, rateDeriv]

/-- The intensity derivative for two terminals is at most half the square root of the
expected open rank. Use the sign of connectivity so that the second moment is exactly one. -/
theorem rateDeriv_le_half_sqrt_expOpenRank [Finite V] {G : Network V E} (hG : G.IsBond)
    (π : Setoid V) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (a b : V) :
    rateDeriv r ({ω | (π ⊔ G.conn ω) a b}.indicator 1) ≤ Real.sqrt (expOpenRank G π r) / 2 := by
  classical
  let F := fun σ : Setoid V => if σ a b then (1 : ℝ) else -1
  have hsq (σ : Setoid V) : F σ ^ 2 = 1 := by unfold F; split <;> norm_num
  have h := rateDeriv_sq_le_mul_expOpenRank π hG hr F
  simp only [hsq, bernExp_const, one_mul] at h
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (le_of_eq ?_) (Real.le_sqrt_of_sq_le h)
  rw [rateDeriv, rateDeriv, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_left_comm, ← bernExp_const_mul]
  refine congrArg (r e * ·) (bernExp_congr _ fun ω => ?_)
  simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> norm_num

end Percolation.Influence.BondExponent
