/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import Mathlib.Tactic.LinearCombination
public import Percolation.Bunkbed.Hollom

/-!
# What the mirror does not cancel

In a chain of gadgets on two floors let the gadgets at the place `i` be independent with the law
`μ i` on the five states, on both floors. Then the probability that `0` is joined to the vertex `n`
of the other floor, minus the probability that it is joined to the vertex `n` of its own floor, is
`chainSum post` for the weights `pairWeight (μ i)` (`bernProb_chain_sub`).

Let `Δ = μ (0,0) μ (1,1) - μ (1,0) μ (0,1)` be the *surplus* of a law of states (`gadgetSurplus`).
The mirror cancels everything except the following two kinds of pairs at every place: the two
opposite pairs, in which one gadget joins everything and the other one nothing, with the weight `Δ`
each, and the pairs that contain the state `none` (`badWeight`, `chainSum_pairWeight`). Two
consequences:

* if the state `none` has probability zero, the difference is the product of the surpluses times the
  sum over the opposite pairs (`chainSum_pairWeight_of_none_eq_zero`);
* if the probability of `none` is at most `ε Δ` at every place, the difference is at least
  `(∏ i, Δ i) * (N - 2 ^ n * ((1 + ε) ^ n - 1))`, where `N` is the sum over the opposite pairs
  (`le_chainSum_pairWeight`).

The source is the chapter on the bunk bed in the book *Monotone Functions of Independent Bits*,
where the good and the bad pairs are separated by an additional coin. Here the weights are split
instead.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### Good and bad pairs of states -/

/-- The surplus `Δ = P(abc) P(a|b|c) - P(b|ac) P(c|ab)` of a law on the states of a gadget. -/
def gadgetSurplus (μ : GadgetState → ℝ) : ℝ :=
  μ (some (true, true)) * μ (some (false, false)) - μ (some (true, false)) * μ (some (false, true))

/-- Unfolding of `gadgetSurplus`. -/
theorem gadgetSurplus_def (μ : GadgetState → ℝ) :
    gadgetSurplus μ = μ (some (true, true)) * μ (some (false, false)) -
      μ (some (true, false)) * μ (some (false, true)) :=
  rfl

/-- The law of two independent gadgets with the law `μ`. -/
def pairWeight (μ : GadgetState → ℝ) (x : GadgetState × GadgetState) : ℝ :=
  μ x.1 * μ x.2

/-- The part of the law of two independent gadgets that the mirror does not cancel: the pairs with
the state `none`, and the surplus on the two opposite pairs. -/
def badWeight (μ : GadgetState → ℝ) (x : GadgetState × GadgetState) : ℝ :=
  if x.1 = none ∨ x.2 = none then μ x.1 * μ x.2 else gadgetSurplus μ * oppositeWeight x

/-- The law of two gadgets is invariant under their exchange. -/
theorem pairWeight_swap (μ : GadgetState → ℝ) (x : GadgetState × GadgetState) :
    pairWeight μ x.swap = pairWeight μ x :=
  mul_comm _ _

/-- The rest of the law of two independent gadgets is invariant under the exchange of the right
halves. -/
theorem pairWeight_sub_badWeight_exchange (μ : GadgetState → ℝ) (x : GadgetState × GadgetState) :
    pairWeight μ (exchange x) - badWeight μ (exchange x) = pairWeight μ x - badWeight μ x := by
  rcases x with ⟨_ | ⟨_ | _, _ | _⟩, _ | ⟨_ | _, _ | _⟩⟩ <;>
    simp [exchange, pairWeight, badWeight, oppositeWeight, oppositePair, gadgetSurplus, mul_comm]

/-- The total weight of the bad pairs. -/
theorem sum_badWeight {μ : GadgetState → ℝ} (hμ : ∑ c, μ c = 1) :
    ∑ x, badWeight μ x = 2 * gadgetSurplus μ + μ none * (2 - μ none) := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at hμ
  simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, badWeight,
    oppositeWeight, oppositePair, reduceCtorEq, or_true, or_self, Prod.mk.injEq,
    Option.some.injEq, Bool.not_true, Bool.not_false, and_true, and_false,
    or_false, false_or, ite_true, ite_false, mul_one, mul_zero]
  linear_combination 2 * μ none * hμ

/-- The two opposite pairs have the total weight two. -/
theorem sum_oppositeWeight : ∑ x, oppositeWeight x = 2 := by
  have h : #{x : GadgetState × GadgetState |
      x = oppositePair false ∨ x = oppositePair true} = 2 := by decide
  simp only [oppositeWeight, sum_boole, h, Nat.cast_ofNat]

/-- Opposite pairs have a nonnegative weight. -/
theorem oppositeWeight_nonneg (x : GadgetState × GadgetState) : 0 ≤ oppositeWeight x := by
  rw [oppositeWeight]
  split_ifs <;> simp

/-- The bad pairs contain the surplus on the opposite pairs. -/
theorem gadgetSurplus_mul_oppositeWeight_le {μ : GadgetState → ℝ} (hμ : ∀ c, 0 ≤ μ c)
    (x : GadgetState × GadgetState) : gadgetSurplus μ * oppositeWeight x ≤ badWeight μ x := by
  rw [badWeight]
  split_ifs with h
  · have h0 : oppositeWeight x = 0 := ite_eq_right fun h' => by
      rcases h' with rfl | rfl <;> simp [oppositePair] at h
    rw [h0, mul_zero]
    exact mul_nonneg (hμ _) (hμ _)
  · exact le_rfl

section Chain

variable {n : ℕ} {P : Type*} (post : Fin n → P)

/-- **The mirror cancels the good pairs.** Only the bad pairs contribute to the difference of the
two probabilities. -/
theorem chainSum_pairWeight (μ : Fin n → GadgetState → ℝ) :
    chainSum post (fun i => pairWeight (μ i)) = chainSum post fun i => badWeight (μ i) := by
  -- at the first `k` places keep only the bad pairs
  let ν : ℕ → Fin n → GadgetState × GadgetState → ℝ := fun k i =>
    if (i : ℕ) < k then badWeight (μ i) else pairWeight (μ i)
  have key : ∀ k ≤ n, chainSum post (ν k) = chainSum post fun i => pairWeight (μ i) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [← ih (Nat.le_of_succ_le hk)]
      let i : Fin n := ⟨k, hk⟩
      have h1 : ν k = Function.update (ν k) i
          ((pairWeight (μ i) - badWeight (μ i)) + badWeight (μ i)) := by
        rw [sub_add_cancel]
        exact (Function.update_eq_self_iff.2 (by simp [ν, i])).symm
      have h2 : ν (k + 1) = Function.update (ν k) i (badWeight (μ i)) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [ν, i]
        · have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          have : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
          simp only [ν, Function.update_of_ne hj, this]
      rw [h1, chainSum_update_add, ← h2, eq_comm, add_eq_right]
      refine chainSum_eq_zero_of_mirror post (i := i) (fun x => ?_) (fun x => ?_) (fun x => ?_)
        fun j hj x => ?_
      · simp only [Function.update_self, Pi.sub_apply, pairWeight_sub_badWeight_exchange]
      · simp [pairWeight, badWeight]
      · simp [pairWeight, badWeight]
      · have hjk : ¬(j : ℕ) < k := not_lt.2 (Fin.lt_def.1 hj).le
        simp only [Function.update_of_ne hj.ne', ν, ite_eq_right hjk, pairWeight_swap]
  rw [← key n le_rfl]
  exact congrArg _ (funext fun i => ite_eq_left i.isLt)

/-- A constant factor at every place comes out of the sum. -/
theorem chainSum_const_mul (a : Fin n → ℝ) (ν : Fin n → GadgetState × GadgetState → ℝ) :
    chainSum post (fun i x => a i * ν i x) = (∏ i, a i) * chainSum post ν := by
  simp only [chainSum, prod_mul_distrib, mul_sum, mul_assoc]

/-- **The exact difference for gadgets without the state `none`.** -/
theorem chainSum_pairWeight_of_none_eq_zero {μ : Fin n → GadgetState → ℝ}
    (hμ : ∀ i, μ i none = 0) : chainSum post (fun i => pairWeight (μ i)) =
      (∏ i, gadgetSurplus (μ i)) * chainSum post fun _ => oppositeWeight := by
  rw [chainSum_pairWeight, ← chainSum_const_mul]
  refine congrArg _ (funext fun i => funext fun x => ?_)
  rw [badWeight]
  split_ifs with h
  · have h0 : oppositeWeight x = 0 := ite_eq_right fun h' => by
      rcases h' with rfl | rfl <;> simp [oppositePair] at h
    rcases h with h | h <;> simp [h, hμ, h0]
  · rfl

/-- **A lower bound for the difference.** Let the surplus of every law `μ i` be nonnegative, and let
the probability of the state `none` be at most `ε` times the surplus. Then the pairs with the state
`none` change the difference by at most the factor `2 ^ n * ((1 + ε) ^ n - 1)`. -/
theorem le_chainSum_pairWeight {μ : Fin n → GadgetState → ℝ} (h0 : ∀ i c, 0 ≤ μ i c)
    (h1 : ∀ i, ∑ c, μ i c = 1) (hΔ : ∀ i, 0 ≤ gadgetSurplus (μ i)) {ε : ℝ}
    (hε : ∀ i, μ i none ≤ ε * gadgetSurplus (μ i)) :
    (∏ i, gadgetSurplus (μ i)) *
        (chainSum post (fun _ => oppositeWeight) - 2 ^ n * ((1 + ε) ^ n - 1)) ≤
      chainSum post fun i => pairWeight (μ i) := by
  have hle : ∀ i x, gadgetSurplus (μ i) * oppositeWeight x ≤ badWeight (μ i) x := fun i =>
    gadgetSurplus_mul_oppositeWeight_le (h0 i)
  have hnn : ∀ i x, 0 ≤ gadgetSurplus (μ i) * oppositeWeight x := fun i x =>
    mul_nonneg (hΔ i) (oppositeWeight_nonneg x)
  -- the difference of the two weights, times `chainDiff ≥ -1`
  have hdiff : chainSum post (fun i x => gadgetSurplus (μ i) * oppositeWeight x) -
      chainSum post (fun i => badWeight (μ i)) ≤
        ∏ i, ∑ x, badWeight (μ i) x - ∏ i, ∑ x, gadgetSurplus (μ i) * oppositeWeight x := by
    rw [chainSum, chainSum, ← sum_sub_distrib, Fintype.prod_sum, Fintype.prod_sum,
      ← sum_sub_distrib]
    refine sum_le_sum fun c _ => ?_
    have h := mul_le_mul_of_nonneg_left (neg_one_le_chainDiff post c)
      (sub_nonneg.2 (prod_le_prod₀ (s := univ) (fun i _ => hnn i (c i)) fun i _ => hle i (c i)))
    linarith
  have hbad : ∏ i, ∑ x, badWeight (μ i) x ≤ ∏ i, gadgetSurplus (μ i) * (2 * (1 + ε)) := by
    refine prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => (hnn i x).trans (hle i x)) fun i _ => ?_
    rw [sum_badWeight (h1 i)]
    linarith [hε i, mul_self_nonneg (μ i none)]
  rw [chainSum_const_mul, ← chainSum_pairWeight] at hdiff
  simp only [← mul_sum, sum_oppositeWeight, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin] at hdiff hbad
  linarith

/-! ### Independent gadgets -/

/-- **The two probabilities in a chain of independent gadgets.** Let `X (i, b) ω` be the state of
the gadget at the place `i` on the floor `b`. If these states read disjoint sets of coordinates, and
both gadgets at the place `i` have the law `μ i`, then the probability that `0` is joined to the
vertex `n` of the other floor, minus the probability for the same floor, is `chainSum`. -/
theorem bernProb_chain_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (X : Fin n × Bool → (ι → Bool) → GadgetState) {D : Fin n × Bool → Set ι}
    (hD : Pairwise (Function.onFun Disjoint D)) (hX : ∀ k, DependsOn (X k) (D k))
    {μ : Fin n → GadgetState → ℝ} (hμ : ∀ i b c, bernProb q {ω | X (i, b) ω = c} = μ i c) :
    bernProb q {ω | chainPartition post (fun i => (X (i, false) ω, X (i, true) ω))
        (.inr 0, false) (.inr (Fin.last n), true)} -
      bernProb q {ω | chainPartition post (fun i => (X (i, false) ω, X (i, true) ω))
        (.inr 0, false) (.inr (Fin.last n), false)} =
    chainSum post fun i => pairWeight (μ i) := by
  classical
  have h := bernExp_comp_eq_sum_of_dependsOn q X hD hX
    fun c => chainDiff post fun i => (c (i, false), c (i, true))
  rw [← bernExp_ite_one, ← bernExp_ite_one, ← bernExp_sub]
  refine (Eq.trans ?_ h).trans ?_
  · exact bernExp_congr q fun ω => by simp only [chainDiff]
  · let e : (Fin n × Bool → GadgetState) ≃ (Fin n → GadgetState × GadgetState) :=
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd _)
    refine Fintype.sum_equiv e _ _ fun c => ?_
    simp only [hμ, Fintype.prod_prod_type, Fintype.prod_bool]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => mul_comm _ _) rfl

end Chain

end Percolation
