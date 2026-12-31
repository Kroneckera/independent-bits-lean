/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Choose.Cast
public import Percolation.Law.BiasSlope
public import Percolation.Tools.Analysis.SqInfDist
public import Percolation.Undecidability.Compactness.Shapes

/-!
# Removal of one random hyperedge

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1. Source: *Monotone Functions of Independent Bits*, the chapter on the influences
of a connection.

Let `Q_m` be the laws of a class with at most `m` random hyperedges, and `z` a vector. A nearest
point of `Q_{m+1}` to `z`, for the squared Euclidean distance `∑ π, (ν π - z π) ^ 2`, is the law of
a network. If it has `m + 1` random hyperedges, the law is affine in each of their probabilities, so
the squared distance is a quadratic polynomial along each of them with its minimum inside. Moving
the probability of `i` to the nearer end point costs `r_i ^ 2 ‖Δ_i‖²`, `r_i = min (p_i, 1 - p_i)`,
where `Δ_i` is the slope (`Network.lawDiff`), and removes `i`. The **minimum** of `r_i ‖Δ_i‖` over
the `m + 1` hyperedges is at most their **average**, which the weighted influences bound: if they
sum to at most `M m` on every connection of two terminals of a network with `m` random hyperedges,

`dist (z, Q_m) ² ≤ dist (z, Q_{m+1}) ² + 2 (n choose 2) ² (M (m + 1) / (m + 1)) ²`.

* `WeightedInfluenceBound T M`: the bound on the weighted influences.
* `WeightedInfluenceBound.sqInfDist_randomRankLaws_le_choose`,
  `WeightedInfluenceBound.sqInfDist_randomHyperLaws_le_choose`: the step, for the least squared
  Euclidean distance `sqInfDist` to a set.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- **A bound `M` on the weighted influences** for the terminals `T`: in every network on
`T ⊕ Fin h` with probabilities in `[0, 1]`, the influences of the hyperedges on the connection of
two terminals, each weighted by `min (p i) (1 - p i)`, add up to at most `M m`, where `m` is the
number of random hyperedges. -/
def WeightedInfluenceBound (T : Type*) (M : ℕ → ℝ) : Prop :=
  ∀ (h r : ℕ) (G : Network (T ⊕ Fin h) (Fin r)) (p : Fin r → ℝ), IsBias p → ∀ x y : T,
    ∑ i, min (p i) (1 - p i) * influence p ({ω | G.conn ω (.inl x) (.inl y)}.indicator 1) i ≤
      M (randomEdges p).card

namespace WeightedInfluenceBound

/-- A larger function is again a bound on the weighted influences. -/
theorem mono {T : Type*} {M M' : ℕ → ℝ} (hI : WeightedInfluenceBound T M)
    (hM : ∀ m, M m ≤ M' m) : WeightedInfluenceBound T M' :=
  fun h r G p hp x y => (hI h r G p hp x y).trans (hM _)

variable {T : Type*} [Fintype T] {M : ℕ → ℝ}

/-- The number of ordered pairs of different points is twice the number of unordered pairs. -/
private theorem half_card_offDiag :
    1 / 2 * (#(univ : Finset T).offDiag : ℝ) = (Fintype.card T).choose 2 := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_choose_two, card_univ]
  push_cast
  ring

/-- **Removal of one random hyperedge**, with the number of pairs of terminals: if the weighted
influences on a connection sum to at most `M m`, the least squared distance to the laws with at most
`m` random hyperedges of at most `k` members exceeds that with `m + 1` by at most
`2 (|T| choose 2) ² (M (m + 1) / (m + 1)) ²`. -/
theorem sqInfDist_randomRankLaws_le_choose (hI : WeightedInfluenceBound T M) (k m : ℕ)
    (z : Setoid T → ℝ) :
    sqInfDist (randomRankLaws T k m) z ≤ sqInfDist (randomRankLaws T k (m + 1)) z +
      2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M (m + 1) / (m + 1 : ℕ)) ^ 2 := by
  obtain ⟨ν, hν, hνz⟩ := exists_sqInfDist_eq (isCompact_randomRankLaws (T := T) k (m + 1))
    (randomRankLaws_nonempty T k (m + 1)) z
  obtain ⟨h, r, G, p, hG, hp, hpm, rfl⟩ := hν
  have hmin : ∀ μ ∈ randomRankLaws T k (m + 1),
      ∑ π, (G.termLaw Sum.inl p π - z π) ^ 2 ≤ ∑ π, (μ π - z π) ^ 2 := fun μ hμ => by
    rw [hνz]
    exact sqInfDist_le hμ z
  rw [← hνz]
  rcases Nat.lt_or_ge #(randomEdges p) (m + 1) with hlt | hge
  · exact (sqInfDist_le (Q := randomRankLaws T k m)
      ⟨h, r, G, p, hG, hp, Nat.lt_succ_iff.1 hlt, rfl⟩ z).trans
        (le_add_of_nonneg_right (by positivity))
  have hcard : #(randomEdges p) = m + 1 := le_antisymm hpm hge
  have hs0 (i : Fin r) : 0 ≤ min (p i) (1 - p i) := le_min (hp i).1 (sub_nonneg.2 (hp i).2)
  have hI0 (i : Fin r) (x : T × T) :
      0 ≤ influence p ({ω | G.conn ω (.inl x.1) (.inl x.2)}.indicator 1) i :=
    influence_nonneg hp (G.isUpperSet_setOf_conn _ _).monotone_indicator_one i
  -- the influences on the pairs of terminals, and some hyperedge below the average
  let q (i : Fin r) : ℝ := 1 / 2 * ∑ x ∈ (univ : Finset T).offDiag,
    influence p ({ω | G.conn ω (.inl x.1) (.inl x.2)}.indicator 1) i
  have hq0 (i : Fin r) : 0 ≤ q i :=
    mul_nonneg one_half_pos.le (sum_nonneg fun x _ => hI0 i x)
  have hB : ∑ i ∈ randomEdges p, min (p i) (1 - p i) * q i ≤
      ((Fintype.card T).choose 2 : ℝ) * M (m + 1) := by
    calc ∑ i ∈ randomEdges p, min (p i) (1 - p i) * q i
        ≤ ∑ i, min (p i) (1 - p i) * q i :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hs0 i) (hq0 i)
      _ = 1 / 2 * ∑ x ∈ (univ : Finset T).offDiag, ∑ i, min (p i) (1 - p i) *
            influence p ({ω | G.conn ω (.inl x.1) (.inl x.2)}.indicator 1) i := by
          simp only [q, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
      _ ≤ 1 / 2 * ∑ _x ∈ (univ : Finset T).offDiag, M (m + 1) := by
          gcongr with x _
          exact hcard ▸ hI h r G p hp x.1 x.2
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, half_card_offDiag]
  obtain ⟨i, hi, hiB⟩ := exists_le_of_sum_le (card_pos.1 (by omega : 0 < #(randomEdges p)))
    (f := fun i => min (p i) (1 - p i) * q i)
    (g := fun _ => ((Fintype.card T).choose 2 : ℝ) * M (m + 1) / (m + 1 : ℕ)) (by
      rwa [sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ (by exact_mod_cast m.succ_ne_zero)])
  have haff (τ : ℝ) := G.termLaw_update_eq_add_smul_lawDiff Sum.inl p i τ
  have hx : G.termLaw Sum.inl (Function.update p i 0) + p i • G.lawDiff Sum.inl p i =
      G.termLaw Sum.inl p := by rw [← haff, Function.update_eq_self]
  have hend (t : ℝ) (ht : t = 0 ∨ t = 1) :
      G.termLaw Sum.inl (Function.update p i t) ∈ randomRankLaws T k m :=
    ⟨h, r, G, _, hG, hp.update i (by rcases ht with rfl | rfl <;> simp),
      (card_le_card (randomEdges_update_subset_erase p i ht)).trans
        (by rw [card_erase_of_mem hi]; omega), rfl⟩
  have hstep := sqInfDist_le_of_segment (Q := randomRankLaws T k (m + 1))
    (Q' := randomRankLaws T k m) (z := z) ((mem_randomEdges_iff_of_isBias hp).1 hi)
    (by rwa [hx])
    (fun τ hτ => ⟨h, r, G, _, hG, hp.update i hτ,
      (card_le_card (randomEdges_update_subset p i τ)).trans (by rwa [insert_eq_of_mem hi]),
      (haff τ).symm⟩)
    (hend 0 (.inl rfl)) (by
      rw [← one_smul ℝ (G.lawDiff Sum.inl p i), ← haff]
      exact hend 1 (.inr rfl))
  rw [hx] at hstep
  refine hstep.trans (add_le_add_right ?_ _)
  calc min (p i) (1 - p i) ^ 2 * ∑ π, G.lawDiff Sum.inl p i π ^ 2
      ≤ min (p i) (1 - p i) ^ 2 * (2 * q i ^ 2) :=
        mul_le_mul_of_nonneg_left (G.sum_sq_lawDiff_le Sum.inl hp i) (sq_nonneg _)
    _ = 2 * (min (p i) (1 - p i) * q i) ^ 2 := by ring
    _ ≤ 2 * (((Fintype.card T).choose 2 : ℝ) * M (m + 1) / (m + 1 : ℕ)) ^ 2 := by
        have := mul_nonneg (hs0 i) (hq0 i)
        gcongr
    _ = _ := by ring

/-- **Removal of one random hyperedge**, with the number of pairs of terminals, for hyperedge
networks. -/
theorem sqInfDist_randomHyperLaws_le_choose (hI : WeightedInfluenceBound T M) (m : ℕ)
    (z : Setoid T → ℝ) :
    sqInfDist (randomHyperLaws T m) z ≤ sqInfDist (randomHyperLaws T (m + 1)) z +
      2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M (m + 1) / (m + 1 : ℕ)) ^ 2 := by
  refine (sqInfDist_anti (randomRankLaws_subset_randomHyperLaws T
    (Fintype.card T + 2 ^ (m + 1)) m) (randomRankLaws_nonempty _ _ _) z).trans ?_
  rw [randomHyperLaws_eq_randomRankLaws (m + 1)]
  exact hI.sqInfDist_randomRankLaws_le_choose _ m z

end WeightedInfluenceBound

end Percolation
