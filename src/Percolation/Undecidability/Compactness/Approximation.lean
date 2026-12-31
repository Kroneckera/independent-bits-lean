/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.FairBudget
public import PosetLaws.Undecidability.Compactness.RationalTest
public import Percolation.Influence.FairEdges
public import Percolation.Undecidability.Compactness.Rate

/-!
# Approximation by few random hyperedges, with constants

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1, part 3. Source: *Monotone Functions of Independent Bits*, the chapter on the
influences of a connection.

The weighted influences on a connection sum to at most `(3/4) m ^ γ`, `γ = 1/2 - 10 ^ (-30)`, where
`m` is the number of random hyperedges. So every limit `z` of laws of the partition of `n` terminals
is within `(3 * 10 ^ 15 / 4) (n choose 2) N ^ (-10 ^ (-30))` in the Euclidean distance of the law of
a network of the same class with at most `N` random hyperedges and at most `n - 1` sure ones.

* `weightedInfluenceBound_three_quarters`: the influence bound without a constant.
* `exists_rank_network_dist_le`, `exists_network_dist_le`: the approximation, for hyperedges of at
  most `k` members (bond networks for `k = 2`) and for all networks.
* `exists_tvDist_le_rpow`: the power rate in total variation.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

/-- Weakening the exponent `1 / 2 - 10 ^ (-6)` to `1 / 2 - 10 ^ (-30)` for the number of random
edges: both powers vanish at `0`, and for `m ≥ 1` the power is monotone in the exponent. -/
private theorem natCast_rpow_le_natCast_rpow_sub (m : ℕ) :
    (m : ℝ) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) ≤ (m : ℝ) ^ (1 / 2 - 1 / 10 ^ 30 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h6 : (0 : ℝ) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have h30 : (0 : ℝ) ^ (1 / 2 - 1 / 10 ^ 30 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp only [Nat.cast_zero, h6, h30, le_refl]
  · exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hm) (by norm_num)

/-- **The influence bound without a constant**: the weighted influences on a connection sum to at
most `(3/4) m ^ (1/2 - 10 ^ (-30))`, where `m` is the number of random hyperedges. -/
theorem weightedInfluenceBound_three_quarters (T : Type) [Finite T] :
    WeightedInfluenceBound T fun m => 3 / 4 * (m : ℝ) ^ (1 / 2 - 1 / 10 ^ 30 : ℝ) := by
  intro h r G p hp x y
  have hs0 (e : Fin r) : 0 ≤ min (p e) (1 - p e) := le_min (hp e).1 (sub_nonneg.2 (hp e).2)
  have key := G.sum_two_mul_min_mul_influence_le_rpow hp (.inl x) (.inl y)
  have hcard : ∑ e, 2 * min (p e) (1 - p e) ≤ (#(randomEdges p) : ℝ) := by
    rw [← sum_subset (subset_univ (randomEdges p)) fun e _ he => ?_, ← nsmul_one, ← sum_const]
    · refine sum_le_sum fun e _ => ?_
      linarith [min_le_left (p e) (1 - p e), min_le_right (p e) (1 - p e)]
    · rw [mem_randomEdges, not_and_or, not_not, not_not] at he
      rcases he with he | he <;> simp [he]
  have hle := key.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (sum_nonneg fun e _ => mul_nonneg zero_le_two (hs0 e)) hcard (by norm_num)) (by norm_num))
  have hpow := natCast_rpow_le_natCast_rpow_sub (#(randomEdges p))
  simp only [mul_assoc, ← mul_sum] at hle
  linarith

/-- The square root of the squared distance for `C = 3/4` and `γ = 1/2 - 10 ^ (-30)`. -/
private theorem sqrt_le_of_le_rate {c D x : ℝ} (hc : 0 ≤ c) (hx : 0 < x)
    (h : D ≤ 2 * c ^ 2 * (3 / 4) ^ 2 * x ^ (2 * (1 / 2 - 1 / 10 ^ 30) - 1 : ℝ) /
      (1 - 2 * (1 / 2 - 1 / 10 ^ 30))) :
    √D ≤ 3 * 10 ^ 15 / 4 * c * x ^ (-(1 / 10 ^ 30) : ℝ) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans_eq ?_⟩
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le,
    show (2 * (1 / 2 - 1 / 10 ^ 30) - 1 : ℝ) = -(1 / 10 ^ 30) * (2 : ℕ) by push_cast; ring]
  ring

variable (T : Type) [Fintype T]

/-- **Approximation by few random hyperedges**, hyperedges of at most `k` members. For every limit
`z` of laws of networks with the terminals `T` and hyperedges of at most `k` members, and every
`N ≥ 1`, some network with hyperedges of at most `k` members has at most `N` random hyperedges, at
most `|T| - 1` sure ones and no others, at most `2 ^ N` hidden vertices, and its law is within
Euclidean distance `(3 * 10 ^ 15 / 4) (|T| choose 2) N ^ (-10 ^ (-30))` of `z`. For `k = 2` these
are the bond networks. The constant is `3 / (2 √(2 (1 - 2 γ)))` with `γ = 1/2 - 10 ^ (-30)`. -/
theorem exists_rank_network_dist_le (k : ℕ) {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ}
    (hz : z ∈ closure (rankLaws T k)) :
    ∃ (r : ℕ) (G : Network (T ⊕ Fin (2 ^ N)) (Fin r)) (p : Fin r → ℝ),
      (∀ e, #(G.members e) ≤ k) ∧ IsBias p ∧ (∀ e, p e ≠ 0) ∧ #(randomEdges p) ≤ N ∧
        #{e | p e = 1} ≤ Fintype.card T - 1 ∧
        √(∑ π, (G.termLaw Sum.inl p π - z π) ^ 2) ≤
          3 * 10 ^ 15 / 4 * (Fintype.card T).choose 2 * (N : ℝ) ^ (-(1 / 10 ^ 30) : ℝ) := by
  obtain ⟨ν, hν, hνz⟩ := exists_sqInfDist_eq (isCompact_randomRankLaws (T := T) k N)
    (randomRankLaws_nonempty T k N) z
  obtain ⟨r, G, p, hG, hp, h0, hpN, h1, rfl⟩ := exists_network_of_mem_randomRankLaws hν
  refine ⟨r, G, p, hG, hp, h0, hpN, h1, sqrt_le_of_le_rate (Nat.cast_nonneg _)
    (by exact_mod_cast hN) ?_⟩
  rw [hνz]
  exact (weightedInfluenceBound_three_quarters T).sqInfDist_randomRankLaws_le_rpow (by norm_num)
    k hN hz

/-- **Approximation by few random hyperedges.** For every limit `z` of laws of networks with the
terminals `T`, and every `N ≥ 1`, some network has at most `N` random hyperedges, at most `|T| - 1`
sure ones and no others, at most `2 ^ N` hidden vertices, and its law is within Euclidean distance
`(3 * 10 ^ 15 / 4) (|T| choose 2) N ^ (-10 ^ (-30))` of `z`. -/
theorem exists_network_dist_le {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ}
    (hz : z ∈ closure (hyperLaws T)) :
    ∃ (r : ℕ) (G : Network (T ⊕ Fin (2 ^ N)) (Fin r)) (p : Fin r → ℝ),
      IsBias p ∧ (∀ e, p e ≠ 0) ∧ #(randomEdges p) ≤ N ∧
        #{e | p e = 1} ≤ Fintype.card T - 1 ∧
        √(∑ π, (G.termLaw Sum.inl p π - z π) ^ 2) ≤
          3 * 10 ^ 15 / 4 * (Fintype.card T).choose 2 * (N : ℝ) ^ (-(1 / 10 ^ 30) : ℝ) := by
  obtain ⟨ν, hν, hνz⟩ := exists_sqInfDist_eq (isCompact_randomHyperLaws (T := T) N)
    (randomHyperLaws_nonempty T N) z
  obtain ⟨r, G, p, hp, h0, hpN, h1, rfl⟩ := exists_network_of_mem_randomHyperLaws hν
  refine ⟨r, G, p, hp, h0, hpN, h1, sqrt_le_of_le_rate (Nat.cast_nonneg _)
    (by exact_mod_cast hN) ?_⟩
  rw [hνz]
  exact (weightedInfluenceBound_three_quarters T).sqInfDist_randomHyperLaws_le_rpow (by norm_num)
    hN hz

/-- **Approximation by few random hyperedges at a power rate** (Theorem 6.1, part 3): there is
`β > 0` such that for every number `n` of terminals some constant `C` bounds the total variation
distance from every law of the closure to the laws of networks of the same class with at most `N`
random hyperedges by `C N ^ (-β)`, for every size `k` of the hyperedges and for hyperedge
networks. -/
theorem exists_tvDist_le_rpow : ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, ∃ C : ℝ,
    (∀ k N : ℕ, 0 < N → ∀ μ ∈ closure (rankLaws (Fin n) k),
      ∃ ν ∈ randomRankLaws (Fin n) k N, tvDist μ ν ≤ C * (N : ℝ) ^ (-β)) ∧
    ∀ N : ℕ, 0 < N → ∀ μ ∈ closure (hyperLaws (Fin n)),
      ∃ ν ∈ randomHyperLaws (Fin n) N, tvDist μ ν ≤ C * (N : ℝ) ^ (-β) := by
  refine ⟨1 / 10 ^ 30, by positivity, fun n => ⟨√(Fintype.card (Setoid (Fin n))) / 2 *
    (3 * 10 ^ 15 / 4 * (Fintype.card (Fin n)).choose 2), ?_⟩⟩
  have key {μ ν : Setoid (Fin n) → ℝ} {c x : ℝ} (h : √(∑ π, (ν π - μ π) ^ 2) ≤ c * x) :
      tvDist μ ν ≤ √(Fintype.card (Setoid (Fin n))) / 2 * c * x := by
    rw [PosetLaws.Laws.tvDist_comm, mul_assoc]
    exact (PosetLaws.Laws.tvDist_le_sqrt_mul ν μ).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  refine ⟨fun k N hN μ hμ => ?_, fun N hN μ hμ => ?_⟩
  · obtain ⟨r, G, p, hG, hp, -, hpN, -, h⟩ := exists_rank_network_dist_le (Fin n) k hN hμ
    exact ⟨_, ⟨_, r, G, p, hG, hp, hpN, rfl⟩, key h⟩
  · obtain ⟨r, G, p, hp, -, hpN, -, h⟩ := exists_network_dist_le (Fin n) hN hμ
    exact ⟨_, ⟨_, r, G, p, hp, hpN, rfl⟩, key h⟩

end Percolation
