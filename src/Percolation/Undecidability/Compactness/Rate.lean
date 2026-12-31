/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.SeriesTail
public import Percolation.Undecidability.Compactness.Removal

/-!
# The distance to the laws with few random hyperedges

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1. Source: *Monotone Functions of Independent Bits*, the chapter on the influences
of a connection.

Let `d_m` be the Euclidean distance from a limit `z` of laws of a class to its laws with at most `m`
random hyperedges, and let `M m` bound the weighted influences (`WeightedInfluenceBound`). The
removal of one random hyperedge gives `d_m² ≤ d_{m+1}² + 2 (n choose 2) ² (M (m + 1) / (m + 1)) ²`,
and `d_m` takes arbitrarily small values because every law of the class has finitely many random
hyperedges. So `d_N²` is at most the sum of the steps beyond `N`.

* `exists_sqInfDist_randomRankLaws_lt`, `exists_sqInfDist_randomHyperLaws_lt`: `d_m` takes
  arbitrarily small values.
* `WeightedInfluenceBound.sqInfDist_randomRankLaws_le_tsum`,
  `WeightedInfluenceBound.sqInfDist_randomHyperLaws_le_tsum`: the sum of the steps.
* `WeightedInfluenceBound.sqInfDist_randomRankLaws_le_rpow`,
  `WeightedInfluenceBound.sqInfDist_randomHyperLaws_le_rpow`: the rate `N ^ (2 γ - 1)` for the
  bound `M m = C m ^ γ` with `γ < 1 / 2`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Density of the laws with few random hyperedges -/

section Density

variable {T : Type*} [Finite T]

/-- A point of the closure of the laws of hyperedges of at most `k` members is arbitrarily close to
the laws with at most `M` random hyperedges, for `M` large. -/
theorem exists_sqInfDist_randomRankLaws_lt {k : ℕ} {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (rankLaws T k)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ M, N ≤ M ∧ sqInfDist (randomRankLaws T k M) μ < ε := by
  obtain ⟨ν, ⟨h, m, G, p, hG, hp, rfl⟩, hν⟩ := exists_sum_sq_lt_of_mem_closure hμ hε
  refine ⟨max N (randomEdges p).card, le_max_left _ _, (sqInfDist_le ?_ μ).trans_lt hν⟩
  exact ⟨h, m, G, p, hG, hp, le_max_right _ _, rfl⟩

/-- A point of the closure of the laws of hyperedge networks is arbitrarily close to the laws
with at most `M` random hyperedges, for `M` large. -/
theorem exists_sqInfDist_randomHyperLaws_lt {μ : Setoid T → ℝ} (hμ : μ ∈ closure (hyperLaws T))
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ M, N ≤ M ∧ sqInfDist (randomHyperLaws T M) μ < ε := by
  obtain ⟨ν, ⟨h, m, G, p, hp, rfl⟩, hν⟩ := exists_sum_sq_lt_of_mem_closure hμ hε
  refine ⟨max N (randomEdges p).card, le_max_left _ _, (sqInfDist_le ?_ μ).trans_lt hν⟩
  exact ⟨h, m, G, p, hp, le_max_right _ _, rfl⟩

end Density

/-! ### The sum of the steps -/

namespace WeightedInfluenceBound

variable {T : Type*} [Fintype T] {M : ℕ → ℝ} {C γ : ℝ}

/-- **The distance to the laws with `N` random hyperedges** of at most `k` members, for a limit `z`
of laws of such networks: `dist² ≤ 2 (|T| choose 2) ² ∑_{m > N} (M m / m) ²`. -/
theorem sqInfDist_randomRankLaws_le_tsum (hI : WeightedInfluenceBound T M)
    (hM : Summable fun m : ℕ => (M m / m) ^ 2) (k N : ℕ)
    {z : Setoid T → ℝ} (hz : z ∈ closure (rankLaws T k)) :
    sqInfDist (randomRankLaws T k N) z ≤ ∑' m : ℕ,
      if N < m then 2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M m / m) ^ 2 else 0 :=
  le_tsum_ite_of_step_of_frequently_lt (fun m => by positivity) (hM.mul_left _)
    (fun m => hI.sqInfDist_randomRankLaws_le_choose k m z)
    (fun _ hε M' => exists_sqInfDist_randomRankLaws_lt hz hε M') N

/-- **The distance to the laws with `N` random hyperedges**, for a limit `z` of laws of hyperedge
networks: `dist² ≤ 2 (|T| choose 2) ² ∑_{m > N} (M m / m) ²`. -/
theorem sqInfDist_randomHyperLaws_le_tsum (hI : WeightedInfluenceBound T M)
    (hM : Summable fun m : ℕ => (M m / m) ^ 2) (N : ℕ)
    {z : Setoid T → ℝ} (hz : z ∈ closure (hyperLaws T)) :
    sqInfDist (randomHyperLaws T N) z ≤ ∑' m : ℕ,
      if N < m then 2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * (M m / m) ^ 2 else 0 :=
  le_tsum_ite_of_step_of_frequently_lt (fun m => by positivity) (hM.mul_left _)
    (fun m => hI.sqInfDist_randomHyperLaws_le_choose m z)
    (fun _ hε M' => exists_sqInfDist_randomHyperLaws_lt hz hε M') N

/-- `(C m ^ γ / m) ² = C ² m ^ (2 γ - 2)`. -/
private theorem sq_mul_rpow_div {C γ : ℝ} (m : ℕ) :
    (C * ((m + 1 : ℕ) : ℝ) ^ γ / (m + 1 : ℕ)) ^ 2 = C ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * γ - 2) := by
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  rw [mul_div_assoc, mul_pow, div_pow, ← Real.rpow_mul_natCast hm.le, Real.rpow_sub hm,
    mul_comm 2 γ, Nat.cast_ofNat, Real.rpow_ofNat]

/-- **The rate for hyperedges of at most `k` members**: if the weighted influences on a connection
sum to at most `C m ^ γ` with `γ < 1 / 2`, every limit of laws has squared distance at most
`2 (|T| choose 2) ² C ² N ^ (2 γ - 1) / (1 - 2 γ)` from the laws with at most `N ≥ 1` random
hyperedges. -/
theorem sqInfDist_randomRankLaws_le_rpow (hI : WeightedInfluenceBound T fun m => C * (m : ℝ) ^ γ)
    (hγ : γ < 1 / 2) (k : ℕ) {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ}
    (hz : z ∈ closure (rankLaws T k)) :
    sqInfDist (randomRankLaws T k N) z ≤
      2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * C ^ 2 * (N : ℝ) ^ (2 * γ - 1) / (1 - 2 * γ) := by
  refine le_of_step_of_frequently_lt (f := fun m => sqInfDist (randomRankLaws T k m) z) hγ
    (by positivity) (fun m => ?_)
    (fun _ hε M => exists_sqInfDist_randomRankLaws_lt hz hε M) hN
  refine (hI.sqInfDist_randomRankLaws_le_choose
    k m z).trans_eq ?_
  rw [sq_mul_rpow_div]
  ring

/-- **The rate for hyperedge networks**: if the weighted influences on a connection sum to at most
`C m ^ γ` with `γ < 1 / 2`, every limit of laws has squared distance at most
`2 (|T| choose 2) ² C ² N ^ (2 γ - 1) / (1 - 2 γ)` from the laws with at most `N ≥ 1` random
hyperedges. -/
theorem sqInfDist_randomHyperLaws_le_rpow (hI : WeightedInfluenceBound T fun m => C * (m : ℝ) ^ γ)
    (hγ : γ < 1 / 2) {N : ℕ} (hN : 0 < N) {z : Setoid T → ℝ} (hz : z ∈ closure (hyperLaws T)) :
    sqInfDist (randomHyperLaws T N) z ≤
      2 * ((Fintype.card T).choose 2 : ℝ) ^ 2 * C ^ 2 * (N : ℝ) ^ (2 * γ - 1) / (1 - 2 * γ) := by
  refine le_of_step_of_frequently_lt (f := fun m => sqInfDist (randomHyperLaws T m) z) hγ
    (by positivity) (fun m => ?_)
    (fun _ hε M => exists_sqInfDist_randomHyperLaws_lt hz hε M) hN
  refine (hI.sqInfDist_randomHyperLaws_le_choose
    m z).trans_eq ?_
  rw [sq_mul_rpow_div]
  ring

end WeightedInfluenceBound

end Percolation
