/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Defs

/-!
# The base residual tests

The list tests the two reference scales, weak activities, pairs, orientations and losses.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- The seven groups of normalized tests for the neutral and screen bounds. -/
noncomputable def baseResidualList (μ : Setoid (Fin 8) → ℝ) : List ℝ :=
  let ρ := ratioRho μ
  let h := scaleH μ
  [ρ / (massA μ) ^ 100] ++
  ((Finset.univ : Finset (Fin 4)).toList.map fun i =>
    probeHitProb μ (weakProbe i) / h - 1) ++
  (((Finset.univ : Finset (Fin 6)).product Finset.univ).filter (fun p => p.1 < p.2)).toList.map
    (fun p => exactPairProb μ p.1 p.2 / (ρ ^ 2 * h ^ (weakWeight p.1 + weakWeight p.2))) ++
  ((Finset.univ : Finset (Fin 4)).toList.map fun i =>
    (orientedRow μ {i} ∅ + orientedRow μ ∅ {i} - probeHitProb μ (weakProbe i) / h) ^ 2 / ρ) ++
  (((Finset.univ : Finset (Fin 4)).product Finset.univ).filter (fun p => p.1 < p.2)).toList.map
    (fun p => orientedRow μ {p.1, p.2} ∅ + orientedRow μ {p.1} {p.2} +
      orientedRow μ {p.2} {p.1} + orientedRow μ ∅ {p.1, p.2} - 1) ++
  (((Finset.univ : Finset (Fin 4)).product Finset.univ).filter (fun p => p.1 < p.2)).toList.map
    (fun p => leftRow μ {p.1, p.2} - leftRow μ {p.1} * leftRow μ {p.2} -
      middleRow μ {p.1, p.2}) ++
  ((Finset.univ : Finset (Fin 4)).toList.map fun i =>
    weakLoss μ i - screenRow μ i ∅ ∅)

/-- A bound on the entire list gives the hypotheses for both comparison theorems. -/
theorem weakHyp_of_baseResidualList_le {μ : Setoid (Fin 8) → ℝ} {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1)
    (hO : 0 < massO μ) (hA : 0 < massA μ) (hZ : massZ μ = 0)
    (hD : ∀ e ∈ baseResidualList μ, |e| ≤ y ^ 2) :
    WeakHyp μ y ∧ ∀ i : Fin 4, weakLoss μ i - screenRow μ i ∅ ∅ ≤ 2 * y := by
  have hy : y ^ 2 ≤ y := by simpa only [sq] using mul_le_of_le_one_right hy0.le hy1.le
  have hρ := ratioRho_pos hA hO
  have hh := scaleH_pos hA hO
  simp only [baseResidualList, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
    List.not_mem_nil, false_implies, forall_const, and_true, Finset.mem_toList,
    mem_filter, mem_univ] at hD
  obtain ⟨⟨⟨⟨⟨⟨hfast, hhit⟩, hpair⟩, hsat⟩, hsum⟩, hcov⟩, hloss⟩ := hD
  refine ⟨⟨hy0, hy1, hO, hA, hZ, ?_, fun i => (hhit i).trans hy, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (div_le_iff₀ (pow_pos hA 100)).mp ((le_abs_self _).trans hfast)
  · intro i j hij
    have hd := mul_pos (sq_pos_of_pos hρ) (pow_pos hh (weakWeight i + weakWeight j))
    rw [mul_assoc, ← div_le_iff₀ hd]
    have hcap : y ^ 2 ≤ if weakWeight i = 1 ∧ weakWeight j = 1 then y else 4 := by
      split
      · exact hy
      · exact hy.trans (hy1.le.trans (by norm_num))
    refine (le_abs_self _).trans (le_trans ?_ hcap)
    rcases hij.lt_or_gt with h | h
    · exact hpair (i, j) ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩
    · rw [show exactPairProb μ i j = exactPairProb μ j i by
            simp only [exactPairProb, exactPairEvent, pair_comm (probeIdx i)],
          add_comm (weakWeight i)]
      exact hpair (j, i) ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩
  · intro i
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact ((div_le_iff₀ hρ).mp ((le_abs_self _).trans (hsat i))).trans
      (mul_le_of_le_one_left hρ.le (hy.trans hy1.le))
  · intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact (hsum (i, j) ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩).trans hy
    · rw [pair_comm i j, add_right_comm _ (orientedRow μ {i} {j})]
      exact (hsum (j, i) ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩).trans hy
  · intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact (hcov (i, j) ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩).trans hy
    · rw [pair_comm i j, mul_comm (leftRow μ {i})]
      exact (hcov (j, i) ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩).trans hy
  · intro i
    exact (le_abs_self _).trans ((hloss i).trans (hy.trans (le_mul_of_one_le_left hy0.le
      (by norm_num))))

end Percolation.BondChain
