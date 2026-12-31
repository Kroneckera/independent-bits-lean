/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Convexity
public import Percolation.Network.Executable

/-!
# The mean number of clusters is not convex for hyperedges with three members

Outline: `GUIDE.md` §12.7.

Take three vertices, the three pairs with the rates `r₀, r₁, r₂`, and the triple with the rate `r₃`.
The mean number of open clusters is
`1 + exp (-(r₀ + r₁ + r₃)) + exp (-(r₀ + r₂ + r₃)) + exp (-(r₁ + r₂ + r₃)) - exp (-∑ rᵢ)`. It is not
convex on the segment from the rates `(0, 0, 0, c)` to `(c, c, c, 0)` for `c = 2 log (5 / 4)`. So
the hypothesis of `Network.IsBond.convexOn_meanClusters` that all hyperedges are bonds is needed.

* `Network.exists_not_convexOn_meanClusters`: the counterexample.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

/-- The three pairs and the triple on three vertices. -/
private def pairsAndTriple : Network (Fin 3) (Fin 4) where
  members := ![{0, 1}, {0, 2}, {1, 2}, univ]

/-- The number of clusters of `pairsAndTriple`, by inclusion and exclusion. -/
private theorem numClusters_pairsAndTriple (ω : Fin 4 → Bool) :
    (pairsAndTriple.numClusters ω : ℝ) = 1 + (if ∀ i ∈ ({0, 1, 3} : Finset (Fin 4)), ω i = false
      then 1 else 0) + (if ∀ i ∈ ({0, 2, 3} : Finset (Fin 4)), ω i = false then 1 else 0) +
      (if ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)), ω i = false then 1 else 0) -
      (if ∀ i ∈ (univ : Finset (Fin 4)), ω i = false then 1 else 0) := by
  have h : (pairsAndTriple.numClusters ω : ℤ) = 1 +
      (if ∀ i ∈ ({0, 1, 3} : Finset (Fin 4)), ω i = false then 1 else 0) +
      (if ∀ i ∈ ({0, 2, 3} : Finset (Fin 4)), ω i = false then 1 else 0) +
      (if ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)), ω i = false then 1 else 0) -
      (if ∀ i ∈ (univ : Finset (Fin 4)), ω i = false then 1 else 0) := by
    rw [numClusters, Nat.card_eq_fintype_card]
    revert ω
    decide
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  exact h'

/-- The mean number of clusters of `pairsAndTriple` as a function of the rates. -/
private theorem meanClusters_pairsAndTriple (r : Fin 4 → ℝ) :
    pairsAndTriple.meanClusters (rateBias r) = 1 + Real.exp (-(r 0 + r 1 + r 3)) +
      Real.exp (-(r 0 + r 2 + r 3)) + Real.exp (-(r 1 + r 2 + r 3)) -
      Real.exp (-(r 0 + r 1 + r 2 + r 3)) := by
  have h : ∀ J : Finset (Fin 4), bernExp (rateBias r)
      (fun ω => if ∀ i ∈ J, ω i = false then 1 else 0) = Real.exp (-∑ i ∈ J, r i) := fun J => by
    rw [bernExp_ite_one, bernProb_rateBias_forall_mem_false]
  rw [meanClusters, bernExp_congr _ numClusters_pairsAndTriple, bernExp_sub, bernExp_add,
    bernExp_add, bernExp_add, bernExp_const, h, h, h, h, Fin.sum_univ_four,
    sum_insert (by decide), sum_pair (by decide), sum_insert (by decide), sum_pair (by decide),
    sum_insert (by decide), sum_pair (by decide)]
  simp only [add_assoc]

/-- **Convexity fails for hyperedges with three members**: for the three pairs and the triple on
three vertices, the mean number of clusters is not a convex function of the rates. -/
theorem exists_not_convexOn_meanClusters : ∃ G : Network (Fin 3) (Fin 4),
    ¬ConvexOn ℝ (Set.Ici 0) fun r : Fin 4 → ℝ => G.meanClusters (rateBias r) := by
  refine ⟨pairsAndTriple, fun h => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.log (5 / 4) := ⟨_, rfl⟩
  have hc₀ : 0 ≤ 2 * c := by
    rw [hc]
    exact mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))
  have hexp : ∀ n : ℕ, Real.exp (-(n * c)) = (4 / 5) ^ n := fun n => by
    rw [← mul_neg, Real.exp_natCast_mul, hc, Real.exp_neg, Real.exp_log (by norm_num), inv_div]
  -- the rates move from the triple to the three pairs
  have hmid := h.2 (show ![0, 0, 0, 2 * c] ∈ Set.Ici 0 from fun i => by
      fin_cases i <;> simp [hc₀]) (show ![2 * c, 2 * c, 2 * c, 0] ∈ Set.Ici 0 from fun i => by
      fin_cases i <;> simp [hc₀]) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [meanClusters_pairsAndTriple, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val, mul_zero, zero_add, add_zero] at hmid
  have h2 := hexp 2
  have h3 := hexp 3
  have h4 := hexp 4
  have h6 := hexp 6
  push_cast at h2 h3 h4 h6
  ring_nf at hmid h2 h3 h4 h6
  rw [h2, h3, h4, h6] at hmid
  norm_num at hmid

end Percolation.Network
