/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Algebra
public import Percolation.Law.Transform
public import Percolation.ThreePoint.Defs
public import Percolation.Tools.Order.FreeClassCount

/-!
# Separation of terminals from separation of many points

Outline: `GUIDE.md` §3.8.

Let `Z` be a finite set of points of a random network, let `μ` be the law of the partition of `Z`
into joined points, and let `F π = lawProb μ (Set.Iic π)` be the probability that no two points of
different classes of the partition `π` are joined. These numbers are easy to calculate: if the
network consists of parts that have only points of `Z` in common, then `F π` is a product with one
factor for each part (`lawProb_Iic_lawJoin`). For terminals `t : T → Z` this file goes back from the
numbers `F π` to the probability that no two terminals of different classes of a given partition `τ`
of the terminals are joined:

* `lawProb_comap_le_eq_sum`: it is the sum of `colourWeight k ℓ * F π` over all partitions `π` of
  `Z` that induce `τ` on the terminals, where `k` is the number of classes of `τ` and `ℓ` the number
  of classes of `π` without a terminal.
* `Network.termLaw_bot_eq_sum`, `Network.isolProb_termLaw_eq_sum`: for three terminals of a network
  with independent hyperedges the probability that no two of them are joined is the sum of
  `(-1) ^ ℓ (ℓ + 1)! F π` over the `π` with three terminals in three classes, and the probability
  that the terminal `i` is joined to none of the others is the sum of `(-1) ^ ℓ ℓ! F π` over the `π`
  with the two other terminals in one class and `i` in another one.
-/

@[expose] public section

open Finset Setoid BernoulliCube
open scoped Percolation.Partitions

namespace Percolation

variable {T Z : Type*}

/-- **Counting with colours.** Let `μ` be a law of partitions of a finite set `Z` with terminals
`t : T → Z`, and let `τ` be a partition of the terminals with `k` classes. The probability that no
two terminals of different classes of `τ` are joined is the sum over the partitions `π` of `Z` that
induce `τ` on the terminals of `colourWeight k ℓ`, where `ℓ` is the number of classes of `π` without
a terminal, times the probability that no two points of different classes of `π` are joined. -/
theorem lawProb_comap_le_eq_sum [Finite Z] (μ : Setoid Z → ℝ) (t : T → Z) (τ : Setoid T) :
    lawProb μ {σ | σ.comap t ≤ τ} = ∑ π : Setoid Z with π.comap t = τ,
      colourWeight (Nat.card (Quotient τ)) (π.freeCount t) * lawProb μ (Set.Iic π) := by
  classical
  simp only [lawProb_def, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have h1 : ∀ π : Setoid Z, (colourWeight (Nat.card (Quotient τ)) (π.freeCount t) : ℝ) *
      (Set.Iic π).indicator μ σ =
        if σ ≤ π then (colourWeight (Nat.card (Quotient τ)) (π.freeCount t) : ℝ) * μ σ else 0 :=
    fun π => by simp [Set.indicator_apply]
  simp only [h1]
  rw [← sum_filter, filter_filter, ← sum_mul, ← Int.cast_sum]
  by_cases hσ : σ.comap t ≤ τ
  · have h2 := sum_colourWeight_freeCount_of_le t hσ
    rw [filter_congr fun π _ => and_comm (a := σ ≤ π)] at h2
    rw [Set.indicator_of_mem hσ, h2, Int.cast_one, one_mul]
  · rw [Set.indicator_of_notMem hσ, sum_eq_zero fun π hπ => ?_, Int.cast_zero, zero_mul]
    obtain ⟨-, hπ, hle⟩ := mem_filter.1 hπ
    exact absurd (hπ ▸ fun x y h => hle h) hσ

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- **Three terminals, none joined.** Let `Z` be a finite set of points of a network whose
hyperedges are open independently, with three terminals `t 0, t 1, t 2` among them. The probability
that no two terminals are joined is the sum over the partitions `π` of `Z` with the terminals in
three different classes of `(-1) ^ ℓ * (ℓ + 1)!` times the probability that no two points of
different classes of `π` are joined, where `ℓ` is the number of classes without a terminal. -/
theorem Network.termLaw_bot_eq_sum [Finite Z] (G : Network V E) (z : Z → V) (t : Fin 3 → Z)
    (p : E → ℝ) : G.termLaw (z ∘ t) p ⊥ = ∑ π : Setoid Z with π.comap t = ⊥,
      (-1 : ℝ) ^ π.freeCount t * (π.freeCount t + 1).factorial *
        bernProb p {ω | G.termPartition z ω ≤ π} := by
  have hk : Nat.card (Quotient (⊥ : Setoid (Fin 3))) = 3 := by
    rw [← Nat.card_eq_of_bijective (Quotient.mk ⊥) ⟨fun _ _ h => Quotient.exact h,
      Quotient.mk_surjective⟩, Nat.card_fin]
  have h := lawProb_comap_le_eq_sum (G.termLaw z p) t ⊥
  simp only [hk, colourWeight_three, lawProb_termLaw, Set.mem_ofPred_eq, le_bot_iff,
    Set.mem_Iic] at h
  push_cast at h
  exact h

/-- **Three terminals, one isolated.** In the situation of `Network.termLaw_bot_eq_sum` the
probability that the terminal `t i` is joined to none of the two others is the sum over the
partitions `π` of `Z` with the two other terminals in one class and `t i` in another one of
`(-1) ^ ℓ * ℓ!` times the probability that no two points of different classes of `π` are joined. -/
theorem Network.isolProb_termLaw_eq_sum [Finite Z] (G : Network V E) (z : Z → V) (t : Fin 3 → Z)
    (p : E → ℝ) (i : Fin 3) :
    isolProb (G.termLaw (z ∘ t) p) i = ∑ π : Setoid Z with π.comap t = alone i,
      (-1 : ℝ) ^ π.freeCount t * (π.freeCount t).factorial *
        bernProb p {ω | G.termPartition z ω ≤ π} := by
  have hk : Nat.card (Quotient (alone i)) = 2 := by
    have hker : alone i = ker fun x : Fin 3 => decide (x = i) := Setoid.ext fun x y => by
      rw [alone_rel, ker_def]
      grind
    have hsurj : Function.Surjective fun x : Fin 3 => decide (x = i) :=
      (by decide : ∀ (i : Fin 3) (b : Bool), ∃ x : Fin 3, decide (x = i) = b) i
    rw [hker, Nat.card_congr (quotientKerEquivOfSurjective _ hsurj), Nat.card_eq_fintype_card,
      Fintype.card_bool]
  have h := lawProb_comap_le_eq_sum (G.termLaw z p) t (alone i)
  simp only [hk, colourWeight_two, lawProb_termLaw, Set.mem_ofPred_eq, Set.mem_Iic] at h
  push_cast at h
  rw [isolProb_eq_lawProb_Iic, lawProb_termLaw]
  exact h

end Percolation
