/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Jensen
public import Percolation.Influence.HyperedgeClock.Main

/-!
# The influences of the fair edges on a connection

Source: *Monotone Functions of Independent Bits*, the chapter on the influences of a connection.

In a network the influences of `m` fair hyperedges on the event that two vertices are joined sum to
at most `(3/2) m ^ (1/2 - 10 ^ (-6))`, whatever the probabilities of the other hyperedges are.
The bound is imported from `Percolation.Influence.HyperedgeClock.Main`; it interpolates the power
bound `e ^ 60 m ^ (49975 / 100000)` for fair hyperedges with the trivial bound `√m`.

* `sum_influence_le_of_forall_pinned`: a bound for the influences of a set `S` of fair coordinates
  that holds if the other coordinates are pinned holds for all probabilities of the others.
* `Network.sum_influence_le_three_halves_mul_rpow`: the bound for a set `S` of fair hyperedges,
  imported from `Percolation.Influence.HyperedgeClock.Main`.
* `Network.sum_two_mul_min_mul_influence_le_rpow`: for all probabilities, with
  `sₑ = min (pₑ, 1 - pₑ)`, `∑ₑ 2 sₑ Iₑ ≤ (3/2) (∑ₑ 2 sₑ) ^ (1/2 - 10 ^ (-6))`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

universe u v

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pinning the other coordinates.** Let the coordinates of `S` be fair and the others have any
probabilities. If the influences of the coordinates of `S` sum to at most `c` whenever the other
coordinates are pinned to `0` or `1`, then they sum to at most `c`: the influences at `p` are the
means of the influences after the states outside `S` are fixed. -/
theorem sum_influence_le_of_forall_pinned {p : ι → ℝ} (hp : IsBias p) {S : Finset ι}
    (hS : ∀ i ∈ S, p i = 1 / 2) (f : (ι → Bool) → ℝ) {c : ℝ}
    (h : ∀ q : ι → ℝ, (∀ i, q i = 0 ∨ q i = 1 / 2 ∨ q i = 1) → randomEdges q = S →
      ∑ i ∈ randomEdges q, influence q f i ≤ c) :
    ∑ i ∈ S, influence p f i ≤ c := by
  let q (x : ι → Bool) : ι → ℝ := Sᶜ.piecewise (fun j => bitInd (x j)) p
  have hin : ∀ x, ∀ i ∈ S, q x i = 1 / 2 := fun x i hi =>
    (piecewise_eq_of_notMem _ _ _ (by simpa using hi)).trans (hS i hi)
  have hout : ∀ x, ∀ i ∉ S, q x i = 0 ∨ q x i = 1 := fun x i hi => by
    rw [show q x i = bitInd (x i) from piecewise_eq_of_mem _ _ _ (by simpa using hi)]
    cases x i <;> simp
  have hR : ∀ x, randomEdges (q x) = S := fun x => by
    ext i
    rw [mem_randomEdges]
    by_cases hi : i ∈ S
    · norm_num [hi, hin x i hi]
    · rcases hout x i hi with h | h <;> simp [hi, h]
  calc ∑ i ∈ S, influence p f i
      = bernExp p fun x => ∑ i ∈ S, influence (q x) f i := by
        rw [bernExp_finset_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [influence, ← bernExp_condOn p Sᶜ]
        exact bernExp_congr _ fun x => condOn_eq_bernExp_piecewise _ _ _ _
    _ ≤ bernExp p fun _ => c := bernExp_mono hp fun x => by
        have := h (q x) (fun i => ?_) (hR x)
        · rwa [hR] at this
        by_cases hi : i ∈ S
        · exact .inr (.inl (hin x i hi))
        · exact (hout x i hi).imp_right .inr
    _ = c := bernExp_const _ _

end Cube

namespace Network

variable {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **The weighted influences on a connection.** For all probabilities, with
`sₑ = min (pₑ, 1 - pₑ)`, the influences of the hyperedges on the event that `x` and `y` are joined
satisfy `∑ₑ 2 sₑ Iₑ ≤ (3/2) (∑ₑ 2 sₑ) ^ (1/2 - 10 ^ (-6))`. -/
theorem sum_two_mul_min_mul_influence_le_rpow {p : E → ℝ} (hp : IsBias p) (x y : V) :
    ∑ e, 2 * min (p e) (1 - p e) * influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      3 / 2 * (∑ e, 2 * min (p e) (1 - p e)) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) := by
  have h := sum_fairProb_mul_influence p ({ω | G.conn ω x y}.indicator 1)
  simp only [fairProb_apply] at h
  rw [h]
  have hq := isBias_fairProb hp
  have hγ : (0 : ℝ) ≤ 1 / 2 - 1 / 10 ^ 6 := by norm_num
  calc _ ≤ bernExp (fairProb p) fun σ =>
          3 / 2 * (∑ i, bitInd (σ i)) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) := by
        refine bernExp_mono hq fun σ => ?_
        refine (G.sum_influence_le_three_halves_mul_rpow (isBias_fairBias p σ)
          (fun e he => fairBias_of_true (by simpa using he)) x y).trans_eq ?_
        congr 2
        simp [bitInd]
    _ ≤ 3 / 2 * (bernExp (fairProb p) fun σ => ∑ i, bitInd (σ i)) ^
          (1 / 2 - 1 / 10 ^ 6 : ℝ) := by
        rw [bernExp_const_mul]
        gcongr
        exact bernExp_rpow_le_rpow hq (fun σ => sum_nonneg fun i _ => bitInd_nonneg _) hγ
          (by norm_num)
    _ = _ := by
        rw [bernExp_finset_sum]
        simp only [bernExp_bit, fairProb_apply]

end Network

end Percolation
