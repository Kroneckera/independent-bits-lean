/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.DoubledLadder.Law
public import Percolation.FourPoint.Statements

/-!
# Four hyperedges with three members: the four-point inequality fails

Outline: `GUIDE.md` §9.8. Source: the scope of the four-point inequality in the catalog,
chapter 4 (where the two ends of an edge are used).

The network on the four terminals `0, 1, 2, 3` whose four hyperedges are the four triples never
has a crossing: if `0 ≁ 1`, no triple that contains both `0` and `1` is open, and the two other
triples cannot both be open, so `0` or `1` is isolated. With fair hyperedges every state has
probability `1 / 16`; `0 ∼ 1` and `2 ∼ 3` hold in `13` states each and together in `11`, so
`v = 11 / 16 - (13 / 16) ^ 2 = 7 / 256 > 0 = ε`.

* `hyperedgeFourPointFails`: the statement `HyperedgeFourPointFails`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-- The network on four vertices whose four hyperedges are the four triples. -/
def tripleNetwork : Network (Fin 4) (Fin 4) :=
  ⟨fun i => univ.erase i⟩

/-- No state of the four triples has a crossing. -/
theorem not_isCrossing_tripleNetwork (ω : Fin 4 → Bool) :
    ¬IsCrossing (tripleNetwork.conn ω) 0 1 2 3 := by
  revert ω
  unfold IsCrossing
  decide

/-- **The four-point inequality fails for hyperedges with three members**: the four triples never
give a crossing, and with fair hyperedges `v = 7 / 256`. -/
theorem hyperedgeFourPointFails : HyperedgeFourPointFails := by
  refine ⟨fun {p} _ => ?_, ?_⟩
  · have h : {ω : Fin 4 → Bool | IsCrossing (tripleNetwork.conn ω) 0 1 2 3} = ∅ :=
      Set.eq_empty_of_forall_notMem not_isCrossing_tripleNetwork
    exact h ▸ bernProb_empty p
  · change bernCov (fun _ => 1 / 2) ({ω | tripleNetwork.conn ω 0 1}.indicator 1)
      ({ω | tripleNetwork.conn ω 2 3}.indicator 1) = 7 / 256
    rw [bernCov_indicator_one]
    change bernProb _ {ω | tripleNetwork.conn ω 0 1 ∧ tripleNetwork.conn ω 2 3} -
      bernProb _ {ω | tripleNetwork.conn ω 0 1} * bernProb _ {ω | tripleNetwork.conn ω 2 3} = _
    rw [bernProb_half, bernProb_half, bernProb_half]
    have h₁ : #{x : Fin 4 → Bool | x ∈ {ω | tripleNetwork.conn ω 0 1 ∧
        tripleNetwork.conn ω 2 3}} = 11 := by decide
    have h₂ : #{x : Fin 4 → Bool | x ∈ {ω | tripleNetwork.conn ω 0 1}} = 13 := by decide
    have h₃ : #{x : Fin 4 → Bool | x ∈ {ω | tripleNetwork.conn ω 2 3}} = 13 := by decide
    rw [h₁, h₂, h₃, Fintype.card_fin]
    norm_num

end Percolation
