/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Quadratic
public import PosetLaws.Undecidability.Moments.TwoCopies
public import PosetLaws.Undecidability.Moments.Padding

/-!
# From quadratics on bounded functions to partition polynomials

A homogeneous quadratic `Q` in the moments of `34` functions with values in `[0, 1]` becomes the
partition polynomial
`partitionReduction m Q = padPoly 1 (transferPoly partGadget partGadgetErr (twoCopies Q))` in the
moments of `m ≥ 136` nonnegative functions (`isPartition_partitionReduction`, GUIDE.md §10). The two
copies make the pairs disjoint, the mask correction makes it a partition polynomial on
`136 = 4 · 34` functions, and singleton blocks pad it to `m`. Each step keeps validity
(`valid_twoCopies_iff`, `valid_transferPoly_iff`, `valid_padPoly_iff`), so `Q` is valid for
functions with values in `[0, 1]` exactly if its image is valid for nonnegative functions
(`valid_partitionReduction_iff`). The map is primitive recursive (`primrec_partitionReduction`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-- The reduction from homogeneous quadratics on `34` functions to partition polynomials on
`m` functions. -/
def partitionReduction (m : ℕ) (Q : MomentPoly 34) : MomentPoly m :=
  padPoly 1 (transferPoly partGadget partGadgetErr (twoCopies Q))

theorem isPartition_partitionReduction {m : ℕ} (hm : 136 ≤ m) (Q : MomentPoly 34) :
    (partitionReduction m Q).IsPartition :=
  hasIncidence_padPoly (by omega) (hasIncidence_transferPoly (adm := fun S T => Disjoint S T)
    (fun _ _ hST => isPartition_partGadget hST) (fun _ _ hST => isPartition_partGadgetErr hST)
    (disjoint_pairOf_twoCopies Q))

theorem valid_partitionReduction_iff {m : ℕ} (hm : 136 ≤ m) {Q : MomentPoly 34}
    (hQ : Q.IsHomogeneous 2) :
    (partitionReduction m Q).Valid (momentSet m) ↔ Q.Valid (boundedMomentSet 34) := by
  rw [partitionReduction, valid_padPoly_iff (by omega),
    valid_transferPoly_iff isPairGadget_part (isHomogeneous_twoCopies Q)
      (disjoint_pairOf_twoCopies Q), valid_twoCopies_iff hQ]

theorem primrec_partitionReduction (m : ℕ) : Primrec (partitionReduction m) :=
  (primrec_padPoly 1).comp ((primrec_transferPoly _ _).comp primrec_twoCopies)

end PosetLaws.Undecidability
