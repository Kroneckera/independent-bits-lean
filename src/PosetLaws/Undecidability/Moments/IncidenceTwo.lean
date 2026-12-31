/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Quadratic
public import PosetLaws.Undecidability.Moments.Transfer
public import PosetLaws.Undecidability.Moments.Padding

/-!
# From quadratics on bounded functions to incidence degree two

A homogeneous quadratic `Q` in the moments of `34` functions with values in `[0, 1]` becomes the
polynomial `incidenceReduction n Q = padPoly 2 (transferPoly incGadget incGadgetErr Q)` of incidence
degree two in the moments of `n ≥ 68` nonnegative functions (GUIDE.md §10). The mask correction with
the incidence-two gadget, `u_S ∏_{i ∉ S} h_i · u_T ∏_{i ∉ T} h_i`, needs no disjointness, so no
second copy, and gives `68 = 2 · 34` functions; two copies of each singleton block pad it to `n`.
`Q` is valid for functions with values in `[0, 1]` exactly if its image is valid for nonnegative
functions (`valid_incidenceReduction_iff`), and the map is primitive recursive.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

/-- The reduction from homogeneous quadratics on `34` functions to polynomials of incidence
degree two on `n` functions. -/
def incidenceReduction (n : ℕ) (Q : MomentPoly 34) : MomentPoly n :=
  padPoly 2 (transferPoly incGadget incGadgetErr Q)

theorem hasIncidenceDegree_incidenceReduction {n : ℕ} (hn : 68 ≤ n) (Q : MomentPoly 34) :
    (incidenceReduction n Q).HasIncidenceDegree 2 :=
  (hasIncidence_padPoly (by omega) (hasIncidence_transferPoly (adm := fun _ _ => True)
    (fun S T _ => hasIncidence_incGadget S T) (fun S T _ => hasIncidence_incGadgetErr S T)
    fun _ _ => trivial)).hasIncidenceDegree

theorem valid_incidenceReduction_iff {n : ℕ} (hn : 68 ≤ n) {Q : MomentPoly 34}
    (hQ : Q.IsHomogeneous 2) :
    (incidenceReduction n Q).Valid (momentSet n) ↔ Q.Valid (boundedMomentSet 34) := by
  rw [incidenceReduction, valid_padPoly_iff (by omega),
    valid_transferPoly_iff isPairGadget_inc hQ fun _ _ => trivial]

theorem primrec_incidenceReduction (n : ℕ) : Primrec (incidenceReduction n) :=
  (primrec_padPoly 2).comp (primrec_transferPoly _ _)

end PosetLaws.Undecidability
