/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Bond.Main
public import Percolation.Undecidability.Decidable.PairValidity.Main
public import Percolation.Undecidability.Definability.BondNotSemialgebraic
public import Percolation.Undecidability.Lattice.Main
public import Percolation.Undecidability.Pair.BondMain
public import Percolation.Undecidability.Pair.SiteMain
public import Percolation.Undecidability.Reduction.Main
public import Percolation.Undecidability.Site.SmallDefinable
public import Percolation.Undecidability.Statements

/-!
# Proofs of the statements on computability, undecidability and definability

Outline: `GUIDE.md` §10.10.

Assembles the proofs of the propositions in `Percolation.Undecidability.Statements`, with names and
types matching `PercolationChallenge.lean` and `comparator.json`. The two undecidability theorems
for hub networks are instances of the explicit reductions from equations
(`Undecidability/Reduction/Main`): for equations in nine unknowns and in `58` unknowns.
`lawSpacesComputablyCompact` is proved in its own module, from the explicit influence bound
(`Undecidability/Compactness/ExplicitLaws`).
-/

@[expose] public section

open scoped Percolation.Codes

namespace Percolation

universe u

/-- **Violation of polynomials on the hub laws is c.e.-complete from `36` terminals on**
(Theorem 6.4, part 1). -/
theorem hubPolynomialComplete : HubPolynomialComplete :=
  let ⟨g, hU⟩ := exists_equationsUniversal_nine
  ⟨_, fun _ hn => hubInequality_complete (hU.mono g.le_succ) (by norm_num) hn g.succ_pos subset_rfl
    subset_closure⟩

/-- **Quadratic forms and linear systems on the hub laws of `n ≥ 551` terminals are undecidable**
(Theorem 6.4, part 2). -/
theorem hubQuadraticUndecidable : HubQuadraticUndecidable := fun n hn =>
  have h := quadratic_of_reduction (fun _ => nonneg_of_mem_hubLaws)
    (rePred_exists_mem_hubLaws_eval_neg n) (exists_hubQuadratic_reduction
      equationsUniversal_fiftyEight (le_trans (by norm_num) hn) (by norm_num))
  have h₁ := h.1 _ subset_rfl subset_closure
  ⟨⟨h₁.2.1, h₁.2.2.1, h₁.2.2.2.1⟩, h.2, h₁.2.2.2.2, (h.1 _ subset_closure subset_rfl).2.2.2.2⟩

/-- For at least three terminals no set between the bond laws and their closure is
semialgebraic. -/
theorem bondLawsNotSemialgebraic : BondLawsNotSemialgebraic.{u} :=
  fun _ _ hT _ h₁ h₂ => not_isSemialgebraicSet_of_bondLaws_subset hT h₁ h₂

end Percolation
