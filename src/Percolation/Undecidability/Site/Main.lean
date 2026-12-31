/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Main
public import Percolation.Undecidability.Site.SmallDefinable
public import Percolation.Undecidability.Site.Statements

/-!
# Undecidability for site percolation at a fixed number of terminals

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

The polynomial and quadratic statements of `Percolation.Undecidability.Site.Statements` are
instances of the explicit reductions from equations (`Undecidability/Reduction/Main`). The
definability statements are instances of the results of
`Percolation.Undecidability.Site.SmallDefinable`: from `36` terminals on, the integers are definable
from every set between the site laws and their closure. Hence no such set is semialgebraic, and
validity of set formulas on it is undecidable. The names and types match `PercolationChallenge.lean`
and `comparator.json`.
-/

@[expose] public section

open scoped Percolation.Codes

namespace Percolation

universe u

/-- **Violation of polynomials on the site laws is c.e.-complete from `2821` terminals on.** -/
theorem sitePolynomialComplete : SitePolynomialComplete :=
  let ⟨g, hU⟩ := exists_equationsUniversal_nine
  ⟨_, fun _ hn _ h₁ h₂ => siteInequality_complete (hU.mono g.le_succ) hn g.succ_pos h₁ h₂⟩

/-- **Quadratic forms and linear feasibility on the site laws are undecidable from `5256`
terminals on.** -/
theorem siteQuadraticUndecidable : SiteQuadraticUndecidable := fun n hn =>
  quadratic_of_reduction (fun _ => nonneg_of_mem_siteLaws) (rePred_exists_mem_siteLaws_eval_neg n)
    (exists_siteQuadratic_reduction (q := 17) (m := 18) equationsUniversal_fourteen (by norm_num)
      (by norm_num) (by norm_num) (le_trans (by norm_num) hn) (by norm_num))

/-- **Site percolation is not semialgebraic from `36` terminals on.** -/
theorem siteLawsNotSemialgebraic : SiteLawsNotSemialgebraic.{u} :=
  fun _ _ hT _ h₁ h₂ => not_isSemialgebraicSet_of_siteLaws_subset hT h₁ h₂

/-- **Site percolation defines the integers from `36` terminals on, and validity of set formulas
on it is undecidable.** -/
theorem siteIntegersDefinable : SiteIntegersDefinable.{u} :=
  fun _ _ hT _ h₁ h₂ =>
    ⟨isDefinableFrom_intCast_siteLaws hT h₁ h₂,
      not_computablePred_setFormula_holds_siteLaws hT h₁ h₂⟩

end Percolation
