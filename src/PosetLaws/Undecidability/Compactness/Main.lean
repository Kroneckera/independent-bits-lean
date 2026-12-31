/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.FairBudget
public import PosetLaws.Undecidability.Compactness.Net

/-!
# Computable compactness of the closure of the finite image laws

Computable compactness of the closure of finite image laws (GUIDE.md §7): the six theorems.

Statement in words: for a finite poset `P` with `m = |P|`, every law `v` in the closure `U(P)`
of the laws of monotone images of finite product spaces has, for every `N ≥ 2^(m+1)`, a
probability distribution on the monotone maps `Cube N → P` whose random fair law has mean
exactly `v` and mean squared distance to `v` at most `8m(m+1)N^(-2/(m+1))` (`fairBudget`); hence
some monotone `f : Cube N → P` with values in the support of `v` has fair law within total
variation `m √(2(m+1)) N^(-1/(m+1))` of `v` (`fairBudgetTV`). Consequently `U(P)` is computable
as a compact set and rational nonmembership in `U(P)` is computably enumerable, both for a fixed
poset (`closureComputablyCompact`, `rationalNonmemberRE`) and uniformly in a coded poset
(`closureComputablyCompactUniform`, `rationalNonmemberREUniform`).

The fold and its iteration are in `Compactness/Fold` and `Compactness/FairBudget`, the pair of small
folding cost in `Compactness/PairSelection`, the computable net and the reductions in
`Compactness/Net`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- **A fixed fair budget at every accuracy.** -/
theorem fairBudget : FairBudget := by
  intro P _ _ _ _ v hv N hN
  exact exists_isFairBudget_of_mem_closure hv hN

/-- **A fair image within an effective radius.** -/
theorem fairBudgetTV : FairBudgetTV := by
  intro P _ _ _ _ v hv N hN
  exact exists_monotone_tvDist_le hv hN

/-- **`U(P)` is computable as a compact set, uniformly in the poset.** -/
theorem closureComputablyCompactUniform : ClosureComputablyCompactUniform :=
  closureComputablyCompactUniform_of_fairBudgetTV fairBudgetTV

/-- **Rational nonmembership in `U(P)` is computably enumerable, uniformly in the poset.** -/
theorem rationalNonmemberREUniform : RationalNonmemberREUniform :=
  rationalNonmemberREUniform_of_closureComputablyCompactUniform closureComputablyCompactUniform

/-- **`U(P)` is computable as a compact set.** -/
theorem closureComputablyCompact : ClosureComputablyCompact :=
  closureComputablyCompact_of_closureComputablyCompactUniform closureComputablyCompactUniform

/-- **Rational nonmembership in `U(P)` is computably enumerable.** -/
theorem rationalNonmemberRE : RationalNonmemberRE :=
  rationalNonmemberRE_of_rationalNonmemberREUniform rationalNonmemberREUniform

end PosetLaws.Undecidability
