/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.SupportStatements
public import PosetLaws.Undecidability.Compactness.Faces

/-!
# The support form of computable compactness

The support form of computable compactness (GUIDE.md §7.7): the two theorems of
`Undecidability/Compactness/SupportStatements`.

Statement in words: for a finite poset `P` and a set `S ⊆ P` with the induced order, a vector
vanishing off `S` lies in the closure `U(P)` of the finite image laws of `P` iff its restriction
lies in `U(S)` (`closureFace`); hence every law `v` of `U(P)` whose support has `s` points is
within total variation `s √(2(s+1)) N^(-1/(s+1))`, for every `N ≥ 2^(s+1)`, of the law of a
monotone map of `N` fair bits into the support of `v` (`fairBudgetTVSupport`).

Both are in `Compactness/Faces`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- **The closure on a face.** -/
theorem closureFace : ClosureFace := by
  intro P _ _ _ _ S v hv
  exact mem_closure_iff_restrict_mem_closure S hv

/-- **A fair image within the radius of the support.** -/
theorem fairBudgetTVSupport : FairBudgetTVSupport := by
  intro P _ _ _ _ v hv N hN
  exact exists_monotone_tvDist_le_card_support hv hN

end PosetLaws.Undecidability
