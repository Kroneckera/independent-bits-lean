/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Deficits
public import PosetLaws.Mk.Ladder

/-!
# The `k = 3` image-law theorem: both the finite image-law set and its closure equal `I₃`

Outline: GUIDE.md §3.1. The inner inclusion holds for every number of colors
(`Mk.regionI_subset_finiteImageLaws`). The reverse inclusion follows from the isotonic deficits.

Statements: `Q_nonneg_three` (every rung on every finite image law), `finiteImageLaws_three`
(`𝓕(M₃) = I₃`, the `k = 3` case of `Mk.FiniteImageLawsConjecture`) and
`closure_finiteImageLaws_three`.
-/

@[expose] public section

namespace PosetLaws.M3

open PosetLaws.Mk PosetLaws.Laws

/-- The three-colour product inequality follows from the two deficit estimates. -/
theorem finiteImageLaws_three_subset : finiteImageLaws (Mk 3) ⊆ Mk.regionI 3 := by
  intro ν hν
  have hs := finiteImageLaws_subset_simplex _ hν
  obtain ⟨_, p, F, hp, hF, rfl⟩ := exists_fullSupport_reading hν
  rw [regionI_three, Set.mem_ofPred_eq, ← e_three_three]
  exact ⟨hs, H_nonneg_and_e_three_le_max_mul_H_three hp hF⟩

/-- Every rung of the ladder is nonnegative for three colours. -/
theorem Q_nonneg_three (n : ℕ) (hn : 2 ≤ n) {ν : Mk 3 → ℝ}
    (hν : ν ∈ finiteImageLaws (Mk 3)) : 0 ≤ Mk.Q n ν :=
  (mem_regionI_iff_forall_Q_nonneg (by decide) (finiteImageLaws_subset_simplex _ hν)).mp
    (finiteImageLaws_three_subset hν) n hn

/-- **The `k = 3` image-law theorem.** -/
theorem finiteImageLaws_three : finiteImageLaws (Mk 3) = Mk.regionI 3 :=
  Set.Subset.antisymm finiteImageLaws_three_subset (regionI_subset_finiteImageLaws 3)

/-- The closure of the finite image laws on `M₃` is also `I₃`. -/
theorem closure_finiteImageLaws_three :
    closure (finiteImageLaws (Mk 3)) = Mk.regionI 3 := by
  rw [finiteImageLaws_three]
  exact (Mk.isClosed_regionI 3).closure_eq

end PosetLaws.M3
