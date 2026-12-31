/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.DoubleDiamond.Strict

/-!
# The double diamond with two dependent pairs

The law `(1; 2, 2; 2, 2; 1) / 10` on the double diamond (`dependentDiamondLaw`) is associated, both
pairs of up-sets are strictly positively correlated, it violates the cubic condition
`x y ≤ (o + x) (w + y) (x + y)`, and it is not a limit of laws of increasing maps of independent
bits (`dependentDiamondLaw_notMem_closure`). In `Laws/OnePair` every limit of such laws with one
independent pair satisfies the cubic condition. Whether this is true for two dependent pairs is an
open question, and this law is the test case.

Both sides of the opposite-band inequality (`DoubleDiamond.bot_mul_top_le`) are equal to `1 / 100`
for this law. Its six masses are positive, so the strict form of the inequality excludes it.

See `GUIDE.md` §4.7.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset

/-- The law `(1; 2, 2; 2, 2; 1) / 10` on the double diamond. -/
noncomputable def dependentDiamondLaw : DoubleDiamond → ℝ
  | .bot => 1 / 10
  | .lower _ => 1 / 5
  | .upper _ => 1 / 5
  | .top => 1 / 10

/-- `dependentDiamondLaw` is a probability vector. -/
theorem dependentDiamondLaw_mem_simplex : dependentDiamondLaw ∈ simplex DoubleDiamond := by
  refine ⟨fun v => by cases v <;> norm_num [dependentDiamondLaw], ?_⟩
  rw [DoubleDiamond.sum_univ]
  norm_num [dependentDiamondLaw]

/-- The up-sets above the two lower points have the covariance `1 / 100`. -/
theorem setCov_lower_dependentDiamondLaw : setCov dependentDiamondLaw
    (univ.filter (.lower false ≤ ·)) (univ.filter (.lower true ≤ ·)) = 1 / 100 := by
  rw [setCov_lower]
  norm_num [dependentDiamondLaw]

/-- The up-sets above the two upper points have the covariance `1 / 100`. -/
theorem setCov_upper_dependentDiamondLaw : setCov dependentDiamondLaw
    (univ.filter (.upper false ≤ ·)) (univ.filter (.upper true ≤ ·)) = 1 / 100 := by
  rw [setCov_upper]
  norm_num [dependentDiamondLaw]

/-- `dependentDiamondLaw` is associated. -/
theorem isAssociated_dependentDiamondLaw : IsAssociated dependentDiamondLaw :=
  (isAssociated_doubleDiamond_iff dependentDiamondLaw_mem_simplex).2
    ⟨by rw [setCov_lower_dependentDiamondLaw]; norm_num,
      by rw [setCov_upper_dependentDiamondLaw]; norm_num⟩

/-- `dependentDiamondLaw` violates the cubic condition. -/
theorem cubic_lt_dependentDiamondLaw :
    (dependentDiamondLaw .bot +
        max (dependentDiamondLaw (.lower false)) (dependentDiamondLaw (.lower true))) *
      (dependentDiamondLaw .top +
        max (dependentDiamondLaw (.upper false)) (dependentDiamondLaw (.upper true))) *
      (max (dependentDiamondLaw (.lower false)) (dependentDiamondLaw (.lower true)) +
        max (dependentDiamondLaw (.upper false)) (dependentDiamondLaw (.upper true))) <
    max (dependentDiamondLaw (.lower false)) (dependentDiamondLaw (.lower true)) *
      max (dependentDiamondLaw (.upper false)) (dependentDiamondLaw (.upper true)) := by
  norm_num [dependentDiamondLaw]

/-- **Two dependent pairs.** The associated law `(1; 2, 2; 2, 2; 1) / 10` on the double diamond is
not a limit of laws of increasing maps of independent bits. -/
theorem dependentDiamondLaw_notMem_closure :
    dependentDiamondLaw ∉ closure (finiteImageLaws DoubleDiamond) := by
  intro hν
  have h := (DoubleDiamond.bot_mul_top_le hν).2 fun v => by
    cases v <;> norm_num [dependentDiamondLaw]
  rw [DoubleDiamond.lowerCov, DoubleDiamond.upperCov, setCov_lower_dependentDiamondLaw,
    setCov_upper_dependentDiamondLaw, DoubleDiamond.lowerMass, DoubleDiamond.upperMass] at h
  norm_num [dependentDiamondLaw] at h

end PosetLaws.Laws
