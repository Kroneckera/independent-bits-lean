/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.M3.Main
public import PosetLaws.Mk.Inner

/-!
# Five values: four bits are enough

Statements in words, for the star `M₃` with three colors:
* every law of an increasing map of independent bits, and every limit of such laws, is the law of
  an increasing map of four bits: `F₄(M₃) = F(M₃) = cl F(M₃) = I₃`
  (`finiteImageLawsDim_three_four`, with `finiteImageLaws_three` and
  `closure_finiteImageLaws_three`);
* two maps produce all these laws (`mem_regionI_three_iff_exists_lawOf`): three triggers with an
  override to the top (`Mk.triggerMap`, for three towns a triangle of roads with a ferry that joins
  all three), and the same map with the order turned round (`Mk.dualTriggerMap`, for three towns a
  star of three roads with a gate in its center).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on five values.
-/

@[expose] public section

namespace PosetLaws.M3

open Finset BernoulliCube PosetLaws.Mk PosetLaws.Laws

/-- **Four bits are enough on `M₃`**: the laws of increasing maps of four independent bits are
exactly the laws in `I₃`, that is, all finite image laws and all their limits. -/
theorem finiteImageLawsDim_three_four :
    finiteImageLawsDim (Mk 3) 4 = Mk.regionI 3 := by
  refine Set.Subset.antisymm ?_ (regionI_subset_finiteImageLawsDim 3)
  rw [← finiteImageLaws_three, finiteImageLaws_eq_iUnion]
  exact Set.subset_iUnion (finiteImageLawsDim (Mk 3)) 4

/-- **Two networks.** A law lies in `I₃` exactly if it is the law of three triggers with an
override, or of the same map with the order turned round. -/
theorem mem_regionI_three_iff_exists_lawOf {ν : Mk 3 → ℝ} :
    ν ∈ Mk.regionI 3 ↔
      (∃ p, IsBias p ∧ readingLaw p triggerMap = ν) ∨
        ∃ p, IsBias p ∧ readingLaw p dualTriggerMap = ν := by
  constructor
  · intro h
    exact (le_total (ν .top) (ν .bot)).imp (exists_readingLaw_triggerMap_eq h)
      (exists_readingLaw_dualTriggerMap_eq h)
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact finiteImageLaws_three ▸ readingLaw_mem_finiteImageLaws hp monotone_triggerMap
    · exact finiteImageLaws_three ▸ readingLaw_mem_finiteImageLaws hp monotone_dualTriggerMap

end PosetLaws.M3
