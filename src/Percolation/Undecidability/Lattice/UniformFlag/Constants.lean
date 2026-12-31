/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.FlagClock
public import Percolation.Lattice.Phase.ShortChain.Constants
public import Percolation.Undecidability.Lattice.Tests.Constants

/-!
# Computability of the short chain and flag clock constants

Outline: `GUIDE.md` §10.18. The constants in the tests and the bound on the clock time are
primitive recursive functions of the dimension. In particular, the large power in the short
chain constant enters only through its defining equation and primitive recursion on rationals.
-/

@[expose] public section

namespace Percolation.Lattice.UniformFlag

variable {α : Type*} [Primcodable α] {d : α → ℕ}

/-- The relative tolerance for the defects is primitive recursive. -/
@[fun_prop]
theorem primrec_flagEta (hd : Primrec d) : Primrec fun x => flagEta (d x) := by
  simp only [flagEta_def]
  primrec

/-- The constant in the logarithmic bound on the clock time is primitive recursive. -/
@[fun_prop]
theorem primrec_flagClockTimeConst (hd : Primrec d) :
    Primrec fun x => flagClockTimeConst (d x) := by
  simp only [flagClockTimeConst_def, flagDefectConst_def, correctionExponent_def]
  primrec

/-- The exponent of the box bound is primitive recursive. -/
@[fun_prop]
theorem primrec_shortChainExp (hd : Primrec d) : Primrec fun x => shortChainExp (d x) := by
  simp only [shortChainExp_def]
  primrec

/-- The number of links of the chain is primitive recursive. -/
@[fun_prop]
theorem primrec_shortChainLen (hd : Primrec d) : Primrec fun x => shortChainLen (d x) := by
  simp only [shortChainLen_def]
  primrec

/-- The gain exponent at a junction is primitive recursive. -/
@[fun_prop]
theorem primrec_shortGainExp (hd : Primrec d) : Primrec fun x => shortGainExp (d x) := by
  simp only [shortGainExp_def]
  primrec

/-- The correction to the exponent of a link is primitive recursive. -/
@[fun_prop]
theorem primrec_shortChainEps (hd : Primrec d) : Primrec fun x => shortChainEps (d x) := by
  simp only [shortChainEps_def]
  primrec

/-- The constant of the box bound is primitive recursive. -/
@[fun_prop]
theorem primrec_shortBoxConst (hd : Primrec d) : Primrec fun x => shortBoxConst (d x) := by
  simp only [shortBoxConst_def]
  primrec

/-- The constant in the pivotal bound is primitive recursive. -/
@[fun_prop]
theorem primrec_shortPivotalConst (hd : Primrec d) :
    Primrec fun x => shortPivotalConst (d x) := by
  simp only [shortPivotalConst_def]
  primrec

/-- The leading coefficient of the junction bound is primitive recursive. -/
@[fun_prop]
theorem primrec_shortJunctionBase (hd : Primrec d) :
    Primrec fun x => shortJunctionBase (d x) := by
  simp only [shortJunctionBase_def]
  primrec

/-- The error coefficient of the junction bound is primitive recursive. -/
@[fun_prop]
theorem primrec_shortJunctionErr (hd : Primrec d) : Primrec fun x => shortJunctionErr (d x) := by
  simp only [shortJunctionErr_def]
  primrec

/-- The smallness threshold in the junction bound is primitive recursive. -/
@[fun_prop]
theorem primrec_shortGainRatio (hd : Primrec d) : Primrec fun x => shortGainRatio (d x) := by
  simp only [shortGainRatio_def]
  exact Primrec.rat_min.comp (by primrec) (Primrec.const _)

/-- The constant for a chain with at most one long link is primitive recursive. -/
@[fun_prop]
theorem primrec_shortLinkConst (hd : Primrec d) : Primrec fun x => shortLinkConst (d x) := by
  simp only [shortLinkConst_def]
  primrec

/-- The rational constant multiplying the product of the links is primitive recursive. -/
@[fun_prop]
theorem primrec_shortChainConst (hd : Primrec d) : Primrec fun x => shortChainConst (d x) := by
  simp only [shortChainConst_def]
  exact Primrec.rat_min.comp (Primrec.rat_min.comp (Primrec.const _) (by primrec))
    (Primrec.rat_min.comp (Primrec.rat_min.comp (by primrec) (primrec_shortLinkConst hd))
      (by primrec))

end Percolation.Lattice.UniformFlag
