/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.CenterTransition
public import Mathlib.Tactic.Eval
meta import Percolation.Influence.LowerBound.CenterTransition

/-!
# Conditional weights for the C junction copy

Each output row is checked against `runCond` via bounded-depth prefix certificates splitting the
ten-step schedule at intermediate rows so every proof term stays small and replay-safe.

See `GUIDE.md` §6.
-/

@[expose] public section

namespace Percolation.Influence.LowerBound

open Certificate

namespace TraceCState0

private def mid5 : Row := eval% (certPrefix 0 0 5)
private theorem hmid5 : certPrefix 0 0 5 = mid5 := by prove_certPrefix 0 0 5
private def mid6 : Row := eval% (certPrefix 0 0 6)
private theorem hmid6 : certPrefix 0 0 6 = mid6 := by prove_certPrefix_from 0 0 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 0 0 7)
private theorem hmid7 : certPrefix 0 0 7 = mid7 := by prove_certPrefix_from 0 0 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 0 0 8)
private theorem hmid8 : certPrefix 0 0 8 = mid8 := by prove_certPrefix_from 0 0 7 8 mid7 hmid7

/-- The five output weights conditional on state `0` of copy `0`. -/
def outCState0 : Row := eval% (runCond 0 0)

/-- The ten transitions evaluate the conditional row for state `0` of copy `0`. -/
theorem dp_C_0 : runCond 0 0 = outCState0 := by prove_runCond_from 0 0 8 mid8 hmid8

end TraceCState0

namespace TraceCState1

private def mid5 : Row := eval% (certPrefix 0 1 5)
private theorem hmid5 : certPrefix 0 1 5 = mid5 := by prove_certPrefix 0 1 5
private def mid6 : Row := eval% (certPrefix 0 1 6)
private theorem hmid6 : certPrefix 0 1 6 = mid6 := by prove_certPrefix_from 0 1 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 0 1 7)
private theorem hmid7 : certPrefix 0 1 7 = mid7 := by prove_certPrefix_from 0 1 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 0 1 8)
private theorem hmid8 : certPrefix 0 1 8 = mid8 := by prove_certPrefix_from 0 1 7 8 mid7 hmid7

/-- The five output weights conditional on state `1` of copy `0`. -/
def outCState1 : Row := eval% (runCond 0 1)

/-- The ten transitions evaluate the conditional row for state `1` of copy `0`. -/
theorem dp_C_1 : runCond 0 1 = outCState1 := by prove_runCond_from 0 1 8 mid8 hmid8

end TraceCState1

namespace TraceCState4

private def mid5 : Row := eval% (certPrefix 0 4 5)
private theorem hmid5 : certPrefix 0 4 5 = mid5 := by prove_certPrefix 0 4 5
private def mid6 : Row := eval% (certPrefix 0 4 6)
private theorem hmid6 : certPrefix 0 4 6 = mid6 := by prove_certPrefix_from 0 4 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 0 4 7)
private theorem hmid7 : certPrefix 0 4 7 = mid7 := by prove_certPrefix_from 0 4 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 0 4 8)
private theorem hmid8 : certPrefix 0 4 8 = mid8 := by prove_certPrefix_from 0 4 7 8 mid7 hmid7

/-- The five output weights conditional on state `4` of copy `0`. -/
def outCState4 : Row := eval% (runCond 0 4)

/-- The ten transitions evaluate the conditional row for state `4` of copy `0`. -/
theorem dp_C_4 : runCond 0 4 = outCState4 := by prove_runCond_from 0 4 8 mid8 hmid8

end TraceCState4

export TraceCState0 (outCState0 dp_C_0)
export TraceCState1 (outCState1 dp_C_1)
export TraceCState4 (outCState4 dp_C_4)

end Percolation.Influence.LowerBound
