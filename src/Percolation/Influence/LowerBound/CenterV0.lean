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
# Conditional weights for the V0 junction copy

Each output row is checked against `runCond` via bounded-depth prefix certificates splitting the
ten-step schedule at intermediate rows so every proof term stays small and replay-safe.

See `GUIDE.md` §6.
-/

@[expose] public section

namespace Percolation.Influence.LowerBound

open Certificate

namespace TraceV0State0

private def mid5 : Row := eval% (certPrefix 4 0 5)
private theorem hmid5 : certPrefix 4 0 5 = mid5 := by prove_certPrefix 4 0 5
private def mid6 : Row := eval% (certPrefix 4 0 6)
private theorem hmid6 : certPrefix 4 0 6 = mid6 := by prove_certPrefix_from 4 0 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 4 0 7)
private theorem hmid7 : certPrefix 4 0 7 = mid7 := by prove_certPrefix_from 4 0 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 4 0 8)
private theorem hmid8 : certPrefix 4 0 8 = mid8 := by prove_certPrefix_from 4 0 7 8 mid7 hmid7

/-- The five output weights conditional on state `0` of copy `4`. -/
def outV0State0 : Row := eval% (runCond 4 0)

/-- The ten transitions evaluate the conditional row for state `0` of copy `4`. -/
theorem dp_V0_0 : runCond 4 0 = outV0State0 := by prove_runCond_from 4 0 8 mid8 hmid8

end TraceV0State0

namespace TraceV0State1

private def mid5 : Row := eval% (certPrefix 4 1 5)
private theorem hmid5 : certPrefix 4 1 5 = mid5 := by prove_certPrefix 4 1 5
private def mid6 : Row := eval% (certPrefix 4 1 6)
private theorem hmid6 : certPrefix 4 1 6 = mid6 := by prove_certPrefix_from 4 1 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 4 1 7)
private theorem hmid7 : certPrefix 4 1 7 = mid7 := by prove_certPrefix_from 4 1 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 4 1 8)
private theorem hmid8 : certPrefix 4 1 8 = mid8 := by prove_certPrefix_from 4 1 7 8 mid7 hmid7

/-- The five output weights conditional on state `1` of copy `4`. -/
def outV0State1 : Row := eval% (runCond 4 1)

/-- The ten transitions evaluate the conditional row for state `1` of copy `4`. -/
theorem dp_V0_1 : runCond 4 1 = outV0State1 := by prove_runCond_from 4 1 8 mid8 hmid8

end TraceV0State1

namespace TraceV0State2

private def mid5 : Row := eval% (certPrefix 4 2 5)
private theorem hmid5 : certPrefix 4 2 5 = mid5 := by prove_certPrefix 4 2 5
private def mid6 : Row := eval% (certPrefix 4 2 6)
private theorem hmid6 : certPrefix 4 2 6 = mid6 := by prove_certPrefix_from 4 2 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 4 2 7)
private theorem hmid7 : certPrefix 4 2 7 = mid7 := by prove_certPrefix_from 4 2 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 4 2 8)
private theorem hmid8 : certPrefix 4 2 8 = mid8 := by prove_certPrefix_from 4 2 7 8 mid7 hmid7

/-- The five output weights conditional on state `2` of copy `4`. -/
def outV0State2 : Row := eval% (runCond 4 2)

/-- The ten transitions evaluate the conditional row for state `2` of copy `4`. -/
theorem dp_V0_2 : runCond 4 2 = outV0State2 := by prove_runCond_from 4 2 8 mid8 hmid8

end TraceV0State2

namespace TraceV0State3

private def mid5 : Row := eval% (certPrefix 4 3 5)
private theorem hmid5 : certPrefix 4 3 5 = mid5 := by prove_certPrefix 4 3 5
private def mid6 : Row := eval% (certPrefix 4 3 6)
private theorem hmid6 : certPrefix 4 3 6 = mid6 := by prove_certPrefix_from 4 3 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 4 3 7)
private theorem hmid7 : certPrefix 4 3 7 = mid7 := by prove_certPrefix_from 4 3 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 4 3 8)
private theorem hmid8 : certPrefix 4 3 8 = mid8 := by prove_certPrefix_from 4 3 7 8 mid7 hmid7

/-- The five output weights conditional on state `3` of copy `4`. -/
def outV0State3 : Row := eval% (runCond 4 3)

/-- The ten transitions evaluate the conditional row for state `3` of copy `4`. -/
theorem dp_V0_3 : runCond 4 3 = outV0State3 := by prove_runCond_from 4 3 8 mid8 hmid8

end TraceV0State3

namespace TraceV0State4

private def mid5 : Row := eval% (certPrefix 4 4 5)
private theorem hmid5 : certPrefix 4 4 5 = mid5 := by prove_certPrefix 4 4 5
private def mid6 : Row := eval% (certPrefix 4 4 6)
private theorem hmid6 : certPrefix 4 4 6 = mid6 := by prove_certPrefix_from 4 4 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 4 4 7)
private theorem hmid7 : certPrefix 4 4 7 = mid7 := by prove_certPrefix_from 4 4 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 4 4 8)
private theorem hmid8 : certPrefix 4 4 8 = mid8 := by prove_certPrefix_from 4 4 7 8 mid7 hmid7

/-- The five output weights conditional on state `4` of copy `4`. -/
def outV0State4 : Row := eval% (runCond 4 4)

/-- The ten transitions evaluate the conditional row for state `4` of copy `4`. -/
theorem dp_V0_4 : runCond 4 4 = outV0State4 := by prove_runCond_from 4 4 8 mid8 hmid8

end TraceV0State4

export TraceV0State0 (outV0State0 dp_V0_0)
export TraceV0State1 (outV0State1 dp_V0_1)
export TraceV0State2 (outV0State2 dp_V0_2)
export TraceV0State3 (outV0State3 dp_V0_3)
export TraceV0State4 (outV0State4 dp_V0_4)

end Percolation.Influence.LowerBound
