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
# Conditional weights for the U0 junction copy

Each output row is checked against `runCond` via bounded-depth prefix certificates splitting the
ten-step schedule at intermediate rows so every proof term stays small and replay-safe.

See `GUIDE.md` §6.
-/

@[expose] public section

namespace Percolation.Influence.LowerBound

open Certificate

namespace TraceU0State0

private def mid5 : Row := eval% (certPrefix 1 0 5)
private theorem hmid5 : certPrefix 1 0 5 = mid5 := by prove_certPrefix 1 0 5
private def mid6 : Row := eval% (certPrefix 1 0 6)
private theorem hmid6 : certPrefix 1 0 6 = mid6 := by prove_certPrefix_from 1 0 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 1 0 7)
private theorem hmid7 : certPrefix 1 0 7 = mid7 := by prove_certPrefix_from 1 0 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 1 0 8)
private theorem hmid8 : certPrefix 1 0 8 = mid8 := by prove_certPrefix_from 1 0 7 8 mid7 hmid7

/-- The five output weights conditional on state `0` of copy `1`. -/
def outU0State0 : Row := eval% (runCond 1 0)

/-- The ten transitions evaluate the conditional row for state `0` of copy `1`. -/
theorem dp_U0_0 : runCond 1 0 = outU0State0 := by prove_runCond_from 1 0 8 mid8 hmid8

end TraceU0State0

namespace TraceU0State1

private def mid5 : Row := eval% (certPrefix 1 1 5)
private theorem hmid5 : certPrefix 1 1 5 = mid5 := by prove_certPrefix 1 1 5
private def mid6 : Row := eval% (certPrefix 1 1 6)
private theorem hmid6 : certPrefix 1 1 6 = mid6 := by prove_certPrefix_from 1 1 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 1 1 7)
private theorem hmid7 : certPrefix 1 1 7 = mid7 := by prove_certPrefix_from 1 1 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 1 1 8)
private theorem hmid8 : certPrefix 1 1 8 = mid8 := by prove_certPrefix_from 1 1 7 8 mid7 hmid7

/-- The five output weights conditional on state `1` of copy `1`. -/
def outU0State1 : Row := eval% (runCond 1 1)

/-- The ten transitions evaluate the conditional row for state `1` of copy `1`. -/
theorem dp_U0_1 : runCond 1 1 = outU0State1 := by prove_runCond_from 1 1 8 mid8 hmid8

end TraceU0State1

namespace TraceU0State2

private def mid5 : Row := eval% (certPrefix 1 2 5)
private theorem hmid5 : certPrefix 1 2 5 = mid5 := by prove_certPrefix 1 2 5
private def mid6 : Row := eval% (certPrefix 1 2 6)
private theorem hmid6 : certPrefix 1 2 6 = mid6 := by prove_certPrefix_from 1 2 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 1 2 7)
private theorem hmid7 : certPrefix 1 2 7 = mid7 := by prove_certPrefix_from 1 2 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 1 2 8)
private theorem hmid8 : certPrefix 1 2 8 = mid8 := by prove_certPrefix_from 1 2 7 8 mid7 hmid7

/-- The five output weights conditional on state `2` of copy `1`. -/
def outU0State2 : Row := eval% (runCond 1 2)

/-- The ten transitions evaluate the conditional row for state `2` of copy `1`. -/
theorem dp_U0_2 : runCond 1 2 = outU0State2 := by prove_runCond_from 1 2 8 mid8 hmid8

end TraceU0State2

namespace TraceU0State3

private def mid5 : Row := eval% (certPrefix 1 3 5)
private theorem hmid5 : certPrefix 1 3 5 = mid5 := by prove_certPrefix 1 3 5
private def mid6 : Row := eval% (certPrefix 1 3 6)
private theorem hmid6 : certPrefix 1 3 6 = mid6 := by prove_certPrefix_from 1 3 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 1 3 7)
private theorem hmid7 : certPrefix 1 3 7 = mid7 := by prove_certPrefix_from 1 3 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 1 3 8)
private theorem hmid8 : certPrefix 1 3 8 = mid8 := by prove_certPrefix_from 1 3 7 8 mid7 hmid7

/-- The five output weights conditional on state `3` of copy `1`. -/
def outU0State3 : Row := eval% (runCond 1 3)

/-- The ten transitions evaluate the conditional row for state `3` of copy `1`. -/
theorem dp_U0_3 : runCond 1 3 = outU0State3 := by prove_runCond_from 1 3 8 mid8 hmid8

end TraceU0State3

namespace TraceU0State4

private def mid5 : Row := eval% (certPrefix 1 4 5)
private theorem hmid5 : certPrefix 1 4 5 = mid5 := by prove_certPrefix 1 4 5
private def mid6 : Row := eval% (certPrefix 1 4 6)
private theorem hmid6 : certPrefix 1 4 6 = mid6 := by prove_certPrefix_from 1 4 5 6 mid5 hmid5
private def mid7 : Row := eval% (certPrefix 1 4 7)
private theorem hmid7 : certPrefix 1 4 7 = mid7 := by prove_certPrefix_from 1 4 6 7 mid6 hmid6
private def mid8 : Row := eval% (certPrefix 1 4 8)
private theorem hmid8 : certPrefix 1 4 8 = mid8 := by prove_certPrefix_from 1 4 7 8 mid7 hmid7

/-- The five output weights conditional on state `4` of copy `1`. -/
def outU0State4 : Row := eval% (runCond 1 4)

/-- The ten transitions evaluate the conditional row for state `4` of copy `1`. -/
theorem dp_U0_4 : runCond 1 4 = outU0State4 := by prove_runCond_from 1 4 8 mid8 hmid8

end TraceU0State4

export TraceU0State0 (outU0State0 dp_U0_0)
export TraceU0State1 (outU0State1 dp_U0_1)
export TraceU0State2 (outU0State2 dp_U0_2)
export TraceU0State3 (outU0State3 dp_U0_3)
export TraceU0State4 (outU0State4 dp_U0_4)

end Percolation.Influence.LowerBound
