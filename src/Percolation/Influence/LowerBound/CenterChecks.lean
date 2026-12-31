/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.CenterC
public import Percolation.Influence.LowerBound.CenterU0
public import Percolation.Influence.LowerBound.CenterV0
public import Percolation.Influence.LowerBound.CenterW0

/-!
# Exact checks for the reference matrices and the centre

All errors are measured after clearing the common denominator.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

/-- Expected output list for `(r, v)` (using `C`-symmetry for `(0, 2)` and `(0, 3)`). -/
def expectedOut (r : Fin 4) (v : Fin 5) : List (ℕ × ℕ) :=
  match r, v with
  | 0, 0 => outCState0
  | 0, 1 => outCState1
  | 0, 4 => outCState4
  | 1, 0 => outU0State0
  | 1, 1 => outU0State1
  | 1, 2 => outU0State2
  | 1, 3 => outU0State3
  | 1, 4 => outU0State4
  | 2, 0 => outV0State0
  | 2, 1 => outV0State1
  | 2, 2 => outV0State2
  | 2, 3 => outV0State3
  | 2, 4 => outV0State4
  | 3, 0 => outW0State0
  | 3, 1 => outW0State1
  | 3, 2 => outW0State2
  | 3, 3 => outW0State3
  | 3, 4 => outW0State4
  | _, _ => []

/-- Integer conditional entry `l_{r, u, v} = val(u, v) - val(u, 0)` from the exact DP outputs. -/
def diffInt (r : Fin 4) (u v : Fin 4) : ℤ :=
  (lookupOut (expectedOut r v.succ) u.succ : ℤ) - (lookupOut (expectedOut r 0) u.succ : ℤ)

/-- All `64` matrix rounding checks for `C` (`v ∈ {1, 4}`), `U₀`, `V₀`, `W₀` hold within
`D₀⁹ / 2`. -/
def checkAllK : Bool :=
  let D9 : ℤ := (D0Nat : ℤ) ^ 9
  let ok (r u v : Fin 4) : Bool :=
    let diff := (10 ^ 6 : ℤ) * diffInt r u v - KInt r u v * D9
    2 * diff.natAbs ≤ D0Nat ^ 9
  (List.finRange 4).all fun u =>
    ok 0 u 0 && ok 0 u 3 &&
    ((List.finRange 4).all fun v => ok 1 u v && ok 2 u v && ok 3 u v)

/-- All representative matrix entries pass the integer rounding bound. -/
theorem checkAllK_eq_true : checkAllK = true := by decide

/-- The center `F(a₀, b₀)` differs from `(a₀, b₀)` by at most `10⁻¹¹` in both
coordinates. -/
def checkFixedCenter : Bool :=
  let va0 := lookupOut outCState0 4
  let va1 := lookupOut outCState1 4
  let va4 := lookupOut outCState4 4
  let outA : ℕ := b0Nat * va0 + 3 * c0Nat * va1 + a0Nat * va4
  let vb0 := lookupOut outCState0 0
  let vb1 := lookupOut outCState1 0
  let vb4 := lookupOut outCState4 0
  let outB : ℕ := b0Nat * vb0 + 3 * c0Nat * vb1 + a0Nat * vb4
  let D10 : ℕ := D0Nat ^ 10
  let tgtA : ℕ := a0Nat * D0Nat ^ 9
  let tgtB : ℕ := b0Nat * D0Nat ^ 9
  let eps : ℕ := D0Nat ^ 9
  (outA + eps ≥ tgtA) && (tgtA + eps ≥ outA) &&
  (outB + eps ≥ tgtB) && (tgtB + eps ≥ outB) &&
  (D10 == D0Nat * D0Nat ^ 9)

/-- Both centre residuals pass the prescribed tolerance. -/
theorem checkFixedCenter_eq_true : checkFixedCenter = true := by decide

end Percolation.Influence.LowerBound
