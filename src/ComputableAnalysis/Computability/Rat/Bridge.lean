/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Nat.Count
import all Mathlib.Basic.Denumerable

/-!
# Unfolding the enumeration of an infinite set of naturals

Mathlib codes `ℚ` (and every infinite encodable type made denumerable by
`Denumerable.ofEncodableOfInfinite`) through the rank of the raw code in the range of `encode`.
That rank is computed by `Nat.Subtype.denumerable`, which is marked `no_expose`: inside a `module`
file its body cannot be unfolded, so nothing about the `Primcodable ℚ` code can be proved from
the public interface of Mathlib.

This file is the only place of the library that unfolds it. It imports
`Mathlib.Basic.Denumerable` with `import all` and proves two public lemmas: the enumeration of
`Nat.Subtype.denumerable s` is `Nat.Subtype.ofNat s`, the `n`-th element of `s` in increasing
order, and its code of `x` is the number of elements of `s` below `x`. Everything else in the
library uses these two lemmas.

Lake v4.37.0 does not check cross-package `import all` (the check in `Lake/Build/Module.lean` is
commented out); a later toolchain may require `allowImportAll` in the lakefile.

## Main statements

* `Nat.Subtype.denumerable_ofNat`: `Denumerable.ofNat s n = Nat.Subtype.ofNat s n`.
* `Nat.Subtype.denumerable_encode`: the code of `x : s` is `Nat.count (· ∈ s) x`.

## References

* `Mathlib/Basic/Denumerable.lean`, section `Nat.Subtype`.
-/

@[expose] public section

namespace Nat.Subtype

variable (s : Set ℕ) [DecidablePred (· ∈ s)] [Infinite s]

/-- The enumeration of an infinite set of naturals by `Nat.Subtype.denumerable` lists its
elements in increasing order. -/
theorem denumerable_ofNat (n : ℕ) :
    @Denumerable.ofNat s (Nat.Subtype.denumerable s) n = Nat.Subtype.ofNat s n := by
  delta Nat.Subtype.denumerable
  rfl

/-- The code of `x` under `Nat.Subtype.denumerable` is the number of elements of `s` below `x`. -/
theorem denumerable_encode (x : s) :
    @Encodable.encode s (Nat.Subtype.denumerable s).toEncodable x =
      Nat.count (· ∈ s) x := by
  delta Nat.Subtype.denumerable
  rfl

end Nat.Subtype
