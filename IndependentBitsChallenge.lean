/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLawsChallenge
public import MrdpChallenge
public import PercolationChallenge
public import TarskiChallenge

/-!
# Unified Comparator challenge file for `independent-bits-lean`

Re-exports all 160 headline theorem statements (with `sorry` in place of proofs) from:

* `MrdpChallenge` (10 theorems);
* `TarskiChallenge` (7 theorems);
* `PosetLawsChallenge` (59 theorems);
* `PercolationChallenge` (84 theorems).

This module is not part of `defaultTargets` and is used only by Comparator (`comparator.json`).
-/

@[expose] public section
