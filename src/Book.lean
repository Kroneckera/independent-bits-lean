/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube
public import ComputableAnalysis
public import PosetLaws
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mrdp
public import Percolation
public import Tarski

/-!
# Umbrella module for *Monotone Functions of Independent Bits*

Imports all six formal libraries (`BernoulliCube`, `ComputableAnalysis`, `Mrdp`, `Tarski`,
`PosetLaws`, and `Percolation`) together with the Mathlib Kullback–Leibler data-processing
inequality cited in Appendix A of the companion monograph, so that every declaration marked
with `\lean{...}` in the monograph is in scope and checked by `scripts/CheckBook.lean`.
-/

@[expose] public section
