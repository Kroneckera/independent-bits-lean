/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Registers.Complete
public import PosetLaws.Undecidability.Registers.QuarticForm

/-!
# The register compiler

One quartic equation in any number of digits becomes a quadratic system of bounded size
(GUIDE.md §6.3).

A datum `(K, M, w)` consists of a number `K` of digits, a number `M` and a list `w` of `K ^ 4`
weights. The *quartic question* asks for digits `n 0 = 1, n 1, …, n (K - 1)` in natural numbers at
which the quartic form with the weights `w` has the value `M (∑ n i) ^ 4` (`QuarticQuestion`).
`Packing.pack` turns the datum into a system of quadratic equations with at most `475` unknowns and
`455` products (`Packing.small_pack`), which has a solution in natural numbers exactly if the
quartic question has a positive answer (`Packing.soluble_pack_iff`); the map is primitive recursive
(`Packing.primrec_pack`). All digits are packed into five words at powers of two as radices; the
powers are certified by Pell equations, and the digits are tested by the oddness of one binomial
coefficient. The idea of a bounded number of registers is that of Hatami and Norine, Lemma 5.1.

A system of quadratic equations with natural coefficients in any number of unknowns is one quartic
question (`Registers/QuarticForm`); `Explicit/Equation` writes an integer polynomial equation as
such a system.
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-- The packed system is small. -/
theorem Packing.small_pack (d : ℕ × ℕ × List ℕ) : (Packing.pack d).Small :=
  Packing.small_regSystem (by simp [Packing.packParams])

/-- The packed system of a datum `(K, M, w)` with `K ≥ 1` and `K⁴` weights is soluble exactly when
the quartic question on `(K, M, w)` has a positive answer. -/
theorem Packing.soluble_pack_iff {d : ℕ × ℕ × List ℕ} (hK : 1 ≤ d.1)
    (hw : d.2.2.length = d.1 ^ 4) : (Packing.pack d).Soluble ↔ QuarticQuestion d :=
  (Packing.soluble_regSystem_iff (by simp [Packing.packParams])).trans
    ⟨fun ⟨_, hs, hp⟩ => Packing.quarticQuestion_of_mainSpec hK hw hs hp,
      fun hq => Packing.exists_mainSpec_of_quarticQuestion hK hw hq⟩

end PosetLaws.Undecidability
